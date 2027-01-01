//! Offline TraceKit input. Validate the entire completed snapshot before it can
//! be compiled. Each run then has its own logical FIFO over the same values.
//! This is the low-level converter/reader, not an acceptance check: the model
//! binding must reject in-band `e: "End"` values and unusable event layouts
//! before accepting any step. `StreamEvent::End` is actual EOF, never input.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File, Metadata};
use std::io::{BufRead, BufReader, Read};
use std::path::Path;
use std::time::SystemTime;

use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use sha2::{Digest, Sha256};

/// TraceKit's TLA values, not a union of fields seen across events. In
/// particular, a missing field is absent from DOMAIN, not an empty string.
#[derive(Clone, PartialEq, Eq)]
pub enum Value {
    Record(BTreeMap<String, Value>),
    Tuple(Vec<Value>),
    Bool(bool),
    Int(i32),
    String(String),
}

// A trace may contain application data. Never include it in diagnostics.
impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Record(_) => "Record(..)",
            Self::Tuple(_) => "Tuple(..)",
            Self::Bool(_) => "Bool(..)",
            Self::Int(_) => "Int(..)",
            Self::String(_) => "String(..)",
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum RecordingError {
    MissingRecording,
    MissingMarker,
    InvalidMarker,
    StaleMarker,
    Unreadable,
    Changed,
    TooLarge,
    InvalidLine { line: usize, reason: &'static str },
    InvalidIndex,
    Expired,
}

impl fmt::Display for RecordingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("TraceKit: ")?;
        f.write_str(match self {
            Self::MissingRecording => "recording file is missing",
            Self::MissingMarker => "recording has no .eof completion marker",
            Self::InvalidMarker => "expected a regular .eof completion marker",
            Self::StaleMarker => ".eof completion marker predates the recording",
            Self::Unreadable => "cannot read recording as a regular file",
            Self::Changed => "recording or marker changed during read",
            Self::TooLarge => "completed recording exceeds the offline size limit",
            Self::InvalidLine { line, reason } => return write!(f, "line {line}: {reason}"),
            Self::InvalidIndex => "event index must be positive",
            Self::Expired => "event no longer buffered",
        })
    }
}

impl std::error::Error for RecordingError {}

#[derive(Debug)]
pub struct CompletedRecording {
    events: Vec<Value>,
    sha256: String,
}

// Bound the in-memory snapshot, including lines with no LF. Even the smallest
// event occupies multiple bytes, so N+1 also fits TraceKit's signed int index.
const MAX_BYTES: u64 = 32 * 1024 * 1024;

impl CompletedRecording {
    /// An explicit, quiescent stream and its sibling `<path>.eof` are required.
    /// A marker asserts completion, not authenticity: check `sha256()` against
    /// the expected raw input independently when using pinned recordings.
    /// This checks framing and exact JSON conversion only; event acceptance
    /// belongs to the model binding, which must reject in-band End tags.
    pub fn read(path: &Path) -> Result<Self, RecordingError> {
        use RecordingError::*;
        let mut marker = path.as_os_str().to_owned();
        marker.push(".eof");
        let stream = Stamp::recording(path)?;
        let completion = Stamp::marker(Path::new(&marker))?;
        if completion.modified < stream.modified {
            return Err(StaleMarker);
        }
        if stream.len > MAX_BYTES {
            return Err(TooLarge);
        }
        let file = File::open(path).map_err(|_| Unreadable)?;
        if Stamp::from_metadata(file.metadata().map_err(|_| Unreadable)?)? != stream {
            return Err(Changed);
        }
        let mut input = BufReader::new(file.take(stream.len + 1));
        let mut events = Vec::new();
        let mut digest = Sha256::new();
        let mut bytes = Vec::new();
        let mut line = 0;
        let mut total = 0;
        loop {
            bytes.clear();
            let size = input.read_until(b'\n', &mut bytes).map_err(|_| Unreadable)?;
            if size == 0 {
                break;
            }
            total += size as u64;
            digest.update(&bytes);
            line += 1;
            if let Some(event) =
                decode_line(&bytes).map_err(|reason| InvalidLine { line, reason })?
            {
                events.push(event);
            }
        }
        if total != stream.len
            || Stamp::recording(path)? != stream
            || Stamp::marker(Path::new(&marker))? != completion
        {
            return Err(Changed);
        }
        Ok(Self { events, sha256: format!("{:x}", digest.finalize()) })
    }

    pub fn len(&self) -> usize {
        self.events.len()
    }

    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    /// Raw converted inputs, including any in-band End tag: not acceptance.
    /// Compiler input only. Immutable lookup is equivalent to StreamEvent only
    /// for a proven access pattern that never revisits evicted indices (e.g.
    /// a single monotone cursor). Otherwise use a fresh reader for each run.
    pub fn events(&self) -> &[Value] {
        &self.events
    }

    pub fn reader(&self) -> Reader<'_> {
        Reader { recording: self, loaded: 0 }
    }
}

/// EOF is a reader outcome, not an input value. An input record with `e` set
/// to `"End"` remains an input event so the binding rejects that prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamEvent<'a> {
    Input(&'a Value),
    End,
}

/// Keep the highest *loaded* event, not the highest request. Since the
/// snapshot is contiguous, this identifies the exact FIFO without a copy.
pub struct Reader<'a> {
    recording: &'a CompletedRecording,
    loaded: usize,
}

impl<'a> Reader<'a> {
    /// Only actual EOF at N+1 or beyond yields `End`; an input with `e: "End"`
    /// is returned as `Input` for the binding to reject.
    pub fn read(&mut self, index: i32) -> Result<StreamEvent<'a>, RecordingError> {
        const KEEP: usize = 4096;
        if index <= 0 {
            return Err(RecordingError::InvalidIndex);
        }
        let index = index as usize;
        if index <= self.loaded.saturating_sub(KEEP) {
            return Err(RecordingError::Expired);
        }
        self.loaded = self.loaded.max(index.min(self.recording.len()));
        Ok(self.recording.events.get(index - 1).map_or(StreamEvent::End, StreamEvent::Input))
    }
}

#[derive(PartialEq, Eq)]
struct Stamp {
    len: u64,
    modified: SystemTime,
    #[cfg(unix)]
    identity: (u64, u64),
}

impl Stamp {
    fn from_metadata(meta: Metadata) -> Result<Self, RecordingError> {
        #[cfg(unix)]
        use std::os::unix::fs::MetadataExt;
        if !meta.is_file() {
            return Err(RecordingError::Unreadable);
        }
        Ok(Self {
            len: meta.len(),
            modified: meta.modified().map_err(|_| RecordingError::Unreadable)?,
            #[cfg(unix)]
            identity: (meta.dev(), meta.ino()),
        })
    }

    fn recording(path: &Path) -> Result<Self, RecordingError> {
        let meta = fs::symlink_metadata(path).map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                RecordingError::MissingRecording
            } else {
                RecordingError::Unreadable
            }
        })?;
        Self::from_metadata(meta)
    }

    fn marker(path: &Path) -> Result<Self, RecordingError> {
        let meta = fs::symlink_metadata(path).map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                RecordingError::MissingMarker
            } else {
                RecordingError::InvalidMarker
            }
        })?;
        Self::from_metadata(meta).map_err(|_| RecordingError::InvalidMarker)
    }
}

fn decode_line(bytes: &[u8]) -> Result<Option<Value>, &'static str> {
    let bytes = bytes.strip_suffix(b"\n").ok_or("missing terminating LF")?;
    let text = std::str::from_utf8(bytes).map_err(|_| "invalid UTF-8")?;
    if text.chars().all(java_whitespace) {
        return Ok(None);
    }
    // No event-schema validation here: this is the exact JSON-to-TLA value
    // conversion. The model binding owns rejection of unusable event layouts.
    serde_json::from_str(text).map(Some).map_err(|err| {
        if err.is_data() {
            "unsupported JSON value (expected unique keys and signed 32-bit integers)"
        } else {
            "invalid JSON"
        }
    })
}

// String.isBlank uses Character.isWhitespace, not Unicode White_Space.
fn java_whitespace(c: char) -> bool {
    matches!(c, '\u{1c}'..='\u{1f}')
        || (c.is_whitespace() && !matches!(c, '\u{85}' | '\u{a0}' | '\u{2007}' | '\u{202f}'))
}

// Deserialize directly: serde_json::Value would silently lose duplicate keys.
// Reject floating-point tokens instead of allowing Java truncation or wrap.
impl<'de> Deserialize<'de> for Value {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(ValueVisitor)
    }
}

struct ValueVisitor;

impl<'de> Visitor<'de> for ValueVisitor {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("an exact TraceKit value")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut fields = BTreeMap::new();
        while let Some(key) = map.next_key::<String>()? {
            if fields.insert(key, map.next_value()?).is_some() {
                return Err(de::Error::custom("duplicate field"));
            }
        }
        Ok(Value::Record(fields))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut items = Vec::new();
        while let Some(item) = seq.next_element()? {
            items.push(item);
        }
        Ok(Value::Tuple(items))
    }

    fn visit_bool<E>(self, value: bool) -> Result<Value, E> {
        Ok(Value::Bool(value))
    }

    fn visit_i64<E: de::Error>(self, value: i64) -> Result<Value, E> {
        i32::try_from(value).map(Value::Int).map_err(E::custom)
    }

    fn visit_u64<E: de::Error>(self, value: u64) -> Result<Value, E> {
        i32::try_from(value).map(Value::Int).map_err(E::custom)
    }

    fn visit_f64<E: de::Error>(self, _: f64) -> Result<Value, E> {
        Err(E::custom("non-integer number"))
    }

    fn visit_str<E>(self, value: &str) -> Result<Value, E> {
        Ok(Value::String(value.into()))
    }

    /// JSON null. Pinned Gson `JsonNull` is neither object, array nor primitive
    /// (J:153-185), so `toValue` falls through to `new StringValue("")` (J:184).
    /// `visit_unit` is how serde_json's `deserialize_any` reports JSON null;
    /// it is not an absent object field, which never invokes a value visitor.
    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::String(String::new()))
    }
}

#[cfg(test)]
#[path = "recording/fixtures.rs"]
mod fixtures;
#[cfg(test)]
#[path = "recording/tests.rs"]
mod tests;
