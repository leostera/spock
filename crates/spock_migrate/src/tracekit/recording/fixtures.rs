//! Read privately copied pinned inputs, never their originals. Adding `.eof` to
//! these copies only exercises offline snapshot validation; it is NOT evidence
//! of upstream replay, event consumption, or model-check acceptance.

use super::*;
use RecordingError::{Expired, MissingMarker};

const SMALL: (&str, &str, usize) = (
    "antithesishq__etcd-raft-formalized/antithesis-fm/traces/sim3-async/stream.ndjson",
    "e6d091d515f118b0fa11a6f800590488bbae7262e7a36084202e4b492cb18667",
    591,
);
const LARGE: (&str, &str, usize) = (
    "antithesishq__hashicorp-raft-formalized/antithesis-fm/traces/prevote/stream.ndjson",
    "8ffe26ae47e8677bbe8d43abe56d8c2cd64a46a01b5cac88253cadc4de4b96d0",
    4808,
);
// Private evidence copy, not a path supplied by the production API. Set this
// to the verified pristine repos only when running the mapped fixture checks.
const PRISTINE_ENV: &str = "QA121_PRISTINE_REPOS";

fn private_copy(bytes: &[u8]) -> (tempfile::TempDir, std::path::PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stream.ndjson");
    fs::write(&path, bytes).unwrap();
    (dir, path)
}

fn check_mapped((name, digest, count): (&str, &str, usize), last_tag: &str) {
    let Ok(root) = std::env::var(PRISTINE_ENV) else {
        eprintln!("skipping mapped fixture check: {PRISTINE_ENV} is unset");
        return;
    };
    let source = Path::new(&root).join(name);
    let original = fs::read(&source).unwrap();
    assert_eq!(format!("{:x}", Sha256::digest(&original)), digest);
    let before = fs::metadata(&source).unwrap();
    let (dir, path) = private_copy(&original);
    assert_eq!(CompletedRecording::read(&path).unwrap_err(), MissingMarker);
    fs::write(dir.path().join("stream.ndjson.eof"), []).unwrap();
    let recording = CompletedRecording::read(&path).unwrap();
    assert_eq!(recording.len(), count);
    assert_eq!(recording.sha256(), digest);
    let mut reader = recording.reader();
    for index in 1..=count {
        let Ok(StreamEvent::Input(Value::Record(event))) = reader.read(index as i32) else {
            panic!()
        };
        assert!(matches!(event.get("e"), Some(Value::String(tag)) if !tag.is_empty()));
        // Check replay cursor monotonicity; no replay or model checking here.
        assert_eq!(
            reader.read(index as i32),
            Ok(StreamEvent::Input(&recording.events()[index - 1]))
        );
    }
    let Ok(StreamEvent::Input(Value::Record(last))) = reader.read(count as i32) else { panic!() };
    assert_eq!(last["e"], Value::String(last_tag.into()));
    assert_eq!(
        reader.read(1),
        if count <= 4096 { Ok(StreamEvent::Input(&recording.events()[0])) } else { Err(Expired) }
    );
    assert_eq!(reader.read(count as i32 + 1), Ok(StreamEvent::End));
    assert_eq!(reader.read(count as i32 + 2), Ok(StreamEvent::End));
    if count <= 4096 {
        assert_eq!(reader.read(2), Ok(StreamEvent::Input(&recording.events()[1])));
    } else {
        assert_eq!(
            reader.read(count as i32),
            Ok(StreamEvent::Input(&recording.events()[count - 1]))
        );
    }
    let after = fs::metadata(&source).unwrap();
    assert_eq!(before.modified().unwrap(), after.modified().unwrap());
    assert!(!Path::new(&format!("{}.eof", source.display())).exists());
}

#[test]
fn mapped_fixture_0_small_completed_snapshot() {
    check_mapped(SMALL, "send");
}

#[test]
fn mapped_fixture_23_crosses_the_fifo_limit() {
    check_mapped(LARGE, "rpc.return");
}
