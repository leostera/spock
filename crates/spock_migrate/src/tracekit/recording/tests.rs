use super::*;
use RecordingError::*;
use std::time::{Duration, UNIX_EPOCH};

fn completed(bytes: &[u8]) -> Result<CompletedRecording, RecordingError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stream.ndjson");
    fs::write(&path, bytes).unwrap();
    fs::write(dir.path().join("stream.ndjson.eof"), []).unwrap();
    CompletedRecording::read(&path)
}

#[test]
fn no_stream_or_no_completion_is_not_a_completed_empty_stream() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stream.ndjson");
    let marker = dir.path().join("stream.ndjson.eof");
    let read = || CompletedRecording::read(&path);
    assert_eq!(read().unwrap_err(), MissingRecording);
    let eof = File::create(marker).unwrap();
    assert_eq!(read().unwrap_err(), MissingRecording);
    eof.set_modified(UNIX_EPOCH + Duration::from_secs(1)).unwrap();
    fs::write(&path, []).unwrap();
    assert_eq!(read().unwrap_err(), StaleMarker);

    let unmarked = dir.path().join("another.ndjson");
    fs::write(&unmarked, []).unwrap();
    fs::write(dir.path().join("another.eof"), []).unwrap();
    assert_eq!(CompletedRecording::read(&unmarked).unwrap_err(), MissingMarker);
    fs::create_dir(dir.path().join("another.ndjson.eof")).unwrap();
    assert_eq!(CompletedRecording::read(&unmarked).unwrap_err(), InvalidMarker);
    assert_eq!(CompletedRecording::read(dir.path()).unwrap_err(), Unreadable);

    let empty = completed(b"").unwrap();
    assert!(empty.is_empty());
    assert_eq!(empty.reader().read(1), Ok(StreamEvent::End));
    assert_eq!(empty.sha256(), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
}

#[test]
fn nested_records_preserve_domains_and_tuple_order() {
    let text = concat!(
        "\t\r\n\u{2003}\u{1c}\n",
        r#"{"e":"sample","x":[{"k":null},{},[false,true,[],"\u2603"]]}"#,
        "\r\n",
        r#"{"e":"sample","y":[-2147483648,2147483647]}"#,
        "\n",
    );
    let recording = completed(text.as_bytes()).unwrap();
    assert_eq!(recording.sha256(), format!("{:x}", Sha256::digest(text.as_bytes())));
    assert_eq!(recording.len(), 2);
    let mut reader = recording.reader();
    let Ok(StreamEvent::Input(Value::Record(first))) = reader.read(1) else { panic!() };
    assert_eq!(first.len(), 2);
    assert_eq!(first["e"], Value::String("sample".into()));
    assert_eq!(
        first["x"],
        Value::Tuple(vec![
            Value::Record(BTreeMap::from([("k".into(), Value::String(String::new()))])),
            Value::Record(BTreeMap::new()),
            Value::Tuple(vec![
                Value::Bool(false),
                Value::Bool(true),
                Value::Tuple(vec![]),
                Value::String("☃".into())
            ]),
        ])
    );
    let Ok(StreamEvent::Input(Value::Record(second))) = reader.read(2) else { panic!() };
    assert!(!second.contains_key("x"));
    assert_eq!(second["y"], Value::Tuple(vec![Value::Int(i32::MIN), Value::Int(i32::MAX)]));
    assert_eq!(reader.read(3), Ok(StreamEvent::End));
    assert_eq!(reader.read(1), Ok(StreamEvent::Input(&recording.events()[0])));
    assert!(!format!("{recording:?}").contains("sample"));
}

#[test]
fn reject_invalid_lines_even_after_a_valid_prefix_without_echoing_input() {
    for bad in [
        &b"\xff\n"[..],
        b"{\"e\":\"private\"}",
        b" ",
        b"\xc2\xa0\n",
        b"{\"e\":\"private\",}\n",
        b"{\"e\":\"private\"}{}\n",
        b"{\"e\":\"private\",\"v\":{\"k\":1,\"\\u006b\":2}}\n",
    ] {
        let err = completed(&[&b"\n{\"e\":\"private\"}\n"[..], bad].concat()).unwrap_err();
        assert!(matches!(err, InvalidLine { line: 3, .. }));
        assert!(!format!("{err} {err:?}").contains("private"));
    }
}

#[test]
fn converts_every_json_shape_without_event_schema_validation() {
    let text = concat!(
        "[]\nnull\nfalse\n\"text\"\n{}\n",
        "{\"e\":\"End\",\"private\":false}\n",
        "{\"e\":false}\n",
        "{\"e\":null}\n",
    );
    let recording = completed(text.as_bytes()).unwrap();
    assert_eq!(recording.len(), 8);
    assert_eq!(recording.events()[0], Value::Tuple(vec![]));
    // Pinned J:153-185: Gson JsonNull is not a JsonPrimitive and reaches the
    // final `new StringValue("")` fallback. An omitted key remains absent.
    assert_eq!(recording.events()[1], Value::String(String::new()));
    assert_eq!(recording.events()[2], Value::Bool(false));
    assert_eq!(recording.events()[3], Value::String("text".into()));
    assert_eq!(recording.events()[4], Value::Record(BTreeMap::new()));
    // In-band End tags stay input, including at the last index. Only EOF yields End.
    assert_eq!(recording.reader().read(6), Ok(StreamEvent::Input(&recording.events()[5])));
    assert_eq!(recording.reader().read(8), Ok(StreamEvent::Input(&recording.events()[7])));
    assert_eq!(recording.reader().read(9), Ok(StreamEvent::End));
}

#[test]
fn framing_requires_lf_for_every_nonempty_tail_and_skips_java_blank_lines() {
    for tail in [&b"{\"e\":\"sample\"}"[..], b"   ", b"\r", b"{\"e\":\"sample\"}\r"] {
        assert!(matches!(
            completed(tail),
            Err(InvalidLine { line: 1, reason: "missing terminating LF" })
        ));
    }
    let recording = completed(b"\n\r\n{\"e\":\"sample\"}\n\n").unwrap();
    assert_eq!(recording.len(), 1);
    assert_eq!(
        recording.sha256(),
        format!("{:x}", Sha256::digest(b"\n\r\n{\"e\":\"sample\"}\n\n"))
    );
}

#[test]
fn completion_is_regular_stable_bounded_input_not_a_directory_or_link() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stream.ndjson");
    let marker = dir.path().join("stream.ndjson.eof");
    let other = dir.path().join("other");
    fs::write(&other, b"{\"e\":\"sample\"}\n").unwrap();
    fs::write(&marker, []).unwrap();
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&other, &path).unwrap();
        assert_eq!(CompletedRecording::read(&path).unwrap_err(), Unreadable);
        fs::remove_file(&path).unwrap();
        std::os::unix::fs::symlink(&other, dir.path().join("linked.eof")).unwrap();
        fs::write(&path, []).unwrap();
        let linked = dir.path().join("stream.ndjson.eof");
        fs::remove_file(&linked).unwrap();
        std::os::unix::fs::symlink(&other, &linked).unwrap();
        assert_eq!(CompletedRecording::read(&path).unwrap_err(), InvalidMarker);
        fs::remove_file(&linked).unwrap();
        fs::write(&linked, []).unwrap();
    }
    fs::write(&path, []).unwrap();
    fs::write(&marker, []).unwrap();
    let oversized = dir.path().join("oversized.ndjson");
    let oversized_marker = dir.path().join("oversized.ndjson.eof");
    File::create(&oversized).unwrap().set_len(MAX_BYTES + 1).unwrap();
    fs::write(&oversized_marker, []).unwrap();
    assert_eq!(CompletedRecording::read(&oversized).unwrap_err(), TooLarge);
}

#[test]
fn reject_numeric_truncation_wrap_or_rounding_even_in_nested_fields() {
    for number in [
        "-2147483649",
        "2147483648",
        "18446744073709551616",
        "1.1",
        "1e-400",
        "1.0",
        "1e3",
        "-0",
        "-0.0",
        "-0e0",
        "NaN",
    ] {
        let text = format!("{{\"e\":\"sample\",\"x\":[{number}]}}\n");
        assert!(matches!(completed(text.as_bytes()), Err(InvalidLine { line: 1, .. })));
    }
}

#[test]
fn expiry_is_per_run_fifo_not_lru_and_end_never_evicts() {
    let mut bytes = b"{\"e\":\"sample\"}\n".repeat(4096);
    bytes.extend_from_slice(b"\n{\"e\":\"last\"}\n");
    let recording = completed(&bytes).unwrap();
    let mut run = recording.reader();
    assert_eq!(run.read(i32::MIN), Err(InvalidIndex));
    assert_eq!(run.read(0), Err(InvalidIndex));
    assert_eq!(run.read(4096), Ok(StreamEvent::Input(&recording.events()[4095])));
    let StreamEvent::Input(first) = run.read(1).unwrap() else { panic!() };
    assert_eq!(run.read(1), Ok(StreamEvent::Input(first)));
    assert!(std::ptr::eq(
        first,
        match run.read(1).unwrap() {
            StreamEvent::Input(v) => v,
            StreamEvent::End => panic!(),
        }
    ));
    assert_eq!(run.read(4097), Ok(StreamEvent::Input(&recording.events()[4096])));
    assert_eq!(run.read(1), Err(Expired));
    assert_eq!(run.read(4098), Ok(StreamEvent::End));
    assert_eq!(run.read(i32::MAX), Ok(StreamEvent::End));
    assert_eq!(run.read(2), Ok(StreamEvent::Input(&recording.events()[1])));

    let mut other = recording.reader();
    assert_eq!(other.read(1), Ok(StreamEvent::Input(first)));
    assert_eq!(other.read(i32::MAX), Ok(StreamEvent::End));
    assert_eq!(other.read(1), Err(Expired));
    assert_eq!(other.read(2), Ok(StreamEvent::Input(&recording.events()[1])));
}
