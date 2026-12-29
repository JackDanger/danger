//! Exercise the CLI on a mutable method, including the receiver after a call.
#[path = "support/start.rs"]
mod start;

const SOURCE: &str = r#"
trait Tick {
    #[requires(self.count < 100)]
    #[ensures(|r| self.count == old(self.count) + 1 && r == self.count)]
    fn tick(&mut self) -> u8;
}

struct Clock { count: u8 }
impl Tick for Clock {
    #[requires(self.count < 255)]
    #[ensures(|r| r == old(self.count) + 1 && self.count == r)]
    fn tick(&mut self) -> u8 {
        self.count += 1;
        self.count
    }
}
"#;

#[test]
fn trait_proof_checks_the_whole_post_state() {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("tick.rs");
    let run = |source: &str| {
        std::fs::write(&path, source).unwrap();
        let out = start::prover().arg("check").arg(&path).args(["--prove", "--json"]).output().unwrap();
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.code(), text)
    };
    let (code, text) = run(SOURCE);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("Clock as Tick"), "{text}");

    // Keeping the body correct and the returned value constrained is
    // insufficient. A client also relies on the new receiver state.
    let (code, text) = run(&SOURCE.replace(" && self.count == r", ""));
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("guarantees less") && text.contains("after: self.count"), "{text}");

    let (code, text) = run(&SOURCE.replace("self.count += 1", "self.count += 2"));
    assert_eq!(code, Some(1), "{text}");
}
