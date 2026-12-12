use spock_syntax::{
    format,
    lexer::{Punct, Tok, lex},
    parse,
};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn stable(source: &str) -> String {
    let formatted = format(source).unwrap_or_else(|e| panic!("{}\n{source}", e.message));
    assert!(parse(&formatted).is_ok(), "{formatted}");
    assert_eq!(format(&formatted).unwrap(), formatted, "not idempotent:\n{formatted}");
    formatted
}

#[test]
fn declarations_blocks_and_short_collections_have_a_stable_layout() {
    let source = "const N:Int=2;struct State{x:Int,ys:Seq<Int>}impl State{action init()->State{State{x:0,ys:[1,2]}} fn safe(self)->Bool{self.x<N}}model small{init=State::init;next=State::init;invariants=[State::safe];}";
    let expected = "const N: Int = 2;\n\nstruct State {\n    x: Int,\n    ys: Seq<Int>,\n}\n\nimpl State {\n    action init() -> State {\n        State { x: 0, ys: [1, 2] }\n    }\n\n    fn safe(self) -> Bool {\n        self.x < N\n    }\n}\n\nmodel small {\n    init = State::init;\n    next = State::init;\n    invariants = [State::safe];\n}\n";
    assert_eq!(stable(source), expected);
}

#[test]
fn comments_keep_their_text_order_and_token_attachment() {
    let source = "// header λ\r\nconst A:Int=1; // trailing\r\n/* doc\r\n  /* nested λ */ text\r\n*/\r\nfn f(x:Int)->Int{let y=x/* local */+1; // after stmt\r\n y}\r\n// end";
    let out = stable(source);
    assert!(
        out.starts_with(
            "// header λ\nconst A: Int = 1; // trailing\n\n/* doc\n  /* nested λ */ text\n*/\nfn f"
        ),
        "{out}"
    );
    assert!(out.contains("x /* local */ + 1; // after stmt\n"), "{out}");
    assert!(out.ends_with("// end\n"));
    assert!(!out.contains('\r'));
}

#[test]
fn nested_multiline_comments_are_verbatim_and_terminal_crs_normalize() {
    let comment = "/* nested\n  /* λ */ stays\n*/";
    let out = stable(&format!("fn f()->Int{{{comment}let x=1;\n\n// body\nx}}"));
    assert!(out.contains(comment), "{out}");
    assert!(out.contains(";\n\n    // body\n"), "{out}");
    assert!(out.lines().all(|line| line.is_empty() || !line.trim().is_empty()), "{out}");
    for source in ["// eof\r", "// eof\r\r", "// eof\r\n"] {
        assert_eq!(stable(source), "// eof\n");
    }
}

#[test]
fn malformed_source_is_rejected_and_large_flat_files_are_stable() {
    for source in ["/* never closed", "const X: = ;", "fn f()->Int{", "const X:Seq<Int>=[];"] {
        assert!(format(source).is_err());
    }
    let source = (0..2000).map(|i| format!("const N{i}:Int={i};")).collect::<String>();
    stable(&source);
}

#[test]
fn comments_inside_empty_lists_do_not_consume_the_closing_delimiter() {
    for source in [
        "fn f()->Int{g(// args\n)}",
        "const X:Seq<Int> = [// items\n];",
        "type P=0..1;model m{type P={// atoms\n};}",
    ] {
        stable(source);
    }
}

#[test]
fn shifts_generics_closures_and_fixed_width_negation_keep_their_meaning() {
    let source = "type Nested=Map<Int,Set<Set<u8> > >;fn f(x:i8)->i8{let a=-128i8;let b=- 1i8; let c=x<<2; let d=x>>1; if x<0i8 {a} else {b}}fn g()->Bool{always(| | true)}";
    let out = stable(source);
    assert!(out.contains("-128i8"), "{out}");
    assert!(out.contains("- 1i8"), "{out}");
    assert!(out.contains("x << 2"), "{out}");
    assert!(out.contains("x >> 1"), "{out}");
    assert!(out.contains("fn() { true }"), "{out}");
    assert!(out.contains("Set<Set<u8> > >"), "{out}");
}

#[test]
fn pipe_closures_are_migrated_to_fn_syntax() {
    let source = r#"
fn f() -> Temporal {
    // keep comment
    always(|s: State| s.x == 0)
        && eventually(|s: State, t: State| {
            let d = t.x - s.x;
            d > 0
        })
        && always(|| true)
}

fn nested() -> fn(Int) -> fn(Int) -> Int {
    |x: Int| |y: Int| x + y
}
"#;
    let out = stable(source);
    assert!(out.contains("// keep comment"), "{out}");
    assert!(out.contains("always(fn(s: State) { s.x == 0 })"), "{out}");
    assert!(out.contains("fn(s: State, t: State) {"), "{out}");
    assert!(out.contains("always(fn() { true })"), "{out}");
    assert!(out.contains("fn(x: Int) { fn(y: Int) { x + y } }"), "{out}");
    assert!(!out.contains("|s:"), "{out}");
    assert!(!out.contains("|x:"), "{out}");
    assert!(!out.contains("||"), "{out}");
}

#[test]
fn layouts_cover_the_grammar_without_rewriting_it() {
    for source in [
        "use base as b{type T=Int;const N=1;}type Phase=|Idle|Busy(Int)|Ready{x:Int};",
        "fn f(x:Int)->Int{require let Some(y)=Some(x); let (a,b):(Int,Int)=(y,2);match Some(a){Some(n)=>{require n>0;n},None=>b}}",
        "fn f()->Set<Int>{{x for x:0..3 if x>0}}fn g()->Map<Int,Int>{{k->k+1 for k:0..3}}",
        "fn f(xs:Seq<Int>)->Int{xs[0]+xs.slice(0,1).head()}fn t()->Int{(1,2).0}",
        "action f()->Int{any x:0..3{any{x,x+1}}}action r()->Int{random x in {1,2}{x}}",
        "fn p()->Temporal{within(3){always(|s:Int|s>0)}}",
        "spec s{init=S::init;next=S::next;fairness=[];}model m{spec=s;refines=[b::s via S::view];}",
    ] {
        stable(source);
    }
    let nested = stable("action f()->Int{any x:0..3{any{x,x+1}}}");
    assert!(nested.contains("any x: 0..3 { x, x + 1 }"), "{nested}");
}

#[test]
fn a_redundant_choice_in_a_bound_any_is_flattened() {
    let out = stable("action next(self)->State{any p:Proc{any{self.read(p),self.write(p)}}}");
    assert!(out.contains("any p: Proc { self.read(p), self.write(p) }"), "{out}");
    // Each redundant choice, at any depth, and a trailing comma and block arms keep.
    let out = stable(
        "action n(self)->S{any p:P{any{any q:Q{any{self.a(p,q),{require ok;self.b(q)},}},self.c(p)}}}",
    );
    let expected = "action n(self) -> S {
    any p: P {
        any q: Q {
            self.a(p, q),
            {
                require ok;
                self.b(q)
            },
        },
        self.c(p),
    }
}
";
    assert_eq!(out, expected);
    // A comment between arms stays between them.
    let out = stable("action n(self)->S{any p:P{any{self.a(p), // then\n self.b(p)}}}");
    assert!(out.contains("self.a(p), // then\n"), "{out}");
    assert!(!out.contains("any {"), "{out}");
}

#[test]
fn a_choice_that_is_not_redundant_or_has_a_comment_beside_it_stays() {
    for source in [
        // The outer body binds or guards first: the choice is its step, not its arms.
        "action n(self)->S{any p:P{let q=p;any{self.a(q),self.b(q)}}}",
        "action n(self)->S{any p:P{require ok;any{self.a(p),self.b(p)}}}",
        // One arm is a choice of one step, a different step tree from the step itself.
        "action n(self)->S{any p:P{any{self.a(p)}}}",
        // Parentheses, an outer `any` without binders, and an inner one with binders.
        "action n(self)->S{any p:P{(any{self.a(p),self.b(p)})}}",
        "action n(self)->S{any{any{self.a(),self.b()},self.c()}}",
        "action n(self)->S{any p:P{any q:Q{self.a(p,q),self.b(q)}}}",
        // A comment beside a token the rewrite would remove.
        "action n(self)->S{any p:P{// either\nany{self.a(p),self.b(p)}}}",
        "action n(self)->S{any p:P{any /* either */ {self.a(p),self.b(p)}}}",
        "action n(self)->S{any p:P{any{/* first */ self.a(p),self.b(p)}}}",
        "action n(self)->S{any p:P{any{self.a(p),self.b(p) /* last */}}}",
        "action n(self)->S{any p:P{any{self.a(p),self.b(p)} // done\n}}",
    ] {
        let out = stable(source);
        let tokens = |s: &str| lex(s).unwrap().into_iter().map(|t| t.tok).collect::<Vec<_>>();
        assert_eq!(tokens(&out), tokens(source), "{out}");
    }
}

#[test]
fn small_constructs_stay_flat_and_large_ones_break() {
    let small = stable("fn f(x:Bool)->Int{if x{1}else{2}}");
    assert!(small.contains("if x { 1 } else { 2 }"), "{small}");
    let large = stable(
        "fn f()->Int{if CHECK_READ_OR_A_MUCH_LONGER_CONDITION_THAT_DOES_NOT_FIT{any{one(visible-self.stale)}}else{visible}}",
    );
    assert!(
        large.contains("if CHECK_READ_OR_A_MUCH_LONGER_CONDITION_THAT_DOES_NOT_FIT {"),
        "{large}"
    );
    assert!(large.contains("} else {"), "{large}");
    assert!(!large.contains("THAT_DOES_NOT_FIT { any"), "{large}");

    let update = stable(
        "action a(self)->S{(S{..self,revision:1,phone:false,stale:self.approved,reply:RevokedAll}).probe()}",
    );
    assert!(update.contains("S {\n"), "{update}");
    assert!(update.contains("}.probe()"), "{update}");
    assert!(!update.contains("(S"), "{update}");
    assert!(update.contains("reply: RevokedAll,"), "{update}");

    let list = stable(
        "model m{invariants=[State::current_approval_at_issue,State::issues_only_once,State::sign_out_is_local];}",
    );
    assert!(list.contains("[\n"), "{list}");
    assert!(list.contains("State::sign_out_is_local,"), "{list}");

    let consts = stable("const A:Int=1;const B:Int=2;fn f()->Int{A}");
    assert!(consts.contains("const A: Int = 1;\nconst B: Int = 2;\n\n"), "{consts}");

    let variants = stable("type A=|B|C|D;");
    assert_eq!(variants, "type A =\n    | B\n    | C\n    | D;\n");
}

#[test]
fn record_fields_keep_small_conditionals_inline_and_indent_large_values() {
    let small = stable(
        "impl State{fn read(self)->State{let visible=self.issued-self.revoked;Self{..self,readers:if CHECK_READ{visible-self.stale}else{visible}}}}",
    );
    assert!(
        small.contains(
            "            readers: if CHECK_READ { visible - self.stale } else { visible },"
        ),
        "{small}"
    );
    let large = stable(
        "impl State{fn read(self)->State{Self{..self,readers:if CHECK_READ_OR_MUCH_LONGER_THING{any{one(visible-self.stale)}}else{visible}}}}",
    );
    assert!(large.contains("            readers:\n                if CHECK_READ_OR_MUCH_LONGER_THING {\n                    any { one(visible - self.stale) }\n                } else {\n                    visible\n                },"), "{large}");

    let chain = stable(
        "fn pull()->Reply{let reply=if repeat&&ONE_PULL{Spent}else if tv in self.stale&&CHECK_APPROVAL{Denied}else{Granted};reply}",
    );
    assert!(chain.contains("if repeat && ONE_PULL {\n"), "{chain}");
    assert!(chain.contains("} else if tv in self.stale && CHECK_APPROVAL {\n"), "{chain}");
    assert!(chain.lines().all(|line| line.len() <= 100), "{chain}");
}

#[test]
fn added_commas_are_measured_at_width_boundaries() {
    for width in 50..110 {
        let name = "x".repeat(width);
        stable(&format!("fn f()->S{{S{{a:wrap({name},1),b:if ready{{other}}else{{last}}}}}}"));
        stable(&format!("const Values:Seq<Int> = [wrap({name},1),wrap(other,2)];"));
    }
}

#[test]
fn property_lists_and_const_groups_have_deliberate_boundaries() {
    assert_eq!(
        stable("model m{invariants=[One,Two,Three];step_properties=[One,Two];}"),
        "model m {\n    invariants = [\n        One,\n        Two,\n        Three,\n    ];\n    step_properties = [\n        One,\n        Two,\n    ];\n}\n"
    );
    assert_eq!(
        stable("const A:Int=1;\n\nconst B:Int=2;"),
        "const A: Int = 1;\nconst B: Int = 2;\n"
    );
    let free_list = stable("const Values:Seq<Int> = [1,2,3];");
    assert!(free_list.contains("[1, 2, 3]"), "{free_list}");
}

#[test]
fn punctuation_changes_are_limited_to_collections_and_record_receivers() {
    // A nested comma belongs to the tuple, not to the quantifier's block.
    let block = stable("fn p()->Bool{all i:Int,j:Int{contains((i,j),{0,1}) && true}}");
    assert!(!block.contains("true,") && !block.contains("},\n"), "{block}");
    // Keep context-required and comment-adjacent parentheses, and operator precedence.
    for source in [
        "fn f()->Bool{if (S{x:1}).ok(){true}else{false}}",
        "fn f()->S{(/* receiver */ S{x:1}).probe()}",
        "fn f()->Int{(a+b).method()}",
    ] {
        let out = stable(source);
        let tokens = |s: &str| lex(s).unwrap().into_iter().map(|t| t.tok).collect::<Vec<_>>();
        assert_eq!(tokens(&out), tokens(source), "{out}");
    }
    assert!(stable("fn f()->S{((S{x:1})).probe()}").contains("S { x: 1 }.probe()"));
    for source in [
        "type A=B|C;",
        "type A=|B /* first */ |C{x:Int};",
        "type A=|B|C;fn f(x:A)->Int{match x{B|C=>1}}",
        "type A=|B /* first\n   continuation */ |C;",
    ] {
        stable(source);
    }
}

#[test]
fn long_lists_wrap_and_empty_sources_are_empty() {
    let source = format!(
        "const N:Seq<Int> = [{}];",
        (0..60).map(|i| i.to_string()).collect::<Vec<_>>().join(",")
    );
    let out = stable(&source);
    assert!(out.lines().count() > 3, "{out}");
    assert!(out.lines().all(|line| line.len() <= 100), "{out}");
    assert_eq!(format(" \t\r\n").unwrap(), "");
    assert_eq!(stable("// only"), "// only\n");
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_dir() {
            collect(&entry.path(), out);
        } else if entry.path().extension().is_some_and(|s| s == "spock") {
            out.push(entry.path());
        }
    }
}

#[test]
fn ordinary_repository_corpus_is_idempotent_in_memory() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    for dir in ["specs", "examples", "crates/spock/tests/fixtures", "editors/test/fixtures"] {
        collect(&root.join(dir), &mut files);
    }
    let mut parsed = 0;
    for path in files {
        let source = fs::read_to_string(&path).unwrap();
        if parse(&source).is_err() {
            assert!(format(&source).is_err());
            continue;
        }
        let out = format(&source).unwrap_or_else(|e| panic!("{}: {}", path.display(), e.message));
        assert_eq!(
            format(&out).unwrap_or_else(|e| panic!("{}: {}", path.display(), e.message)),
            out,
            "{}",
            path.display()
        );
        parsed += 1;
    }
    assert!(parsed > 100, "only {parsed} parseable files tested");
}

#[test]
fn diverse_whitespace_and_comments_preserve_the_valid_stream() {
    let seed = "fn f(x:i8)->i8{let a=-128i8; if x>0i8 {x<<1} else {- 1i8}}";
    let tokens = lex(seed).unwrap();
    let mut variants = std::collections::HashSet::new();
    for variant in 0..80 {
        let mut state = variant as u64 + 1;
        let mut source = String::new();
        for (i, t) in tokens.iter().enumerate().filter(|(_, t)| t.tok != Tok::Eof) {
            if i > 0 {
                let p = &tokens[i - 1];
                let adjacent = p.span.hi == t.span.lo
                    && matches!(
                        (&p.tok, &t.tok),
                        (Tok::Punct(Punct::Lt), Tok::Punct(Punct::Lt))
                            | (Tok::Punct(Punct::Gt), Tok::Punct(Punct::Gt))
                            | (Tok::Punct(Punct::Minus), Tok::BitVec(_))
                    );
                if !adjacent {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    source.push_str(
                        [" ", "\n", "\t", " /* λ */ ", " // note\n"][(state % 5) as usize],
                    );
                }
            }
            source.push_str(&seed[t.span.lo as usize..t.span.hi as usize]);
        }
        stable(&source);
        assert!(variants.insert(source), "duplicate whitespace variant");
    }
}
