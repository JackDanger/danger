// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes each item as the prover quotes it, in the form of a listing of antt's checker.

use antt::{Fields, Term};
use codegen::Unit;
use mir::Declaration;

pub fn of_crates(crates: &[Unit]) -> String {
    let mut out = String::new();
    for (number, unit) in crates.iter().enumerate() {
        write_crate(&mut out, number, unit);
    }
    out
}

fn write_crate(out: &mut String, number: usize, unit: &Unit) {
    let mut lists = [
        String::new(),
        String::new(),
        String::new(),
        String::new(),
        String::new(),
    ];
    for (index, it) in unit.functions().iter().enumerate() {
        let name = format!("\"Quoted-{number}.function-{index}\"");
        write_item(out, &name, "Function", &quote::quote_function(it.item()));
        lists[2].push_str(&format!("record {{0 = {}; 1 = {name}}} ∷ ", it.id().to_bits()));
    }
    for (index, it) in unit.declarations().iter().enumerate() {
        let name = format!("\"Quoted-{number}.declaration-{index}\"");
        let (list, ty, term) = match it.item().get() {
            Declaration::Type(own) => (0, "TypeDefinition", quote::quote_type_definition(own)),
            Declaration::Impl(own) => (1, "Impl", quote::quote_impl(own)),
            Declaration::Static(own) => (3, "Static", quote::quote_static(own)),
            Declaration::ThreadLocal(own) => (4, "ThreadLocal", quote::quote_thread_local(own)),
        };
        write_item(out, &name, ty, &term);
        if list == 3 {
            lists[list].push_str(&format!("{name} ∷ "));
        } else {
            lists[list].push_str(&format!("record {{0 = {}; 1 = {name}}} ∷ ", it.id().to_bits()));
        }
    }
    out.push_str(&format!(
        "\"Quoted-{number}.code\" = record {{types = {}[]; impls = {}[]; functions = {}[]; statics = {}[]; thread_locals = {}[]}}\n",
        lists[0], lists[1], lists[2], lists[3], lists[4],
    ));
}

fn write_item(out: &mut String, name: &str, ty: &str, term: &Term) {
    out.push_str(&format!("{name} : \"RattleLanguage.Syntax.{ty}\"\n{name} = "));
    write_term(out, term);
    out.push('\n');
}

#[derive(Clone, Copy)]
enum Next<'a> {
    Term(&'a Term),
    Fields(&'a Fields),
    Text(&'static str),
}

/// A loop, since a body nests as deeply as it is long.
fn write_term(out: &mut String, term: &Term) {
    let mut waiting = vec![Next::Term(term)];
    while let Some(next) = waiting.pop() {
        match next {
            Next::Text(text) => out.push_str(text),
            Next::Fields(Fields::Empty) => out.push('}'),
            Next::Fields(Fields::Field(name, value, rest)) => {
                out.push_str(&format!("{} = ", name.as_str()));
                waiting.extend([
                    Next::Fields(&**rest),
                    Next::Text("; "),
                    Next::Term(&**value),
                ]);
            }
            Next::Term(Term::Global(path, name)) => {
                out.push('"');
                for part in path.names() {
                    out.push_str(part.as_str());
                    out.push('.');
                }
                out.push_str(name.as_str());
                out.push('"');
            }
            Next::Term(Term::Number(n)) => out.push_str(&format!("{n}")),
            Next::Term(Term::WideNumber(n)) => out.push_str(&format!("{n}")),
            Next::Term(Term::Apply(head, argument)) => {
                out.push('(');
                waiting.extend([Next::Text(")"), Next::Term(&**argument), Next::Text(" ")]);
                waiting.push(Next::Term(&**head));
            }
            Next::Term(Term::Pair(first, second)) => {
                out.push('(');
                waiting.extend([Next::Text(")"), Next::Term(&**second), Next::Text(", ")]);
                waiting.push(Next::Term(&**first));
            }
            Next::Term(Term::Record(fields)) => {
                out.push_str("record {");
                waiting.push(Next::Fields(&**fields));
            }
            // Quoted MIR has no other form, and antt refuses this.
            Next::Term(_) => out.push('?'),
        }
    }
}
