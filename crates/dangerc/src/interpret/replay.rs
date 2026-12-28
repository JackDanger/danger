//! Takes the steps of a run that the prover names, so that it is known to be one of the program.

use std::collections::HashSet;

use danger_rt::{Oracle, Status};

use super::eval::Flow;
use super::value::Value;
use super::{asked, deep, load, pid, stepped, told};

/// The most steps that a replay takes, over all the choices in them.
const REPLAYED: usize = 20_000;

/// Whether the claim is false in a state that the program reaches when these processes, in this order,
/// each take one step. Every choice in a step is taken. An error says why the interpreter cannot tell.
pub fn replayed(checker: &str, features: &[String], movers: &[String], claim: &str) -> Result<bool, String> {
    deep(|| replay(checker, features, movers, claim))
}

fn replay(checker: &str, features: &[String], movers: &[String], claim: &str) -> Result<bool, String> {
    let loaded = load(checker, features)?;
    let told_of = |flow: Flow| match flow {
        Flow::Stop(why) => why,
        Flow::Panic(message) => format!("it panics: {message}"),
        _ => "a jump out of a function".to_string(),
    };
    let ask = |name: &str, state: Option<&Value>, rest: Vec<Value>| asked(&loaded, name, state, rest).map_err(told_of);
    let have = |name: &str, state: Option<&Value>, rest: Vec<Value>| ask(name, state, rest)?.ok_or_else(|| format!("the checker has no `{name}`"));
    if ask("weak_orderings", None, Vec::new())? == Some(Value::Bool(true)) {
        return Err("an access is weaker than `seqcst`".into());
    }
    let init = have("init", None, Vec::new())?;
    let count = have("processes", Some(&init), Vec::new())?;
    let Value::Int(count, _) = count else { return Err("a number of processes that is none".into()) };
    let names = (0..count as usize).map(|k| have("process_name", None, pid(k))).collect::<Result<Vec<_>, _>>()?;
    let closures = |list: &str| -> Result<Vec<(Value, Value)>, String> {
        let all = ask(list, None, Vec::new())?;
        Ok(all.iter().flat_map(|all| all.parts()).map(|one| (one.parts()[0].clone(), one.parts()[1].clone())).collect())
    };
    let constraints = closures("constraints")?;
    let wanted = Value::text(claim);
    let claims: Vec<Value> = closures("invariants")?.into_iter().filter(|(name, _)| *name == wanted).map(|(_, holds)| holds).collect();
    if claims.is_empty() {
        return Err(format!("the checker has no invariant `{claim}`"));
    }
    let allowed = |state: &Value| -> Result<bool, String> {
        for (_, holds) in &constraints {
            if told(&loaded, holds, &[state]).map_err(told_of)? != Value::Bool(true) {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let mut states = vec![init];
    let mut taken = 0;
    for mover in std::iter::once(None).chain(movers.iter().map(Some)) {
        if let Some(mover) = mover {
            let process = names.iter().position(|name| *name == Value::text(mover)).ok_or_else(|| format!("no process is called `{mover}`"))?;
            let mut next = HashSet::new();
            for state in &states {
                let mut prefix = Some(Vec::new());
                while let Some(choices) = prefix {
                    taken += 1;
                    if taken > REPLAYED {
                        return Err("its steps have too many choices".into());
                    }
                    let (mut after, mut oracle) = (state.clone(), Oracle::new(choices));
                    let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| stepped(&loaded, &mut after, process, &mut oracle)));
                    match ran {
                        Ok(Ok(Status::Ran)) => drop(next.insert(after)),
                        // A run ends where it panics, and a step without an end leads nowhere.
                        Ok(Ok(_) | Err(Flow::Panic(_))) | Err(_) => {}
                        Ok(Err(other)) => return Err(told_of(other)),
                    }
                    prefix = oracle.next_prefix();
                }
            }
            states = next.into_iter().collect();
        }
        let mut kept = Vec::new();
        for state in states {
            if !allowed(&state)? {
                continue;
            }
            for holds in &claims {
                if told(&loaded, holds, &[&state]).map_err(told_of)? == Value::Bool(false) {
                    return Ok(true);
                }
            }
            kept.push(state);
        }
        states = kept;
    }
    Ok(false)
}
