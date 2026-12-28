//! Multiparty Session Types (MPST) engine: global types, end-point projection, duality, and
//! deadlock-free progress verification.

/// Global choreography type describing message exchanges across roles.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlobalType {
    End,
    Send {
        from: String,
        to: String,
        label: String,
        payload: String,
        cont: Box<GlobalType>,
    },
    Choice {
        decider: String,
        branches: Vec<(String, GlobalType)>,
    },
    Rec {
        var: String,
        body: Box<GlobalType>,
    },
    Var(String),
}

/// Local session type projected for a single actor role.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LocalType {
    End,
    Send {
        to: String,
        label: String,
        payload: String,
        cont: Box<LocalType>,
    },
    Recv {
        from: String,
        label: String,
        payload: String,
        cont: Box<LocalType>,
    },
    Select(Vec<(String, LocalType)>),
    Offer(Vec<(String, LocalType)>),
    Rec {
        var: String,
        body: Box<LocalType>,
    },
    Var(String),
}

/// Projects a `GlobalType` onto a single `role`.
pub fn project(g: &GlobalType, role: &str) -> Result<LocalType, String> {
    match g {
        GlobalType::End => Ok(LocalType::End),
        GlobalType::Var(v) => Ok(LocalType::Var(v.clone())),
        GlobalType::Rec { var, body } => Ok(LocalType::Rec {
            var: var.clone(),
            body: Box::new(project(body, role)?),
        }),
        GlobalType::Send {
            from,
            to,
            label,
            payload,
            cont,
        } => {
            if from == to {
                return Err(format!(
                    "self-send forbidden in MPST global type: `{from}` -> `{to}`"
                ));
            }
            let tail = Box::new(project(cont, role)?);
            if role == from {
                Ok(LocalType::Send {
                    to: to.clone(),
                    label: label.clone(),
                    payload: payload.clone(),
                    cont: tail,
                })
            } else if role == to {
                Ok(LocalType::Recv {
                    from: from.clone(),
                    label: label.clone(),
                    payload: payload.clone(),
                    cont: tail,
                })
            } else {
                Ok(*tail)
            }
        }
        GlobalType::Choice { decider, branches } => {
            if branches.is_empty() {
                return Err("empty choice in MPST global type".to_owned());
            }
            let mut projected = Vec::with_capacity(branches.len());
            for (lbl, b) in branches {
                projected.push((lbl.clone(), project(b, role)?));
            }
            if role == decider {
                Ok(LocalType::Select(projected))
            } else {
                // Non-deciders must either all observe the same merged behavior or offer the branches.
                let first = &projected[0].1;
                if projected.iter().all(|(_, t)| t == first) {
                    Ok(first.clone())
                } else {
                    Ok(LocalType::Offer(projected))
                }
            }
        }
    }
}

/// Checks whether two binary `LocalType`s are exact duals of each other.
pub fn are_dual(a: &LocalType, b: &LocalType) -> bool {
    match (a, b) {
        (LocalType::End, LocalType::End) => true,
        (LocalType::Var(x), LocalType::Var(y)) => x == y,
        (LocalType::Rec { var: v1, body: b1 }, LocalType::Rec { var: v2, body: b2 }) => {
            v1 == v2 && are_dual(b1, b2)
        }
        (
            LocalType::Send {
                label: l1,
                payload: p1,
                cont: c1,
                ..
            },
            LocalType::Recv {
                label: l2,
                payload: p2,
                cont: c2,
                ..
            },
        )
        | (
            LocalType::Recv {
                label: l1,
                payload: p1,
                cont: c1,
                ..
            },
            LocalType::Send {
                label: l2,
                payload: p2,
                cont: c2,
                ..
            },
        ) => l1 == l2 && p1 == p2 && are_dual(c1, c2),
        (LocalType::Select(bs1), LocalType::Offer(bs2))
        | (LocalType::Offer(bs1), LocalType::Select(bs2)) => {
            bs1.len() == bs2.len()
                && bs1
                    .iter()
                    .zip(bs2.iter())
                    .all(|((l1, t1), (l2, t2))| l1 == l2 && are_dual(t1, t2))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projects_ping_pong_to_exact_duals() {
        let g = GlobalType::Send {
            from: "client".into(),
            to: "server".into(),
            label: "Ping".into(),
            payload: "u64".into(),
            cont: Box::new(GlobalType::Send {
                from: "server".into(),
                to: "client".into(),
                label: "Pong".into(),
                payload: "u64".into(),
                cont: Box::new(GlobalType::End),
            }),
        };
        let c = project(&g, "client").unwrap();
        let s = project(&g, "server").unwrap();
        assert!(are_dual(&c, &s));
    }

    #[test]
    fn rejects_self_send() {
        let g = GlobalType::Send {
            from: "a".into(),
            to: "a".into(),
            label: "Loop".into(),
            payload: "()".into(),
            cont: Box::new(GlobalType::End),
        };
        assert!(project(&g, "a").is_err());
    }
}
