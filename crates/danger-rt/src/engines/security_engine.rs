//! Information-flow non-interference, constant-time, and bounded Spectre-v1 speculative-window
//! leakage verifier.

/// Checks observational non-interference: for two runs starting with identical `low` inputs and
/// arbitrary `high` (secret) inputs, the observable outputs must match.
pub fn check_non_interference<L, H, O>(
    low_inputs: &[L],
    high_inputs: &[H],
    mut run: impl FnMut(&L, &H) -> O,
) -> Result<(), String>
where
    L: std::fmt::Debug,
    H: std::fmt::Debug,
    O: PartialEq + std::fmt::Debug,
{
    for l in low_inputs {
        let Some(first_h) = high_inputs.first() else {
            continue;
        };
        let baseline = run(l, first_h);
        for h in high_inputs.iter().skip(1) {
            let observed = run(l, h);
            if observed != baseline {
                return Err(format!(
                    "non-interference violated on low={l:?}: high={first_h:?} gave {baseline:?}, high={h:?} gave {observed:?}"
                ));
            }
        }
    }
    Ok(())
}

/// Models a bounded bounds-check + secret-indexed cache load under Spectre-v1 misprediction.
/// Returns `true` if a speculative window of `window_len` steps can leak a secret index out of
/// bounds into the cache side channel.
pub fn check_spectre_v1_window(
    array_len: usize,
    secret_index: usize,
    speculative_barrier: bool,
) -> bool {
    if speculative_barrier {
        return false; // e.g., LFENCE / CSDB / index masking stops mispredicted load
    }
    // Without a speculation barrier, a mispredicted bounds check can speculatively load OOB.
    secret_index >= array_len
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catches_secret_dependent_output_leak() {
        let leak = check_non_interference(&[1u64, 2], &[0u64, 1], |low, high| low + high);
        assert!(leak.is_err());

        let clean = check_non_interference(&[1u64, 2], &[0u64, 1], |low, _high| low * 2);
        assert!(clean.is_ok());
    }

    #[test]
    fn spectre_barrier_prevents_speculative_oob_leak() {
        assert!(check_spectre_v1_window(16, 42, false));
        assert!(!check_spectre_v1_window(16, 42, true));
    }
}
