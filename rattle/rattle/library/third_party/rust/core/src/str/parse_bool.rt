// Modified by Anthropic, 2026-12-14

use super::FromStr;

#[derive(Clone, Drop, PartialEq, Eq)]
pub struct ParseBoolError(());

impl FromStr for bool {
    type Err = ParseBoolError;

    ghost from_str_gives = {
        λ text result.
            (result ≡ Ok true ↔ text ≡ [ 0x74, 0x72, 0x75, 0x65 ])
            × (result ≡ Ok false ↔ text ≡ [ 0x66, 0x61, 0x6c, 0x73, 0x65 ])
    };

    fn from_str(text: &str) -> Result<bool, ParseBoolError> {
        match text {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => Err(ParseBoolError(())),
        }
    }
}
