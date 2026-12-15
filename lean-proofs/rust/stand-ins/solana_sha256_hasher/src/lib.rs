//! STAND-IN for `solana_sha256_hasher::hashv` (hand-written). It is only reached through the
//! epoch program's `epoch_vrf_seed`, which the model treats as OPAQUE (gap E-SEED in
//! docs/batch-epoch.md): no theorem depends on this body. Properties of the real sha256 that a
//! theorem needs (collision resistance) are stated as explicit hypotheses instead.
pub struct Hash(pub [u8; 32]);

impl Hash {
    pub fn to_bytes(self) -> [u8; 32] {
        self.0
    }
}

pub fn hashv(vals: &[&[u8]]) -> Hash {
    let _ = vals;
    Hash([0; 32])
}
