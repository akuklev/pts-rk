// Shared by the build-time encoder and the tagged interpreter.
pub(super) const MAX_ARITY: usize = 12;
pub(super) const MAX_REPLACEMENT: usize = 15;
pub(super) const MAX_SYMBOLS: usize = 1024;
pub(super) const BOUNDARY: usize = 2 * MAX_ARITY;
pub(super) const STRIDE: usize = MAX_ARITY + 1;
const _: () = assert!(BOUNDARY + MAX_REPLACEMENT * STRIDE <= 256);
