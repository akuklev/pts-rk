From Corelib Require Import Extraction ExtrOcamlBasic.
From Hw Require Import Hilbert Theories ProofCode.
From ProofLines Require Import PinnedReplay Replay.
Extraction Language OCaml.
Extract Inductive comparison => "[ `Eq | `Lt | `Gt ]"
  [ "`Eq" "`Lt" "`Gt" ].
Extraction "hw_checker.ml" verify_for expand_line check_proof.
