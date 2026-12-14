From Stdlib Require Import Lists.List NArith.NArith Lia.
From Hw Require Hilbert Theories ProofCode BitAccess Syntax.
From Uniform Require Import GroundLogic.
From ClosedLine Require Wire Manifest Checker.
Import ListNotations.
Module H := Hw.Syntax.
Local Abbreviation p := (H.Eq (H.Var 0) (H.Var 0)).
Local Abbreviation q := (H.Eq (H.Var 1) (H.Var 1)).
Definition previous := [Hilbert.Line p (Hilbert.Ax (Theories.LEqRefl (H.Var 0)));
                        Hilbert.Line q (Hilbert.Ax (Theories.LEqRefl (H.Var 1)))].
Lemma paid : Manifest.fits 32 previous.
Proof. repeat constructor. Qed.
Lemma skipped_line :
 proves (Checker.fields 32 previous 0 (H.All p)) (Checker.offer 32 2) /\
 rejects (Checker.fields 32 previous 1 (H.All p)) (Checker.offer 32 2) /\
 rejects (Checker.fields 32 previous 2 (H.All p)) (Checker.offer 32 2).
Proof.
 assert(room:length previous<=2)by reflexivity.
 split; [exact (Checker.signed 32 2 previous 0 (H.All p) room paid)|].
 split; [exact (Checker.signed 32 2 previous 1 (H.All p) room paid)|
         exact (Checker.signed 32 2 previous 2 (H.All p) room paid)].
Qed.
Definition packet i := ProofCode.encode_packet_code (ProofCode.Packet Theories.THFinite
 (H.All p) (previous++[Wire.line (H.All p) i])).
Lemma original_checks :
 ProofCode.check_code_for Theories.THFinite (H.All p) (packet 0)=true /\
 ProofCode.check_code_for Theories.THFinite (H.All p) (packet 1)=false /\
 ProofCode.check_code_for Theories.THFinite (H.All p) (packet 2)=false.
Proof.
 unfold packet. rewrite !Checker.packet_check. repeat split;reflexivity.
Qed.
Lemma digit_bound_and_shift :
 BitAccess.pack_fields 2 [4%N;0%N] = BitAccess.pack_fields 2 [0%N;1%N] /\
 BitAccess.field_at 4 (BitAccess.pack_fields 4 [3%N;2%N;0%N]) 1=2%N /\
 BitAccess.field_at 4 (BitAccess.pack_fields 4 [3%N;1%N;2%N]) 1=1%N.
Proof. repeat split; reflexivity. Qed.
Print Assumptions skipped_line.
Print Assumptions original_checks.
Print Assumptions digit_bound_and_shift.
