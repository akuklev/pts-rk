(** The actual proof-height compiler changes classifiers under unused
    HFinite axioms. The conclusion itself is already a closed base-H theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Syntax.
From Hw Require Import Syntax Hilbert Theories ProofCode.
From Fragments Require CodedFragments.
From AppendixA Require FiniteModel.
From Robinson Require ModelDiagram.
From Interpretation_of_R.functional Require DirectRFirstOrder.
Import ListNotations.
Local Definition atom := Eq (Var 0) (Var 0).
Definition goal := All atom.
Definition bare := [Line atom (Ax (LEqRefl (Var 0))); Line goal (Gen 0)].
Definition padded := [Line (Ex (numeral 1)) (Ax (HNumeral 1));
  Line atom (Ax (LEqRefl (Var 0))); Line goal (Gen 1)].
Definition diagram d :=
  let m := CodedFragments.proof_height d in
  ModelDiagram.sentence m (fun _ => FiniteModel.base m) goal.
Local Abbreviation pts := DirectRFirstOrder.FirstOrder.sentence_translation.

Theorem both_checked :
  check_code_for TH goal (encode_packet_code (Packet TH goal bare)) = true /\
  check_code_for THFinite goal (encode_packet_code (Packet THFinite goal bare)) = true /\
  check_code_for THFinite goal (encode_packet_code (Packet THFinite goal padded)) = true.
Proof. rewrite !check_code_encode; repeat split. Qed.

Theorem different_outputs :
  CodedFragments.proof_height bare = 0 /\ CodedFragments.proof_height padded = 1 /\
  diagram bare <> diagram padded.
Proof. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Local Definition bound_is_application (t : PTSrk.Syntax.Term nat 0) : bool :=
  match t with
  | PTSrk.Syntax.Π _ (PTSrk.Syntax.Π _ (PTSrk.Syntax.Π (PTSrk.Syntax.app _ (PTSrk.Syntax.app _ _)) _)) => true
  | _ => false
  end.

Theorem different_classifiers : pts (diagram bare) <> pts (diagram padded).
Proof. intro same. apply (f_equal bound_is_application) in same.
  change (false = true) in same. discriminate.
Qed.

Print Assumptions both_checked.
Print Assumptions different_outputs.
Print Assumptions different_classifiers.
