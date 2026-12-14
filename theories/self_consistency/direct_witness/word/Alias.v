(** The integer decoder accepts a one-element list whose digit is the
    entire number. The parser drops that element as its leading sentinel. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes.
From DirectWitness Require Import Machine Observation.
From DirectBinder Require Import Shape Cursor Fields.
From DirectBinary Require Import Dictionary Unpack Parse Second Control.
Import ListNotations.

Definition singleton p := fork (num p) tip.

Lemma integer_singleton p : run integer (singleton p) = num p.
Proof.
 change (run bit (fork (num p) tip) = num p).
 unfold bit. apply (add_run _ _ _ 0 p); reflexivity.
Qed.

Lemma parser_singleton p : run Parse.parser (singleton p) = tip.
Proof. reflexivity. Qed.

Lemma empty_is_no_source c : Cursor.raw c <> tip.
Proof. destruct c; discriminate. Qed.

Definition aligned (word : tree) p :=
 forall c, Parse.BC.decode p = Some c -> run Parse.parser word = Cursor.raw c.

Theorem accepted_application j :
 let p := Check.quote (Second.before j) in
 let w := proj1_sig (Control.witness j) in
 accepts Published.ProofTrace p w = true /\
 Parse.BC.decode p = Some (Second.source j) /\
 run integer (Dictionary.number p) = run integer (singleton p) /\
 run Parse.parser (Dictionary.number p) = Cursor.raw (Second.source j) /\
 ~ aligned (singleton p) p /\
 Cursor.seek Fields.op_child (run Parse.parser (singleton p)) = None /\
 Cursor.seek Fields.arg_child (run Parse.parser (singleton p)) = None.
Proof.
 cbv zeta.
 assert (D : Parse.BC.decode (Check.quote (Second.before j)) = Some (Second.source j)).
 { exact (Parse.BC.roundtrip (Second.source j)). }
 split; [exact (proj2_sig (Control.witness j))|].
 split; [exact D|].
 split; [rewrite integer_ok,integer_singleton; reflexivity|].
 split; [exact (parse_selected _ _ D)|].
 split; [|split;reflexivity].
 intro H. apply (empty_is_no_source (Second.source j)).
 symmetry; exact (H _ D).
Qed.

Print Assumptions integer_singleton.
Print Assumptions parser_singleton.
Print Assumptions accepted_application.
