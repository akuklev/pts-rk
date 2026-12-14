(** Recover the three syntax generators at physical addresses in the
    original proof codec. This reader is partial on arbitrary inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
 ProofBinaryCodec.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Retained Observation.
From DirectBinder Require Import Shape Cursor Fields Changed Expressions SyntaxFold.
Import CommonCodes Core Structural ListNotations.
Definition op_body := op_child ++ field 4.
Lemma op_body_certified : certified op_body.
Proof. vm_compute; reflexivity. Qed.
Lemma op_reader_typed : Typed ε (Cursor.reader op_body) Cursor.reader_type.
Proof. Retained.check_term. Qed.
Fixpoint slice p c := match p with
 | []=>Some c
 | d::ds=>match c with Pair l r=>slice ds (if d:bool then r else l) | Atom _=>None end end.
Lemma seek_slice p c u : slice p c=Some u -> seek p (raw c)=Some (raw u).
Proof.
 revert c; induction p as [|d p I]; intros c H; [injection H as <-; reflexivity|].
 destruct c as [tag|l r]; [discriminate|]. destruct d; apply I,H.
Qed.
Definition scoped p c := bind (slice p c) (fun u=>decode_term u 1).
Definition has_rule p c rank := match slice (p++[true;false;false]) c with
 | Some tag=>ExplicitProofChecker.code_eqb tag (encode_nat rank) | None=>false end.
Definition read_parts c := if (has_rule [] c 6 && has_rule op_child c 5 && has_rule arg_child c 5)%bool then bind (scoped op_body c) (fun b=>bind (scoped fam_path c)
 (fun t=>bind (scoped arg_body c) (fun a=>Some (b,t,a)))) else None.
Definition from_number p := bind (ProofBinaryCodec.decode p) read_parts.
Theorem fields_at_source j e : read_parts (Expressions.tree j e) =
 Some (Changed.body j, Changed.family j, @Expressions.term 0 e).
Proof.
 unfold read_parts,scoped.
 change (bind (decode_term (encode_term (Changed.body j)) 1) (fun b=>
 bind (decode_term (encode_term (Changed.family j)) 1) (fun t=>
 bind (decode_term (encode_term (@Expressions.term 0 e)) 1) (fun a=>Some (b,t,a))))=Some (Changed.body j, Changed.family j, @Expressions.term 0 e)).
 now rewrite !term_roundtrip.
Qed.
Theorem physical_input j e : from_number (Observation.Check.quote (Expressions.original j e)) =
 Some (Changed.body j,Changed.family j,@Expressions.term 0 e).
Proof. unfold from_number,Observation.Check.quote. rewrite ProofBinaryCodec.roundtrip. apply fields_at_source. Qed.
Definition project {n} p (c g:Term nat n) := app (app (lift_closed (Cursor.reader p)) c) g.
Lemma project_beta p c g : @project 0 p c g =ᵝ observe p 0 g.
Proof.
 unfold project; rewrite lift_closed_zero. unfold Cursor.reader.
 etransitivity; [eapply beta_app; [apply beta_contract|reflexivity]|].
 etransitivity; [apply beta_contract|].
 unfold observe,choose,subst; cbn [replace].
 repeat rewrite replace_lift_closed. reflexivity.
Qed.
Lemma project_typed p c : Typed ε (Cursor.reader p) reader_type ->
 Typed ε (project p (encode c) (provide (raw c))) Run.cell.
Proof.
 intro H. pose proof (tApp H (Run.quote_typed (raw c))) as R.
 unfold reader_type,Shape.G in R. structural_substitution_in R.
 unfold project; rewrite lift_closed_zero. eapply arrow_application; [exact R|apply Shape.provided].
Qed.
Lemma scoped_at n p c (t:Term nat n) : certified p -> p<>[] -> Typed ε (Cursor.reader p) reader_type ->
 slice p c=Some (encode_term t) ->
 Typed ε (generate t) (E (project p (encode c) (provide (raw c)))).
Proof.
 intros cert nonempty rd found. eapply tConv; [apply generated| |].
 - eapply arrow_application; [apply SyntaxFold.sorted|apply project_typed,rd].
 - apply beta_app; [reflexivity|symmetry]. etransitivity; [apply project_beta|].
   eapply (suffix p 0 p); [exact cert|reflexivity|exact nonempty|exact (seek_slice _ _ _ found)].
Qed.
Print Assumptions physical_input.
Print Assumptions scoped_at.
