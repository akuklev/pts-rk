(** Accept a decoded original proof and syntax generators for three of its
    physical fields. A continuation receives the original domain, both grades,
    the operand's annotation, and the two results of traversal. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ProofBinaryCodec HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained Observation.
From DirectBinder Require Import Shape Cursor Fields Decode Changed Expressions SyntaxFold Evaluate Traverse Substitute.
Import CommonCodes Core Structural ListNotations.
Definition consumer := Cursor.selector_type 6.
Definition index_at {n} p (s g:Term nat n) := E (project p s g).
Definition answer {n} (s g gb gt ga k:Term nat n) :=
 let h:=Substitute.action ga in let view:=fun p=>project p s g in
 table_apply k [view dom_path;view domain_rank;view family_rank;view arg_domain;
   Traverse.run gb h false false (lift_closed Run.empty);Traverse.run gt h false false (lift_closed Run.empty)].
Local Abbreviation v0 := (var fzero).
Local Abbreviation v1 := (var (fsucc fzero)).
Local Abbreviation v2 := (var (fsucc (fsucc fzero))).
Local Abbreviation v3 := (var (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation v4 := (var (fsucc (fsucc (fsucc (fsucc fzero))))).
Local Abbreviation v5 := (var (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Definition program := lam Run.cell (lam (Shape.G v0) (lam (index_at op_body v1 v0)
 (lam (index_at fam_path v2 v1) (lam (index_at arg_body v3 v2)
 (lam (lift_closed consumer) (answer v5 v4 v3 v2 v1 v0)))))).
Definition inputs {n} (s g:Term nat n) := Arrow (index_at op_body s g)
 (Arrow (index_at fam_path s g) (Arrow (index_at arg_body s g) (Arrow (lift_closed consumer) Run.cell_at))).
Definition program_type := Π Run.cell (Π (Shape.G v0) (inputs v1 v0)).
Theorem checked : Typed ε program program_type.
Proof. Retained.check_term. Qed.
Definition invoke {n} (s g gb gt ga k:Term nat n) := table_apply (lift_closed program) [s;g;gb;gt;ga;k].
Lemma answer_move {m n} (f:Fin m->Term nat n) s g gb gt ga k :
 replace f (answer s g gb gt ga k) = answer (replace f s) (replace f g)
 (replace f gb) (replace f gt) (replace f ga) (replace f k).
Proof.
 unfold answer,Traverse.run,Substitute.action,Traverse.methods,project,table_apply. cbn [map fold_left].
 repeat rewrite replace_application. repeat rewrite replace_lift_closed. reflexivity.
Qed.
Lemma invoke_beta s g gb gt ga k : @invoke 0 s g gb gt ga k =ᵝ answer s g gb gt ga k.
Proof.
 assert (P:@invoke 6 v5 v4 v3 v2 v1 v0 =ᵝ answer v5 v4 v3 v2 v1 v0)
 by (apply (HeadConversionCheck.HeadConversionCheck.compare_sound 128); vm_compute; reflexivity).
 pose proof (replace_equiv (Traverse.env s g gb gt ga k) _ _ P) as H.
 rewrite answer_move in H. unfold invoke,table_apply in *; cbn [fold_left] in *.
 repeat rewrite replace_application in H. rewrite replace_lift_closed in H. exact H.
Qed.
Definition applied c {n m i} (b:Term nat n) (t:Term nat m) (a:Term nat i) k := invoke (encode c) (provide (raw c)) (generate b) (generate t) (generate a) k.

Definition execute p k := bind (ProofBinaryCodec.ProofBinaryCodec.decode p) (fun c=>
 bind (read_parts c) (fun parts=>let '(b,t,a):=parts in Some (applied c b t a k))).
Definition source_call j e k := applied (Expressions.tree j e) (Changed.body j) (Changed.family j) (@term 0 e) k.
Theorem from_original j e k :
 execute (Observation.Check.quote (Expressions.original j e)) k=Some (source_call j e k).
Proof. unfold execute,Observation.Check.quote. rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip.
 change (bind (read_parts (Expressions.tree j e)) (fun parts=>
 let '(b,t,a):=parts in Some (applied (Expressions.tree j e) b t a k)) =Some (source_call j e k)).
 rewrite fields_at_source. reflexivity. Qed.
Definition returned j e k := let r:=Some (result e j) in table_apply k
 [literal (@Changed.dom 0);numeral 1;numeral 2;ground 0;literal (Changed.normal j r);literal (Changed.normal_type j r)].
Local Ltac member := cbn [Fields.paths In]; tauto.
Theorem computes j e k : source_call j e k =ᵝ returned j e k.
Proof.
 unfold source_call,applied. etransitivity; [apply invoke_beta|].
 destruct (Substitute.both j e) as [B T]. unfold read_value,at_body in B,T.
 unfold answer,returned,table_apply; cbn [fold_left].
 assert (get:forall p z, In p Fields.paths -> slice p (Expressions.tree j e)=Some z ->
 project p (encode (Expressions.tree j e)) (provide (raw (Expressions.tree j e))) =ᵝ encode z).
 { intros. etransitivity; [apply project_beta|]. apply field_correct; [assumption|apply seek_slice;assumption]. }
 pose proof (get dom_path (encode_term (@Changed.dom 0)) ltac:(member) eq_refl) as domain.
 pose proof (get domain_rank (encode_nat 1) ltac:(member) eq_refl) as lower.
 pose proof (get family_rank (encode_nat 2) ltac:(member) eq_refl) as upper.
 pose proof (get arg_domain (encode_term (@𝓤 nat 0 0)) ltac:(member) eq_refl) as annotation.
 repeat first [assumption|reflexivity|apply beta_app].
Qed.
Print Assumptions checked.
Print Assumptions computes.
Lemma inputs_move {m n} (f:Fin m->Term nat n) s g :
 replace f (inputs s g) = inputs (replace f s) (replace f g).
Proof.
 unfold inputs,index_at,E,project,Run.cell_at.
 repeat rewrite replace_arrow. repeat rewrite replace_application.
 repeat rewrite replace_lift_closed. reflexivity.
Qed.
Lemma known_field p : In p Fields.paths -> certified p /\ Typed ε (Cursor.reader p) reader_type.
Proof. intro I. split; [exact (proj1 (Forall_forall _ _) Fields.all_transitions p I)|
 exact (proj1 (Forall_forall _ _) Fields.all_readers p I)]. Qed.
Theorem delivered j e k : Typed ε k consumer -> Typed ε (source_call j e k) Run.cell.
Proof.
 intros K. set (c:=Expressions.tree j e). set (s:=encode c). set (g:=provide (raw c)).
 pose proof (tApp checked (Run.quote_typed (raw c))) as P.
 change (Typed ε (app program s) (Π (Shape.G s)
   (replace (transpose (fin_match s (@var nat 0))) (inputs v1 v0)))) in P.
 rewrite inputs_move in P.
 pose proof (tApp P (Shape.provided (raw c))) as Q.
 change (Typed ε (app (app program s) g)
   (replace (fin_match g (@var nat 0)) (inputs (shift s) v0))) in Q.
 rewrite (inputs_move _ (shift s) v0) in Q. change (Typed ε (app (app program s) g) (inputs (subst (shift s) g) g)) in Q.
 rewrite substitute_shift in Q.
 unfold inputs in Q.
 destruct (known_field fam_path ltac:(member)) as [fc fr].
 destruct (known_field arg_body ltac:(member)) as [ac ar].
 pose proof (scoped_at 1 op_body c (Changed.body j) op_body_certified
   ltac:(discriminate) op_reader_typed eq_refl) as B.
 pose proof (scoped_at 1 fam_path c (Changed.family j) fc ltac:(discriminate) fr eq_refl) as F.
 pose proof (scoped_at 1 arg_body c (@term 0 e) ac ltac:(discriminate) ar eq_refl) as A.
 unfold source_call,applied,invoke,table_apply; cbn [fold_left]. rewrite lift_closed_zero.
 eapply arrow_application; [eapply arrow_application; [eapply arrow_application;
 [eapply arrow_application; [exact Q|exact B]|exact F]|exact A]|exact K].
Qed.
Print Assumptions delivered.
