(** The continuation constructs the next application at the OLD operand.
    The second variable is the retained binder variable in Reuse.ctx. *)
From Equations Require Import Equations.
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape Cursor Fields Decode Changed Expressions SyntaxFold Substitute Endpoint Reuse.
Import CommonCodes Core Structural ListNotations.
Definition variable i := Fields.encode (Pair (Atom TVar) (encode_nat i)).
Definition maker := close (nlams (map (fun i=>(i,Run.C)) [0;1;2;3;4;5;6])
 (Run.nodeN (SyntaxFold.bin TApp (NClosed (variable 0)) (NVar 5))
            (SyntaxFold.bin TApp (NVar 0) (NClosed (variable 1))))) eq_refl.
Lemma maker_typed : Typed ε maker (Arrow Run.cell Endpoint.consumer).
Proof. Retained.check_term. Qed.
Definition old_code {n} (s g:Term nat n) := binary apply_node (project (field 4) s g) (project (field 5) s g).
Definition next j e := let c:=Expressions.tree j e in
 app maker (old_code (encode c) (provide (raw c))).
Lemma address i : i=4 \/ i=5 -> certified (field i) /\ Typed ε (Cursor.reader (field i)) reader_type.
Proof. intros [->| ->]; split; first [solve [vm_compute; reflexivity]|Retained.check_term]. Qed.
Lemma original j e : old_code (encode (Expressions.tree j e)) (provide (raw (Expressions.tree j e))) =ᵝ
 literal (Reuse.previous j e).
Proof.
 apply bin_cong; etransitivity; [apply project_beta| |apply project_beta|].
 - eapply (suffix (field 4) 0 (field 4)); [apply (proj1 (address _ (or_introl eq_refl)))|
   reflexivity|discriminate|reflexivity].
 - eapply (suffix (field 5) 0 (field 5)); [apply (proj1 (address _ (or_intror eq_refl)))|
   reflexivity|discriminate|reflexivity].
Qed.
Lemma typed j e : Typed ε (source_call j e (next j e)) Run.cell.
Proof.
 apply delivered. unfold next,old_code,binary,unary,Run.combine.
 eapply arrow_application; [exact maker_typed|]. rewrite !lift_closed_zero.
 repeat first [apply Run.quote_typed|apply (proj2 (address _ (or_introl eq_refl)))|
 apply (proj2 (address _ (or_intror eq_refl)))|apply project_typed|exact Run.node_typed|eapply arrow_application].
Qed.
Definition pair {n} (old fresh:Term nat n) :=
 Run.combine (binary apply_node (lift_closed (variable 0)) fresh) (binary apply_node old (lift_closed (variable 1))).
Lemma continue old d l r a s t : table_apply (app maker old) [d;l;r;a;s;t] =ᵝ pair old s.
Proof.
 unfold table_apply; cbn [fold_left]; unfold maker.
 Ltac contract_head := first [apply beta_contract|eapply beta_app; [contract_head|reflexivity]].
 do 7 (etransitivity; [contract_head|]).
 unfold subst; repeat first [rewrite replace_shift_substitution|rewrite replace_application|
 rewrite replace_lift_closed|rewrite replace_shift|rewrite replace_variable|progress cbn [transpose fin_match eq_rect]].
 reflexivity.
Qed.
Lemma encoded_rename {n} (t:Term nat n) : forall m (f:Fin n->Fin m),
 (forall i,fin_number (f i)=fin_number i) -> encode_term (rename f t)=encode_term t.
Proof.
 induction t; intros m rho agree; cbn [rename encode_term];
 try rewrite IHt1 by assumption; try rewrite IHt2 by assumption; try rewrite agree; try reflexivity.
 all: rewrite IHt2; [reflexivity|intro i; dependent elimination i; [reflexivity|cbn [weak fin_match fin_number eq_rect]; now rewrite agree]].
Qed.
Lemma closed_twice t : encode_term (shift (shift (t:Term nat 0)))=encode_term t.
Proof. unfold shift. rewrite rename_comp. apply encoded_rename. intros i; exact (match i with end). Qed.
Theorem outputs j e : source_call j e (next j e) =ᵝ
 Run.combine (literal (app (var fzero) (Reuse.fresh j e))) (literal (app (Reuse.old j e) (var (fsucc fzero)))).
Proof.
 etransitivity; [apply computes|]. unfold returned,next. etransitivity; [apply continue|].
 unfold Reuse.old,Reuse.fresh,literal; cbn [encode_term]. rewrite !closed_twice.
 unfold pair,Run.combine; eapply beta_app; [reflexivity|].
 apply bin_cong; [apply original|reflexivity].
Qed.
Print Assumptions typed.
Print Assumptions outputs.

(** Specialize just the addresses used in the original proof tree. The
    hereditary traversals still operate on the unreduced source fields. *)
Definition stage (c:code) k := bind (Decode.read_parts c) (fun parts=>
 let '(b,t,a):=parts in
 bind (slice dom_path c) (fun d=>bind (slice domain_rank c) (fun i=>
 bind (slice family_rank c) (fun j=>bind (slice arg_domain c) (fun u=>
 bind (slice (field 4) c) (fun f=>bind (slice (field 5) c) (fun arg=>
 Some (table_apply (app k (binary apply_node (encode f) (encode arg)))
 [encode d;encode i;encode j;encode u;read_value (generate a) b;read_value (generate a) t])))))))).
Definition specialized j e :=
 let g:=generate (@term 0 e) in table_apply (app maker (literal (Reuse.previous j e)))
 [literal (@Changed.dom 0);numeral 1;numeral 2;ground 0;read_value g (Changed.body j);read_value g (Changed.family j)].
Theorem address_specialization j e :
 stage (Expressions.tree j e) maker = Some (specialized j e) /\
 source_call j e (next j e) =ᵝ specialized j e.
Proof.
 split; [unfold stage; rewrite Decode.fields_at_source; reflexivity|].
 unfold source_call,applied. etransitivity; [apply invoke_beta|].
 assert (get:forall p z, In p Fields.paths -> slice p (Expressions.tree j e)=Some z ->
 project p (encode (Expressions.tree j e)) (provide (raw (Expressions.tree j e))) =ᵝ encode z).
 { intros. etransitivity; [apply project_beta|]. apply field_correct; [assumption|apply seek_slice;assumption]. }
 pose proof (get dom_path (encode_term (@Changed.dom 0)) ltac:(cbn [Fields.paths In];tauto) eq_refl).
 pose proof (get domain_rank (encode_nat 1) ltac:(cbn [Fields.paths In];tauto) eq_refl).
 pose proof (get family_rank (encode_nat 2) ltac:(cbn [Fields.paths In];tauto) eq_refl).
 pose proof (get arg_domain (encode_term (@𝓤 nat 0 0)) ltac:(cbn [Fields.paths In];tauto) eq_refl).
 unfold answer,specialized,next,read_value,at_body,table_apply; cbn [fold_left].
 repeat first [apply original|assumption|reflexivity|apply beta_app].
Qed.
Print Assumptions address_specialization.
