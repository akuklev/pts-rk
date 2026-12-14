(** Write the missing formation certificate in original PTS syntax.
    The inputs are the old context, the beta argument's rank, and the
    context certificate of the variable rule. All three are source fields. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
 ContextLookupCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape Cursor Fields Decode.
From DirectAdmission Require Import Neutral.
Import Core CommonCodes Structural ListNotations.
Inductive template := constant (c:code) | context | level | premise | pair (x y:template).
Fixpoint sequence xs := match xs with []=>constant (Atom GEmpty) | x::rest=>pair x (sequence rest) end.
Definition tag t := constant (Atom t).
Definition number i := constant (encode_nat i).
Definition sort i := pair (tag TSort) i.
Definition U := sort (number 0).
Definition raw_typ n D t A := pair (tag CVar) (pair n (pair D (pair t A))).
Definition certificate j rule fields kids :=
 pair j (pair (pair (number rule) (sequence fields)) (sequence kids)).
Definition ax n D i wf := certificate (raw_typ n D (sort i) U) 2 [n;D;i] [wf].
Definition recipe :=
 let d:=number 1 in let ds:=number 2 in
 let dom:=ax d context (number 0) premise in
 let ext:=pair (tag GExtend) (pair context U) in
 let wf:=certificate (pair (tag GEmpty) (pair ds ext)) 1 [d;context;U;number 0] [dom] in
 let cod:=ax ds ext level wf in
 let product:=pair (tag TPi) (pair U (sort level)) in
 certificate (raw_typ d context product (sort (number 1))) 4
   [d;context;U;sort level;number 0;number 0] [dom;cod].
Fixpoint fill t D i wf := match t with
 | constant c=>c | context=>D | level=>i | premise=>wf | pair l r=>Pair (fill l D i wf) (fill r D i wf) end.
Fixpoint build {n} t (D i wf:Term nat n) := match t with
 | constant c=>lift_closed (Fields.encode c) | context=>D | level=>i | premise=>wf
 | pair l r=>Run.combine (build l D i wf) (build r D i wf) end.
Lemma quoted t D i wf : build t (Fields.encode D) (Fields.encode i) (Fields.encode wf) =
 Fields.encode (fill t D i wf).
Proof. induction t; cbn [build fill]; try reflexivity; [apply lift_closed_zero|now rewrite IHt1,IHt2]. Qed.
Lemma naturality t {n m} (f:Fin n->Term nat m) D i wf :
 replace f (build t D i wf) = build t (replace f D) (replace f i) (replace f wf).
Proof.
 induction t; cbn [build]; try reflexivity; [apply replace_lift_closed|].
 unfold Run.combine; rewrite !replace_application,replace_lift_closed,IHt1,IHt2; reflexivity.
Qed.
Definition writer := lam Run.cell (lam Run.cell_at (lam Run.cell_at (build recipe
 (var (fsucc (fsucc fzero))) (var (fsucc fzero)) (var fzero)))).
Definition writer_type := Arrow Run.cell (Arrow Run.cell (Arrow Run.cell Run.cell)).
Lemma writer_typed : Typed ε writer writer_type.
Proof. Retained.check_term. Qed.
Definition call {n} (D i wf:Term nat n) := app (app (app (lift_closed writer) D) i) wf.
Lemma call_beta D i wf : @call 0 D i wf =ᵝ build recipe D i wf.
Proof.
 unfold call,writer; rewrite lift_closed_zero. generalize recipe; intro tree.
 etransitivity; [eapply beta_app; [eapply beta_app; [apply beta_contract|reflexivity]|reflexivity]|].
 unfold subst; cbn [replace]; rewrite naturality.
 etransitivity; [eapply beta_app; [apply beta_contract|reflexivity]|].
 unfold subst; cbn [replace]; rewrite naturality.
 etransitivity; [apply beta_contract|]. unfold subst. rewrite naturality. cbn [replace fin_match transpose]. rewrite ?replace_shift. repeat rewrite replace_shift_substitution. change (build tree (subst (shift D) i) i wf =ᵝ build tree D i wf). rewrite substitute_shift. reflexivity.
Qed.
Definition Dpath := Fields.field 1.
Definition Rpath := op_child ++ arg_child ++ Fields.field 5 ++ [true].
Definition Wpath := op_child ++ op_child ++ op_child.
Definition program := lam Run.cell (lam (Shape.G V0)
 (call (observe Dpath 0 V0) (observe Rpath 0 V0) (observe Wpath 0 V0))).
Lemma program_typed : Typed ε program reader_type.
Proof. Retained.check_term. Qed.
Definition original j := ExplicitProofChecker.quote_typing (Neutral.source j).
Definition target j := ExplicitProofChecker.quote_typing (Neutral.reconstructed j).
Definition wf_code j := ExplicitProofChecker.quote_context (Neutral.context_ok j).
Definition ctx_code j := ContextLookupCodes.encode_ctx (Neutral.ctx j).
Lemma physical j : slice Dpath (original j) = Some (ctx_code j) /\
 slice Rpath (original j) = Some (encode_nat j) /\ slice Wpath (original j) = Some (wf_code j).
Proof. repeat split. Qed.
Lemma expansion j : fill recipe (ctx_code j) (encode_nat j) (wf_code j) = target j.
Proof. reflexivity. Qed.
Lemma read_physical p c x : certified p -> p<>[] -> slice p c=Some x ->
 observe p 0 (provide (raw c)) =ᵝ Fields.encode x.
Proof. intros H N E. eapply (suffix p 0 p); [exact H|reflexivity|exact N|apply seek_slice,E]. Qed.
Theorem produces j : app (app program (Fields.encode (original j))) (provide (raw (original j)))
 =ᵝ Fields.encode (target j).
Proof.
 unfold program. etransitivity; [eapply beta_app; [apply beta_contract|reflexivity]|].
 etransitivity; [apply beta_contract|].
 change (call (observe Dpath 0 (provide (raw (original j))))
  (observe Rpath 0 (provide (raw (original j)))) (observe Wpath 0 (provide (raw (original j)))) =ᵝ Fields.encode (target j)).
 destruct (physical j) as [D [R W]].
 transitivity (call (Fields.encode (ctx_code j)) (Fields.encode (encode_nat j)) (Fields.encode (wf_code j))).
 - unfold call. apply beta_app; [apply beta_app; [apply beta_app; [reflexivity|]|]|].
   + eapply read_physical; [vm_compute; reflexivity|discriminate|exact D].
   + eapply read_physical; [vm_compute; reflexivity|discriminate|exact R].
   + eapply read_physical; [vm_compute; reflexivity|discriminate|exact W].
 - etransitivity; [apply call_beta|]. rewrite quoted,expansion; reflexivity.
Qed.
Print Assumptions writer_typed.
Print Assumptions program_typed.
Print Assumptions produces.
