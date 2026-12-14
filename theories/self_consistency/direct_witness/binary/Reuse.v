(** Assemble both children of the dependent second application. The operator
    is read from the old source. The operand is the newly written formation
    certificate and occurs literally in the new application. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained Machine.
From DirectBinder Require Import Shape Cursor Fields Decode.
From DirectAdmission Require Import Formation Neutral.
From DirectBinary Require Import Parse Unpack Dictionary Second.
Import Core CommonCodes Structural ListNotations.
Definition inner := arg_child++arg_child.
Definition dpath := Formation.Dpath.
Definition jpath := inner++Formation.Rpath.
Definition wpath := inner++Formation.Wpath.
Definition prod x y := Formation.pair (Formation.tag TPi)(Formation.pair x y).
Definition appf x y := Formation.pair (Formation.tag TApp)(Formation.pair x y).
Definition product := prod Formation.U (Formation.sort Formation.level).
Definition operator := Formation.constant (StructuralCodes.encode_term (@Second.poly 1)).
Definition label := Formation.raw_typ (Formation.number 1) Formation.context (appf operator product) (prod product product).
Definition key := Formation.pair (Formation.number 6) (Formation.sequence [Formation.number 1;Formation.context;Formation.sort(Formation.number 1);
 Formation.constant(StructuralCodes.encode_term(@Second.family 1));operator;product]).
Definition shell {n} (D i op k:Term nat n) := Run.combine (Formation.build label D i op)
 (Run.combine (Formation.build key D i op) (Run.combine op (Run.combine k (lift_closed(Fields.encode(Atom GEmpty)))))).
Definition assemble {n} (D i op wf:Term nat n) := shell D i op (Formation.call D i wf).
Definition read {n} (p:path)(g:Term nat n) := observe p 0 g.
Definition build := lam Run.cell (lam (Shape.G V0)
 (assemble (read dpath V0)(read jpath V0)(read op_child V0)(read wpath V0))).
Lemma typed : Typed ε build Cursor.reader_type.
Proof. Retained.check_term. Qed.
Lemma form_cong D D' i i' op op' k k' :
 D=ᵝ D' -> i=ᵝ i' -> op=ᵝ op' -> k=ᵝ k' -> @shell 0 D i op k=ᵝ shell D' i' op' k'.
Proof.
 intros A B C K; assert (N:forall t,Formation.build t D i op=ᵝ Formation.build t D' i' op').
 { induction t; cbn [Formation.build];try assumption;[reflexivity|];unfold Run.combine;apply beta_app;[apply beta_app;[reflexivity|exact IHt1]|exact IHt2]. }
 unfold shell,Run.combine;repeat first [apply N|assumption|reflexivity|apply beta_app].
Qed.
Definition staged j := assemble (Fields.encode(Formation.ctx_code j))(Fields.encode(encode_nat j))
 (Fields.encode(Second.Ck.quote_typing(Second.op j)))(Fields.encode(Formation.wf_code j)).
Definition actual j := run Parse.parser (Dictionary.number(BC.encode(Second.source j))).
Theorem specializes j : app(app build (Run.quote(actual j)))(Shape.provide(actual j)) =ᵝ staged j.
Proof.
 unfold actual; rewrite Parse.parse_encoded. unfold build. do 2 (etransitivity;[first [apply beta_contract|eapply beta_app;[apply beta_contract|reflexivity]]|]).
 change (assemble (read dpath (Shape.provide(Cursor.raw(Second.source j))))
 (read jpath (Shape.provide(Cursor.raw(Second.source j))))(read op_child (Shape.provide(Cursor.raw(Second.source j))))
 (read wpath (Shape.provide(Cursor.raw(Second.source j)))) =ᵝ staged j).
 unfold staged,assemble,read; apply form_cong;
 try (apply Formation.read_physical;[vm_compute;reflexivity|discriminate|reflexivity]).
 unfold Formation.call; repeat first [reflexivity|apply Formation.read_physical;[vm_compute;reflexivity|discriminate|reflexivity]|apply beta_app].
Qed.
Theorem written j : staged j =ᵝ Fields.encode(Second.result j).
Proof.
 unfold staged,assemble. etransitivity;[apply form_cong;[reflexivity|reflexivity|reflexivity|apply Formation.call_beta]|].
 unfold shell; rewrite !Formation.quoted,Formation.expansion. reflexivity.
Qed.
Theorem same_source j : app(app build (Run.quote(actual j)))(Shape.provide(actual j)) =ᵝ Fields.encode(Second.result j).
Proof. etransitivity;[apply specializes|apply written]. Qed.
Print Assumptions typed.
Print Assumptions same_source.
