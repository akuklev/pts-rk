(** Write a binary cell directly in normal form. Both its annotation and
    its conversion to the original graph quotation are checked. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Retained.
Import Core CommonCodes Structural.
Definition v1 {n} : Term nat (S(S n)) := var(fsucc fzero).
Definition v2 {n} : Term nat (S(S(S n))) := var(fsucc(fsucc fzero)).
Definition op {n} : Term nat (S(S n)) := Arrow v1 (Arrow v1 v1).
Fixpoint body {n} t (z c:Term nat n) := match t with tip=>z
 | fork l r=>app(app c(body l z c))(body r z c) end.
Definition term {n} t : Term nat n := lam (𝓤 0) (lam V0 (lam op (body t v1 V0))).
Lemma naturality t {n m} (f:Fin n->Term nat m) z c :
 replace f(body t z c)=body t (replace f z)(replace f c).
Proof. induction t; cbn [body]; [reflexivity|now rewrite !replace_application,IHt1,IHt2]. Qed.
Lemma renamed t {n m} (f:Fin n->Fin m) z c :
 rename f(body t z c)=body t (rename f z)(rename f c).
Proof. induction t; cbn [body rename]; f_equal; auto. now rewrite IHt1. Qed.
Lemma lifted t n : @lift_closed n (@term 0 t)=term t.
Proof. unfold lift_closed,term; cbn [rename]; now rewrite renamed. Qed.
Lemma body_typed {n} (G:Ctx nat n) T z c (Z:Typed G z T)(C:Typed G c (Arrow T(Arrow T T))) t :
 Typed G(body t z c)T.
Proof. induction t; cbn [body]; [exact Z|eapply arrow_application;[eapply arrow_application;[exact C|exact IHt1]|exact IHt2]]. Qed.
Lemma ranked t : Typed ε (term t) cell.
Proof.
 change (Typed ε (lam (𝓤 0)(lam V0(lam op(body t v1 V0)))) (Π (𝓤 0)(Π V0(Π op v2)))).
 eapply tLam; [apply tU|]. eapply tLam; [exact (tV _ fzero)|].
 eapply tLam; [eapply tPi;[exact (tV _ (fsucc fzero))|eapply tPi;[exact (tV _ (fsucc(fsucc fzero)))|exact (tV _ (fsucc(fsucc(fsucc fzero))))]]|].
 apply body_typed; [exact (tV _ (fsucc fzero))|exact (tV _ fzero)].
Qed.
Definition act {n} (s a z c:Term nat n) := app(app(app s a)z)c.
Local Ltac head_contract := first [apply beta_contract|eapply beta_app;[head_contract|reflexivity]].
Lemma folded {n} t (a z c:Term nat n) : act (term t) a z c =ᵝ body t z c.
Proof.
 unfold act,term. do 3 (etransitivity;[head_contract|]).
 unfold subst; cbn [replace]; rewrite !naturality. unfold v1,V0; cbn [replace fin_match transpose].
 repeat first [rewrite replace_shift_substitution|rewrite replace_shift|progress cbn [replace transpose fin_match eq_rect weak rename replace]]. reflexivity.
Qed.
Definition raised {n} (x:Term nat n) := shift(shift(shift x)).
Lemma node_beta {n} (x y:Term nat n) : combine x y =ᵝ
 lam (𝓤 0)(lam V0(lam op(app(app V0(act(raised x)v2 v1 V0))(act(raised y)v2 v1 V0)))).
Proof.
 unfold combine. do 2 (etransitivity;[head_contract|]).
 unfold subst,raised,act; cbn [replace fin_match transpose].
 repeat first [rewrite replace_shift_substitution|rewrite replace_shift|rewrite replace_application|
   rewrite replace_variable|progress cbn [transpose fin_match eq_rect weak rename replace]]. reflexivity.
Qed.
Theorem agrees t : quote t =ᵝ @term 0 t.
Proof.
 induction t; [reflexivity|]. cbn [quote].
 transitivity (combine (@term 0 t1)(@term 0 t2)).
 - unfold combine;apply beta_app;[apply beta_app;[reflexivity|exact IHt1]|exact IHt2].
 - etransitivity;[apply node_beta|]. unfold term at 3; do 3 (apply beta_lam;[reflexivity|]).
   unfold raised,shift; unfold term at 1 2; cbn [rename]. rewrite !renamed.
   change (app(app V0(act(term t1)(@v2 0) v1 V0))(act(term t2)v2 v1 V0)=ᵝ
     app(app V0(body t1 v1 V0))(body t2 v1 V0)).
   apply beta_app;[apply beta_app;[reflexivity|apply folded]|apply folded].
Qed.
Print Assumptions ranked.
Print Assumptions agrees.
