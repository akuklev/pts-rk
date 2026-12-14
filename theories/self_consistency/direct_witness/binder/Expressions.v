(** Unbounded nesting of redexes in the replacement lambda. Each nested
    body can return its own argument or a universe different from the one
    chosen by the surrounding redex. The trees carry source syntax only. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker NativeProofCodes CertificateEqualityOperations.
From DirectWitness Require Import Observation.
From DirectBinder Require Import Changed.
Import NativeProofCodes.NativeProofCodes CertificateEqualityOperations.CertificateEqualityOperations.
Inductive expr := bound | universe (r:nat) | redex (body argument:expr).
Fixpoint term {n} (e:expr) : Term nat (S n) := match e with
 | bound=>var fzero | universe r=>𝓤 r | redex b a=>app (lam (𝓤 0) (term b)) (term a) end.
Fixpoint result e j := match e with
 | bound=>j | universe r=>r | redex b a=>result b (result a j) end.
Fixpoint source e {n} (G:Ctx nat n) (wf:Source.wf (G & 𝓤 0)) : Source.typ (G & 𝓤 0) (term e) (𝓤 0).
Proof.
 destruct e as [|r|b a].
 - exact (Source.typ_variable _ fzero wf).
 - exact (Source.typ_sort _ r wf).
 - pose (next:=Source.wf_extend _ (𝓤 0) 0 (Source.typ_sort _ 0 wf)).
   exact (Source.typ_application _ (𝓤 0) (𝓤 0) _ _ (Source.typ_lambda _ _ _ _ 0 0
    (Source.typ_sort _ 0 wf) (Source.typ_sort _ 0 next) (source b _ _ next)) (source a _ _ wf)).
Defined.
Definition argument e : Term nat 0 := lam (𝓤 0) (term e).
Definition typed_arg e := let wf:=Source.wf_extend ε (𝓤 0) 0 (Source.typ_sort ε 0 Source.wf_empty) in
 Source.typ_lambda ε (𝓤 0) (𝓤 0) _ 0 0 (Source.typ_sort ε 0 Source.wf_empty)
 (Source.typ_sort _ 0 wf) (source e ε wf).
Definition original j e := Source.typ_application ε dom (Changed.family j) _ _
 (Changed.operator_source j) (typed_arg e).
Definition tree j e := ExplicitProofChecker.quote_typing (original j e).
Lemma checked j e : ExplicitProofChecker.check (tree j e)=true.
Proof. apply ExplicitProofChecker.typing_quotation_checked. Qed.

(** Substitution for a name outside the single active variable is inert. *)
Lemma ren e n m (f:Fin (S n)->Fin (S m)) : f fzero=fzero -> rename f (term e)=term e.
Proof.
 revert n m f; induction e; intros; cbn [term rename]; [now rewrite H|reflexivity|].
 rewrite IHe2 by assumption. rewrite IHe1 by reflexivity. reflexivity.
Qed.
Lemma substitute e n m (f:Fin (S n)->Term nat (S m)) : f fzero=var fzero ->
 replace f (term e)=term e.
Proof.
 revert n m f; induction e; intros; cbn [term replace]; [assumption|reflexivity|].
 rewrite IHe2 by assumption. rewrite IHe1 by reflexivity. reflexivity.
Qed.
Fixpoint signed {n} e (j:nat) : EqualityCode n :=
 match e with bound=>Refl (𝓤 j) | universe r=>Refl (𝓤 r)
 | redex b a=>Transitivity (eq_application (Refl (lam (𝓤 0) (term b))) (signed a j))
   (Transitivity (Reduce (Contract (𝓤 0) (term b) (𝓤 (result a j)))) (signed b (result a j)))
 end.
Lemma signed_ok n e j : witnessed (@signed n e j) (subst (term e) (𝓤 j)) (𝓤 (result e j)).
Proof.
 revert n j; induction e as [|r|b B a A]; intros n j; cbn [signed result term].
 - repeat split; reflexivity.
 - repeat split; reflexivity.
 - match goal with |- witnessed ?proof _ ?target => change (witnessed proof (app (lam (𝓤 0) (replace (transpose (fin_match (𝓤 j) (@var nat n))) (term b)))
                          (subst (term a) (𝓤 j))) target) end.
   rewrite substitute by reflexivity. eapply trans_witnessed.
   + apply application_witnessed; [repeat split; reflexivity|apply A].
   + eapply trans_witnessed; [|apply B]. repeat split; reflexivity.
Qed.
Print Assumptions checked.
Print Assumptions signed_ok.
