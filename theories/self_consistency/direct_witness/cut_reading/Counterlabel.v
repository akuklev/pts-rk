(** Control for proof-relative classifiers. The numeral in a wire is a row
    index. Retyping at the very same classifier cannot authenticate a name. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel.
From DirectWindow Require Import Window Ground Sequent Sheet Ports Replay
 Proposition Specialize Observer.
From DirectCutReading Require Reading.
Import Core ListNotations.

Definition title (p:E.formula) : list sequent := [([],S.relativize D.domain p)].
Definition wire0 : list wire := [([],0)].
Definition positive := E.All(E.Eq(E.Var 0)(E.Var 0)).
Definition negative := E.All(E.Not(E.Eq(E.Var 0)(E.Var 0))).

Lemma same_classifier : K(title positive)wire0=K(title negative)wire0.
Proof. reflexivity. Qed.

Definition raw_term (p:E.formula) : built ε (K(title p)wire0).
Proof.
 apply (observation 1 (arr(col 0)(col 0))).
 apply intro. exact(index [col 0] 0 ltac:(cbn;lia)).
Defined.

Lemma false_title : ~ E.holds zero_env (S.relativize D.domain negative).
Proof. rewrite ordinary. intro yes;exact(yes 0 eq_refl). Qed.

Theorem raw_counterexample (em:forall P:Prop,P \/ ~P):
 inhabited (built ε (K(title negative)wire0)) /\
 ~ inhabited(A.derives [] (S.relativize D.domain negative)).
Proof.
 split;[constructor;apply raw_term|]. intros [bad];apply false_title.
 apply (A.deduction_true em _ _ bad zero_env);intros p [].
Qed.
Print Assumptions raw_term.
Print Assumptions raw_counterexample.

Lemma rejected_ledger (em:forall P:Prop,P \/ ~P):~writable(title negative)wire0.
Proof.
 intro allowed;pose proof(proj1(lawful em _ _ allowed))as h.
 change(E.holds zero_env(sentence([],S.relativize D.domain negative)))in h.
 apply Sequent.closed in h;apply false_title;exact(h zero_env ltac:(intros a [])).
Qed.
Print Assumptions rejected_ledger.
