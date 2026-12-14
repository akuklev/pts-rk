From Stdlib Require Import Lists.List.
(** Compare both observer ranks at the published proof and Bottom queries.
    Specialization keeps the current classifier. For a true input, the
    new positive proof is compiled independently from the actual execution. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic.
From DirectWitness Require Import Run Machine Graph Observation.
From DirectBinary Require Import Language Formula Evaluate Standard Control Second.
From DirectPremise Require Import Hybrid.
From DirectAlgebra Require Import Algebra Comparison Nil Midpoint.
Import Core CommonCodes Structural ListNotations.

Definition argument q p w := claim(Evaluate.compiler(query q))(Machine.input p w)(num 1).
Definition observation k q p w := Algebra.at_row k(Algebra.quote(argument q p w)).
Local Opaque Evaluate.compiler Formula.query.
Definition positive k q p w
 (ok:accepts(P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program(Op.invoke q [E.Var 0])) p w=true) :
 {h:closed_term|Typed ε h(observation k q p w)}.
Proof.
 pose proof(Algebra.evaluation k (Evaluate.compiler(query q))(Machine.input p w)) as H.
 rewrite Evaluate.published,ok in H;exact H.
Defined.
Definition compose {n}(A f g:Term nat n) := lam A (app(shift g)(app(shift f)V0)).
Lemma chain {n} (G:Ctx nat n) A B C f g u : Typed G A (𝓤 u) ->
 Typed G f (Arrow A B) -> Typed G g(Arrow B C) -> Typed G(compose A f g)(Arrow A C).
Proof.
 intros S F H;apply(tLam S).
 pose proof(weakening RankSorts _ _ A F) as f';pose proof(weakening RankSorts _ _ A H) as g'.
 rewrite NegativeLogic.shift_arrow in f',g';eapply arrow_application;[exact g'|].
 eapply arrow_application;[exact f'|exact(tV _ fzero)].
Qed.
Definition specialize k q p w : {f:closed_term|Typed ε f
 (Arrow(observation k q p w)(Arrow(Hybrid.classifier q)Bottom))}.
Proof.
 destruct(Comparison.from_row k (argument q p w)) as [f F].
 destruct(Hybrid.instance q p w) as [g G]. exists(compose(observation k q p w) f g).
 eapply chain;[unfold observation,Algebra.at_row;rewrite lift_closed_zero;eapply arrow_application;
 [apply Algebra.ranked|apply Algebra.quote_typed]|exact F|exact G].
Defined.
Definition attack k q p w ok :=
 let '(exist _ f F):=specialize k q p w in let '(exist _ h H):=positive k q p w ok in
 exist (fun t=>Typed ε t(Arrow(Hybrid.classifier q)Bottom))(app f h)(arrow_application _ _ _ _ _ F H).
Theorem use_bottom k p w (ok:accepts Published.A p w=true) t (T:Typed ε t(Hybrid.classifier Op.BottomQuery)) :
 Typed ε (app(proj1_sig(attack k Op.BottomQuery p w ok))t)Bottom.
Proof. exact(arrow_application _ _ _ _ _ (proj2_sig(attack k Op.BottomQuery p w ok)) T). Qed.
Definition genuine k j := positive k Op.ProofQuery (Check.quote(Second.before j))
 (proj1_sig(Control.witness j))(proj2_sig(Control.witness j)).

(** A reverse adapter even at this one closed index entails the original
    outstanding refuter. The two graph readings have a verified forward map. *)
Definition old_bad := Run.proof_at(Run.quote(claim Machine.Nil tip (num 1))).
Definition needed f (F:Typed ε f(Arrow old_bad Nil.wrong)) :
 {t:closed_term|Typed ε t(Arrow old_bad Bottom)}.
Proof.
 exists(compose old_bad f Nil.at_empty). eapply chain;[unfold old_bad,Run.proof_at;rewrite lift_closed_zero;
 eapply arrow_application;[apply Run.family_typed|apply Run.quote_typed]|exact F|apply Nil.rejects_empty_to_one].
Defined.
Print Assumptions positive.
Print Assumptions specialize.
Print Assumptions use_bottom.
Print Assumptions genuine.
Print Assumptions needed.
