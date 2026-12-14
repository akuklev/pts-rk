(** A remaining arbitrary-operator hit identifies an actual application
    or conversion in the same six table as its generated body. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticFormulaScopes.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedDiagnostic Require Rows.
From ManuscriptPricedReturn Require AtApplication Judgment.
From ManuscriptPricedFire Require Frame Exposure.
From ManuscriptPricedFireClosed Require Registers Matrix.
From ManuscriptRetainedTerminal Require Endpoint.
From ManuscriptRetainedDispatch Require Site Dispatch Located.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma locate G U n D E F u marks j op (bad:derives G(Site.residual U n D E F u marks j op)):
 derives G(Located.result U n D E F u marks j op).
Proof.
 eapply(Site.read _ _ _ _ _ _ _ _ _ _ _ bad);intros J f m v site outside.
 rewrite Located.result_ren.
 pose(body:=ManuscriptPricedDiagnostic.Rows.body_pair _ _ _ site).
 pose(world:=ManuscriptPricedDiagnostic.Rows.worlds _ _ _ site).
 apply(Located.put _ _ _ _ _ _ _ _ _ _ v site outside).
 exact(ManuscriptRetainedTerminal.Endpoint.from_row _ _ _ _ _ _ _ _ _ _ _ _ (Models.six world)(and_left _ _ _ body)outside).
Qed.
Definition result(e a t:env):=Or(AtApplication.result e a(t 6)(t 7))
 (Located.result(Exposure.width e a)(a 0)(a 1)(a 2)(t 2)(t 4)(t 5)(a 12)(t 11)).
Lemma result_ren e a t f:rename_formula f(result e a t)=result(act f e)(act f a)(act f t).
Proof. unfold result;cbn [rename_formula];rewrite AtApplication.result_ren,Located.result_ren,Exposure.width_ren;reflexivity. Qed.
Theorem from_hit G e a t (s:ManuscriptPricedFire.Frame.input G e a t):derives G(result e a t).
Proof. eapply or_elim;[exact(Dispatch.from_hit _ _ _ _ s)|apply or_left,here|apply or_right,locate,here]. Qed.
Definition inference(z:env):=let e:=Registers.banks z in let a:=Registers.application z in let t:=Registers.wires z in
 Imp(Matrix.input e a t)(result e a t).
Definition sentence:=ArithmeticQuantifierBlocks.alls Registers.arity(inference Var).
Theorem matrix z:bounded(inference z).
Proof. apply bounded_imp;[apply Matrix.small|apply bounded_or;[apply Judgment.small|apply Located.small]]. Qed.
Theorem universal:derives [] sentence.
Proof. do 53 apply all_intro;apply imp_intro;apply from_hit,Matrix.unpack,here. Qed.
Theorem scoped:ArithmeticFormulaScopes.formula_scope 0 sentence.
Proof.
 apply(Registers.block_scope 53 0);apply(Registers.support _ 53(Registers.bump 53));[apply Registers.bump_fixed|].
 unfold inference;cbn [rename_formula];rewrite Matrix.input_ren,result_ren;reflexivity.
Qed.
Print Assumptions locate.
Print Assumptions from_hit.
Print Assumptions matrix.
Print Assumptions universal.
Print Assumptions scoped.
