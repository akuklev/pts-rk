(** The original predicate trace selects the checker, binary proof and digit
    length for the fixed-degree run. The result is a bounded matrix. *)
From ManuscriptArithmeticElaboration Require Import SourceFixedPass.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticTypedSourceTreeViews
 ArithmeticHornModelSubstitution ArithmeticCheckerArithmetization ArithmeticCutCheckerTrace
 ArithmeticDomainSyntax ArithmeticDoubleTowerDomain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticDomainSyntax.ArithmeticDomainSyntax.
Definition result W p:=BEx (capacity (Succ W))
 (And(model(shift_term W)(Var 0)(Succ(shift_term W)))(SourceFixedPass.query(shift_term W)(Var 0)(shift_term p))).
Lemma at_binary G W R p (raw:derives G(model W R(Succ W)))(input:derives G(ArithmeticTypedSourceTreeViews.root W R p)):
 derives G(SourceFixedPass.query W R p).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 3);[|exact input].
 match goal with |-derives (?F::?J) _=>pose(mv:=under_block 3 G W F);pose(point:=here J F) end.
 apply and_intro;[exact point|]. pose proof(mv _ raw)as checker;rewrite model_rename in checker.
 exact(SourceFixedPass.from_original _ _ _ _ _ _ _ _ checker (and_right _ _ _ point)).
Qed.
Theorem from_trace G (trace:derives G(embed ArithmeticCheckerArithmetization.A)):derives G(result(Var 0)(Var 1)).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ArithmeticTypedSourceTreeViews.binary_root G trace)].
 match goal with |-derives (?F::?J) _=>pose(point:=here J F) end.
 apply and_intro;[exact(and_left _ _ _ point)|].
 eapply at_binary;[exact(and_left _ _ _ point)|exact(and_right _ _ _ point)].
Qed.
Lemma query_bounded W R p:bounded(SourceFixedPass.query W R p).
Proof. pose proof(SourceFixedPass.matrix W R p)as B;inversion B;assumption. Qed.
Lemma result_bounded W p:bounded(result W p).
Proof. apply bounded_ex,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply query_bounded]. Qed.
Definition matrix:=Imp(embed ArithmeticCheckerArithmetization.A)(result(Var 0)(Var 1)).
Lemma bounded_matrix:bounded matrix.
Proof. apply bounded_imp;[apply ArithmeticCheckerArithmetization.A_bounded|apply result_bounded]. Qed.
Theorem closed:derives [](All(All matrix)).
Proof. do 2 apply all_intro;apply imp_intro,from_trace,here. Qed.
Local Abbreviation cut:=ArithmeticDoubleTowerDomain.domain.
Definition restricted_sentence:=All(Imp(domain_at cut 0)(All(Imp(domain_at cut 0)
 (Imp(relativize cut(embed ArithmeticCheckerArithmetization.A))(result(Var 0)(Var 1)))))).
Theorem restricted:derives [] restricted_sentence.
Proof. apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,from_trace.
 eapply backward;[eapply ArithmeticCutCheckerTrace.matrix_equivalence;[apply under,here|]|apply here].
 apply assumption;cbn [In map];right;right;left;unfold shift_formula;rewrite at_rename;reflexivity.
Qed.
Print Assumptions from_trace.
Print Assumptions bounded_matrix.
Print Assumptions closed.
Print Assumptions restricted.
