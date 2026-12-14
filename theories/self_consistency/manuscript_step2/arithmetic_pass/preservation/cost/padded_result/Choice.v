(** On the same typed application, the ordinary residual and its padded
    conversion can occupy the same result and trace tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticNumeralDeductions ArithmeticTermTowerBounds.
From ManuscriptWeakHead Require ScopedEvaluation.
From ManuscriptArithmeticTyping Require GradeInduction SixCode.
From ManuscriptPassLabels Require Quotation.
From ManuscriptHigherApplication Require ExampleTerms HigherApplication BudgetShift.
From ManuscriptPassCertificateCost Require Rewrite Composition.
From ManuscriptRoundPropagation Require Room.
From ManuscriptHitPrice Require TraceAllowance.
From ManuscriptPaddedHit Require Padding Site Board.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Opaque Padding.depth Site.old_depth ArithmeticTermTowerBounds.iterate.
Lemma ordinary_ticket G B (base:Padding.val Site.clean<=B):
 derives G(Composition.ticket(numeral B)Site.old Site.clean).
Proof.
 pose proof(Padding.quote G Site.clean)as q.
 assert(cl:subst_term(fun _=>Zero) Site.clean=Site.clean)by(apply Site.ground,BudgetShift.certificate).
 rewrite cl in q.
 unfold Composition.ticket. eapply transitive with(t:=numeral B);[eapply left_equality;[apply symmetry;exact q|apply ArithmeticNumeralDeductions.order,base]|].
 exact(Composition.raw G(numeral B)Site.old).
Qed.
Definition ordinary B m H K M:=
 And(HigherApplication.paired(Room.six m)H(Room.six m)K(ExampleTerms.residual_proof ScopedEvaluation.empty))
 (And(Rewrite.row(Room.six m)M(TraceAllowance.payload m)Site.op Site.body Site.clean)
 (Composition.ticket(numeral B)Site.old Site.clean)).
Theorem both G B m F H K M (base:Padding.val Site.clean<=B)
 (space:derives G(Le(Site.middle B)m))(table:derives G(Rewrite.table(Room.six m)M))
 (example:derives G(Board.result B m F H K M)):
 derives G(And(ordinary B m H K M)(Board.result B m F H K M)).
Proof.
 apply and_intro;[|exact example].
 pose(run:=and_left _ _ _ example).
 pose(pair:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ run))))).
 apply and_intro;[exact pair|]. apply and_intro;[|apply ordinary_ticket,base].
 pose(fit:=fun i=>transitive _ _ _ _ (Quotation.inside G(Site.bills B)i)
  (transitive _ _ _ _ space(ArithmeticTermTowerBounds.increasing 1088 G m))).
 apply(TraceAllowance.leaf G m M Site.op Site.body Site.clean table(fit 6)(fit 7)).
 eapply transitive;[|exact(fit 8)].
 apply ArithmeticCallBounds.forget_successor.
 exact(GradeInduction.child_code G CConversion[Site.T;Site.T;Site.clean;Padding.proof(Site.old_depth B)Site.t]2 ltac:(cbn;lia)).
Qed.
Print Assumptions ordinary_ticket.
Print Assumptions both.
