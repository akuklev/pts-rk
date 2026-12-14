(** The result grade at a selected application is the first coordinate
    of its original application stamp. A retained variable keeps a
    neutral head along the whole copied spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticPrefixRules
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticFusedSelectedApplication
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFold ArithmeticOccurrenceCopyDescent
 ArithmeticFusedSelectedSpineSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticAdditionCancellation.
Module ArithmeticFusedCopiedSpineGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.

Definition witness l rank a b:=And(Eq l(pair a b))(Le a rank).
Definition price l rank:=ArithmeticBoundedQuantifierBlocks.exists_block 2 l(witness(up 2 l)(up 2 rank)(Var 1)(Var 0)).
Lemma wit_ren l r a b f:rename_formula f(witness l r a b)=witness(rn f l)(rn f r)(rn f a)(rn f b).
Proof. unfold witness;cbn[rename_formula];rewrite ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma wit_sub l r a b f:subst_formula f(witness l r a b)=witness(st f l)(st f r)(st f a)(st f b).
Proof. unfold witness;cbn[subst_formula];rewrite ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma price_ren l r f:rename_formula f(price l r)=price(rn f l)(rn f r).
Proof. unfold price;rewrite ArithmeticBoundedClauseSyntax.block_rename,wit_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma price_sub l r f:subst_formula f(price l r)=price(st f l)(st f r).
Proof. unfold price;rewrite ArithmeticGroundHornSyntax.block_subst,wit_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma pack G o rank (cost:derives G(Le(o 5)rank)):derives G(price(label o)rank).
Proof.
 pose(t:=pair(o 10)(o 12)).
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>t|_=>o 5 end)).
 - intros [|[|i]] idx;try lia;apply ArithmeticCallBounds.forget_successor;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticPairDeductions.left_bound].
 - rewrite wit_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;[apply eq_reflexivity|exact cost].
Qed.
Lemma read G l (o:nat->term) rank (shape:derives G(Eq l(label o)))(p:derives G(price l rank)):derives G(Le(o 5)rank).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact p];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?U::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G l U);pose(witness0:=here K U)end.
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.label_ren in sh.
 pose(eq0:=transitivity _ _ _ _ (symmetry _ _ _ sh)(and_left _ _ _ witness0)).
 eapply left_equality;[|exact(and_right _ _ _ witness0)];apply symmetry;eapply ArithmeticPairDeductions.first;exact eq0.
Qed.

Definition carrier (e:nat->term):=Add(e 6)(e 21).
Definition result (e:nat->term) l u:=Or(inert(carrier e)u)(price l(e 20)).
Lemma result_bounded e l u:bounded(result e l u).
Proof. apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply ArithmeticBoundedQuantifierBlocks.exists_bounded].
 apply bounded_and;[apply bounded_eq|apply bounded_le]. Qed.
Lemma result_ren e l u f:rename_formula f(result e l u)=result(rr f e)(rn f l)(rn f u).
Proof. unfold result;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,price_ren;reflexivity. Qed.
Lemma result_sub e l u f:subst_formula f(result e l u)=result(ArithmeticSuperdevelopmentSubstitutionInduction.sub f e)(st f l)(st f u).
Proof. unfold result;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,price_sub;reflexivity. Qed.
Lemma ext e z l u (same:forall i,e i=z i):result e l u=result z l u.
Proof. unfold result,carrier;rewrite !same;reflexivity. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ l u _=>result e l u)
 (fun e _ _ _ l u _=>result_bounded e l u)(fun e z _ _ _ l u _=>ext e z l u)
 (fun e _ _ _ l u _=>result_ren e l u)(fun e _ _ _ l u _=>result_sub e l u).
Lemma copy_bound G e t l u a (m:derives G(move(box e)(e 3)(e 4)(e 5)t l u a)):derives G(Le u(e 6)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Substitute[e 3;e 4;t;u]3(and_left _ _ _ m)). Qed.
Lemma covered G e t l u a (m:derives G(move(box e)(e 3)(e 4)(e 5)t l u a)):derives G(Le u(carrier e)).
Proof. eapply transitive;[exact(copy_bound _ _ _ _ _ _ m)|apply ArithmeticAdditionCancellation.extend_right]. Qed.
End ArithmeticFusedCopiedSpineGrade.
Print Assumptions ArithmeticFusedCopiedSpineGrade.read.
