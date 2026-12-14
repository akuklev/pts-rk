(** At the physical beta a normal copied argument remains fixed through
    its sweep. Both substitutions into the transported dependent codomain
    therefore have the same value in the original syntax. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticProjectedRawInput ArithmeticFactTransport ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourceParallelContractum
 ArithmeticLiftedPassConstructors ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticFusedSymbolicScopedPass ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierTravel ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedComponentNormal ArithmeticDevelopedInsertionModels
 ArithmeticSubstitutionCrossModel ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedNormalArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation actual:=ArithmeticParallelPassObservation.actual. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex. Local Abbreviation cert:=ArithmeticDevelopedClassifierTravel.certificate.
Local Abbreviation packet:=ArithmeticDevelopedInsertionModels.packet. Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation arg:=ArithmeticDevelopedClassifierNormalPath.Argument.
Definition coords n x B y L H (i:nat):=nth i[n;x;B;y;L;H]Zero.
Lemma fixed G M q n t v (m:derives G(conditions M))(obs:derives G(frame q))(norm:derives G(nf M n t))(pass:derives G(actual q n t v)):derives G(Eq t v).
Proof.
 pose proof(renaming _ _ S m)as mm;rewrite conditions_rename in mm.
 pose proof(renaming _ _ S obs)as mq;rewrite ArithmeticParallelPassObservation.frame_rename in mq.
 pose proof(renaming _ _ S norm)as n0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in n0.
 pose proof(renaming _ _ S pass)as p0;rewrite ArithmeticParallelPassObservation.actual_rename in p0.
 eapply ex_elim;[exact(ArithmeticWorkerBodyParallelProgram.exists_model G Zero(syntax_table M)(Succ(syntax_bound M))(normal_table M)(Succ(normal_bound M)))|].
 unfold shift_formula;cbn[rename_formula];pose(P:=rename_parameters S M).
 eapply(ArithmeticParallelPassFunctionality.normal_fixed _ (ArithmeticTypedSourceParallelContractum.source P(Var 0))(rr S q)(rn S n)(rn S t)(rn S v));
 [unfold frame;apply and_intro;[apply original_model;apply under;exact mm|apply and_intro;[apply normal_model;apply under;exact mm|eapply and_right;apply here]]|
 apply under;exact mq|apply or_left,under;exact n0|apply under;exact p0].
Qed.
Lemma swept G M p n t a v b(m:derives G(conditions M))(tab:derives G(tables p))(raw:derives G(model(p 3)(p 2)(Succ(p 3))))
 (check:derives G(seen p n t a v b))(scope:ArithmeticProjectedRawInput.scoped G n t)(norm:derives G(nf M n t)):derives G(Eq t v).
Proof.
 eapply(ArithmeticFusedSymbolicScopedPass.realize G p n t a v b _ tab raw check scope).
 intros J f q move obs step _;eapply(fixed J(rename_parameters f M)q(rn f n)(rn f t)(rn f v));
 [pose proof(move _ m)as m0;rewrite conditions_rename in m0;exact m0|exact obs|
 pose proof(move _ norm)as n0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in n0;exact n0|exact step].
Qed.
Theorem at_beta G P M n x c t l b m v cod total L H j q tag y lab fresh
 (mp:derives G(conditions P))(mm:derives G(conditions M))(route:cert G(vertex n x c t l b)(vertex m v cod total L H))
 (initial:derives G(nf P n x))(room:derives G(ArithmeticDevelopedComponentNormal.price arg M(coords m v cod total L H)))
 (old:packet G m v cod total L H j)(tab:derives G(tables q))(raw:derives G(model(q 3)(q 2)(Succ(q 3))))
 (sweep:derives G(seen q m v tag y lab))(classifier:advanced G m cod y total fresh):
 derives G(And(Eq v y)(And(nf M m y)(Eq total fresh))).
Proof.
 pose(normal:=ArithmeticDevelopedComponentNormal.in_checker G arg P M(coords n x c t l b)(coords m v cod total L H)mp mm route initial room).
 pose(same:=swept G M q m v tag y lab mm tab raw sweep(ArithmeticDevelopedInsertionModels.arg_scope _ _ _ _ _ _ _ _ old)normal).
 destruct(ArithmeticDevelopedInsertionModels.substitution _ _ _ _ _ _ _ _ old)as[W[R[mr sub]]].
 destruct classifier as [F T mt act _ _ _ _ _ _ _ _].
 apply and_intro;[exact same|apply and_intro].
 - unfold nf;eapply ArithmeticFactTransport.transport;[|exact normal];repeat first[split|apply eq_reflexivity|exact same|exact tt].
 - eapply(ArithmeticSubstitutionCrossModel.unique G W R F T Zero y cod total fresh mr mt);[|exact act].
   eapply ArithmeticFactTransport.transport;[|exact sub];repeat first[split|apply eq_reflexivity|exact same|exact tt].
Qed.
End ArithmeticDevelopedNormalArgument.
Print Assumptions ArithmeticDevelopedNormalArgument.at_beta.
