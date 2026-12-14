(** Only a returned lambda requires a fresh clock. A neutral endpoint gives
    the dependent classifier read from the original substitution row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticScopedRenaming ArithmeticClauseRenaming ArithmeticFusedZeroHead
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedRetainedCalleeFormation ArithmeticFusedSelectedOperandLookup
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticTermTowerBounds ArithmeticDevelopedQueryInclusion ArithmeticDevelopedDomainGradeClock
 ArithmeticDevelopedNeutralClassifierRead ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticDevelopedCompactPackage
 ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds.
Module ArithmeticDevelopedDomainGradeCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation lam:=(binary TLam).
Local Abbreviation shape:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation form:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation seen:=ArithmeticDevelopedPhysicalOperandPredecessor.observed. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.

Definition when_lambda G R v pass n z raw i:=forall J f L body,mv G J f->derives J(Eq(rn f z)(lam L body))->
 ArithmeticDevelopedDomainGradeClock.clocks J R(rn f v)(act f pass)(rn f n)(rn f raw)(rn f i).

Lemma split_result G z goal
 (branches:forall J f,mv G J f->
   ((forall L body,derives J(Eq(rn f z)(lam L body))->derives J(rename_formula f goal))*
    (derives J(Not(shape(rn f z)))->derives J(rename_formula f goal)))%type):derives G goal.
Proof.
 eapply or_elim;[exact(classical G(shape z))| |].
 - eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 z);[|exact(here G(shape z))].
   unfold ArithmeticQuantifierBlocks.raise.
   match goal with |-derives (?H::?C) _=>
     pose(m:=ArithmeticSourceModelWitnesses.under_block 2 (shape z::G) z H);
     exact(fst(branches (H::C)(fun i=>2+i)(fun A h=>m A(under G(shape z)A h)))(Var 1)(Var 0)(here C H)) end.
 - rewrite <-(ArithmeticScopedRenaming.identity goal).
   pose(move:=ltac:(intros A h;rewrite ArithmeticScopedRenaming.identity;apply under;exact h):mv G(Not(shape z)::G)(fun i=>i)).
   apply(snd(branches _ _ move));rewrite ArithmeticClauseRenaming.term_identity;apply here.
Qed.

Theorem classifier R (inside:ArithmeticDevelopedQueryInclusion.included seed R) G K P e mid len v pass n D A t C z ca i cb j raw
 (modelP:derives G(conditions P))(formation:derives G(form P n D A t C ca i cb j))(endpoint:derives G(typed P n D z A))
 (deadline:derives G(Le i len))(scope:ArithmeticProjectedRawInput.scoped G n z)(value:ArithmeticProjectedRawInput.value G(src mid)n Zero z C raw)
 (window:win G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))(depth:derives G(Le n(src mid)))
 (lower:when_lambda G R v pass n z raw i)(mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K)):
 derives G(seen K n z C raw).
Proof.
 eapply(split_result G z);intros J f more;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose(P1:=rm f P);pose(K1:=rm f K).
 assert(mp1:derives J(conditions P1))by(lift more modelP conditions_rename).
 assert(mk1:derives J(conditions K1))by(lift more mk conditions_rename).
 assert(fund1:derives J(ArithmeticDevelopedCompactPackage.funded(rn f v)K1))by(lift more fund ArithmeticDevelopedCompactPackage.funded_ren).
 pose(w:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 pose(val:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more value);rewrite ArithmeticProjectedNormalSweeps.source_ren in val.
 pose proof(more _ depth)as dep;cbn[rename_formula]in dep;rewrite ArithmeticProjectedNormalSweeps.source_ren in dep.
 pose proof(more _ endpoint)as ep;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in ep.
 pose proof(more _ formation)as cf;unfold ArithmeticFusedRetainedCalleeFormation.certified in cf;cbn[rename_formula]in cf.
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren in cf.
 split.
 - intros L body lit;pose proof(more _ tables)as tbl;rewrite ArithmeticParallelPassBounds.ready_rename in tbl;unfold dst in tbl;rewrite ArithmeticTermTowerBounds.iterate_rename in tbl.
   exact(ArithmeticDevelopedDomainGradeClock.classifier R inside J K1 P1 _ (moved f mid)(rn f len)(rn f v)(act f pass)
    (rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f z)(rn f ca)(rn f i)(rn f cb)(rn f j)L body(rn f raw)
    mp1 cf ep lit(more _ deadline)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope)val w tbl dep(lower J f L body more lit)mk1 fund1).
 - intro no;exact(ArithmeticDevelopedNeutralClassifierRead.observed J K1 P1 _ (moved f mid)(rn f len)(rn f v)(rn f n)(rn f z)(rn f C)(rn f raw)
    mp1(and_right _ _ _ ep)(ArithmeticFusedZeroHead.second J P1 ArithmeticBinaryConstructors.PiNode (rn f n)(rn f A)(rn f C)mp1(and_left _ _ _ cf))
    no val dep w mk1 fund1).
Qed.
End ArithmeticDevelopedDomainGradeCases.
Print Assumptions ArithmeticDevelopedDomainGradeCases.classifier.
