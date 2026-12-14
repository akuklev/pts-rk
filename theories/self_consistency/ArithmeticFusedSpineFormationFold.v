(** Follow the copied operator through each original application. Every
    recursive step has its own original call, signed argument, and
    a formation comparison for the two sorts supplied by its parent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTotal ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticPrefixVariableSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticFusedMarkedCallerReturn ArithmeticFusedSpineProductFormation
 ArithmeticFusedSpineFormationCases ArithmeticFusedSpineMarkedFormation ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticParallelPassBounds.
Module ArithmeticFusedSpineFormationFold.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation service:=ArithmeticFusedSpineMarkedFormation.service.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation head:=ArithmeticFusedSelectedSpineSyntax.app_head.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation result:=ArithmeticFusedOccurrenceCopySpineFold.result.
Local Abbreviation endcase:=ArithmeticFusedOccurrenceCopySpineFold.endcase. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation goal:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.goal. Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.

Definition child G X M table n D t L H mark ca i cb j Z:=forall K g f x o,mv G K g->
 derives K(Eq(rn g t)(app f x))->derives K(Eq(rn g mark)(label o))->
 derives K(orig (ren g X)(rn g n)(rn g D)f x (pi(rn g L)(rn g H))o)->
 derives K(signed (ren g X)(rn g table)(rn g n)(rn g D)f (pi(o 0)(o 1))(o 10))->
 derives K(signed (ren g X)(rn g table)(rn g n)(rn g D)x (o 0)(o 12))->
 service K (ren g X)(rename_parameters g M)(rn g table)(rn g n)(rn g D)x o (rn g ca)(rn g i)(rn g cb)(rn g j)->
 derives K(rename_formula g Z).

Theorem open_child G X M table n D t L H mark ca i cb j Z
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))(ct:derives G(chart X table))
 (call:derives G(head t))(old:derives G(signed X table n D t (pi L H) mark))
 (after:derives G(grades (obs X)n D L H ca i cb j))(use:child G X M table n D t L H mark ca i cb j Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSelectedSpineTotal.open_app G t Z call);intros J g f x m lit.
 pose (X1:=ren g X).
 pose proof(m _ old) as old1;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in old1.
 assert (row1:derives J(signed X1(rn g table)(rn g n)(rn g D)(app f x)(pi(rn g L)(rn g H))(rn g mark))).
 { eapply ArithmeticFactTransport.transport;[|exact old1];repeat first[split|apply eq_reflexivity|exact lit|exact tt]. }
 eapply (ArithmeticFusedSelectedTypedMarkView.application J X1 (rn g table)(rn g n)(rn g D) f x (pi(rn g L)(rn g H))(rn g mark)
   (rename_formula g Z) ltac:(lift m ct ArithmeticFusedSelectedTypedMarkTable.model_ren) row1).
 intros K h o more tag source fn arg. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gh:=fun k=>h(g k)). pose (both:=join _ _ _ _ _ m more).
 unfold X1 in source,fn,arg.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in source.
 rewrite ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in fn,arg.
 rewrite rename_term_comp in tag.
 pose proof(more _ lit)as literal;cbn [rename_formula] in literal;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in literal.
 eapply (use K gh (rn h f)(rn h x)o both literal tag source fn arg).
 exact (ArithmeticFusedSpineMarkedFormation.supply K (ren gh X)(rename_parameters gh M)(rn gh table)(rn gh n)(rn gh D)
   (rn h f)(rn h x)(rn gh L)(rn gh H)o (rn gh ca)(rn gh i)(rn gh cb)(rn gh j)
   ltac:(lift both mx ArithmeticSelectedStampLeaves.ready_ren) ltac:(lift both mm conditions_rename)
   ltac:(lift both space ArithmeticFusedSpineProductFormation.covers_ren) ltac:(lift both ct ArithmeticFusedSelectedTypedMarkTable.model_ren)
   arg source ltac:(lift both after ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.

Definition lookup X n D t T name idx:=ArithmeticPrefixVariableSyntax.point (syntax_bound(obs X))(syntax_table(obs X))n D t T name idx.
Definition leaf G X n D t T Z:=forall K h name idx,mv G K h->derives K(lookup (ren h X)(rn h n)(rn h D)(rn h t)(rn h T) name idx)->
 derives K(rename_formula h Z).
Lemma open_leaf G X n D t T Z (d:derives G(decl X n D t T))(use:leaf G X n D t T Z):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact d];unfold ArithmeticQuantifierBlocks.raise.
 eapply (use _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.

Definition base G A X (e:nat->term):=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=ren g X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->derives J(endcase Y z f o uf bl)->
 leaf J Y (z 1)(z 2) f (pi(o 0)(o 1))(result A z f x T o uf ux bl br).
Definition step G A X M (e:nat->term):=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=ren g X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->derives J(goal A z f (pi(o 0)(o 1))(o 10)uf bl)->
 child J Y (rename_parameters g M)(z 0)(z 1)(z 2) f (o 0)(o 1)(o 10)(o 2)(o 3)(o 4)(o 5)
   (result A z f x T o uf ux bl br).

Theorem through G A X M e t T l u a (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (ct:derives G(chart X(e 0)))(cc:derives G(cm(box e)))(at_leaf:base G A X e)(next:step G A X M e)
 (call:derives G(head t))(hdr:derives G(signed X(e 0)(e 1)(e 2)t T l))(copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a)):
 derives G(goal A e t T l u a).
Proof.
 eapply (ArithmeticFusedOccurrenceCopySpineFold.through G A X e t T l u a mx ct cc _ call hdr copy).
 Unshelve. constructor.
 - intros J g z Y m ez ey f x T0 o uf ux bl br frame d at0.
   eapply (open_leaf J Y (z 1)(z 2)f(pi(o 0)(o 1))_ d (at_leaf J g z Y m ez ey f x T0 o uf ux bl br frame at0)).
 - intros J g z Y m ez ey f x T0 o uf ux bl br frame app0 prior.
   pose (use:=next J g z Y m ez ey f x T0 o uf ux bl br frame prior).
   destruct frame as [source old arg fl fr top out].
   assert (after:derives J(grades (obs Y)(z 1)(z 2)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by field (and_left _ _ _ source).
   subst Y;pose proof (m _ ct)as ct1;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren,<-(ez 0) in ct1.
   exact (open_child J (ren g X)(rename_parameters g M)(z 0)(z 1)(z 2)f (o 0)(o 1)(o 10)(o 2)(o 3)(o 4)(o 5)_
     ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) ltac:(lift m mm conditions_rename)
     ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren) ct1 app0 old after use).
Qed.
Definition residual_child G X M table n D t L H mark ca i cb j Z:=forall K g f x o,mv G K g->
 derives K(Eq(rn g t)(app f x))->derives K(Eq(rn g mark)(label o))->
 derives K(orig (ren g X)(rn g n)(rn g D)f x (pi(rn g L)(rn g H))o)->
 derives K(signed (ren g X)(rn g table)(rn g n)(rn g D)f (pi(o 0)(o 1))(o 10))->
 derives K(signed (ren g X)(rn g table)(rn g n)(rn g D)x (o 0)(o 12))->
 ArithmeticFusedSpineFormationCases.service K (ren g X)(rename_parameters g M)(rn g table)(rn g n)(rn g D)x o (rn g ca)(rn g i)(rn g cb)(rn g j)->
 derives K(rename_formula g Z).

Definition residual_step G A X M (e:nat->term):=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=ren g X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->derives J(goal A z f (pi(o 0)(o 1))(o 10)uf bl)->
 residual_child J Y (rename_parameters g M)(z 0)(z 1)(z 2) f (o 0)(o 1)(o 10)(o 2)(o 3)(o 4)(o 5)
   (result A z f x T o uf ux bl br).

Theorem through_residual G A X M e t T l u a (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (ct:derives G(chart X(e 0)))(cc:derives G(cm(box e)))(at_leaf:base G A X e)(next:residual_step G A X M e)
 (call:derives G(head t))(hdr:derives G(signed X(e 0)(e 1)(e 2)t T l))(copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a)):
 derives G(goal A e t T l u a).
Proof.
 eapply (through G A X M e t T l u a mx mm space ct cc at_leaf _ call hdr copy).
 Unshelve.
 intros J g z Y m ez ey f x T0 o uf ux bl br fr prior K h fn arg s more eqf eqtag original marked argument service0.
 eapply(next J g z Y m ez ey f x T0 o uf ux bl br fr prior K h fn arg s more eqf eqtag original marked argument).
 destruct fr as [parent _ _ _ _ _ _].
 assert(after:derives J(grades(obs Y)(z 1)(z 2)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field(and_left _ _ _ parent).
 subst Y. pose(both:=join _ _ _ _ _ m more).
 eapply(ArithmeticFusedSpineFormationCases.supply K (ren h(ren g X))(rename_parameters h(rename_parameters g M))
   (rn h(z 0))(rn h(z 1))(rn h(z 2))fn arg (rn h(o 0))(rn h(o 1))s
   (rn h(o 2))(rn h(o 3))(rn h(o 4))(rn h(o 5))).
 - rewrite ArithmeticSelectedStampWitness.ren_comp;lift both mx ArithmeticSelectedStampLeaves.ready_ren.
 - pose proof(m _ mm)as mm1;rewrite conditions_rename in mm1;lift more mm1 conditions_rename.
 - pose proof(m _ space)as paid;rewrite ArithmeticFusedSpineProductFormation.covers_ren in paid;lift more paid ArithmeticFusedSpineProductFormation.covers_ren.
 - exact original.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
 - exact service0.
Qed.
End ArithmeticFusedSpineFormationFold.
Print Assumptions ArithmeticFusedSpineFormationFold.open_child.
Print Assumptions ArithmeticFusedSpineFormationFold.through.
Print Assumptions ArithmeticFusedSpineFormationFold.through_residual.
