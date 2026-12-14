(** Return an operator result to the same enclosing application whose
    physical sweep supplied it. Keep the sibling pass and both offset
    paths for rigid applications and contractions above the operator. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassAgreementNodes
 ArithmeticDevelopedPrefixDemand ArithmeticDevelopedPrefixSweep ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedSpineSweepChildren
 ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedOffsetInduction ArithmeticUniformStampObservers.
Module ArithmeticDevelopedPhysicalSpineFold.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge. Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid.
Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result. Local Abbreviation demand:=ArithmeticDevelopedPrefixDemand.demand_at.
Local Abbreviation observer:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation route:=ArithmeticDevelopedPrefixDemand.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation kind:=ArithmeticLiftedPassAgreementNodes.app. Local Abbreviation fn:=ArithmeticLiftedPassProgram.function.
Local Abbreviation mark:=ArithmeticLiftedPassProgram.function_label. Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation observations:=ArithmeticLiftedPassCases.observations.
Lemma result_ren R e t T l u a y b f:rename_formula f(result R e t T l u a y b)=
 result R(rr f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a)(rn f y)(rn f b).
Proof. unfold result;rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.

Definition children G R e t T l uf ux bl br F L y b Z:=forall J z (s:nat->term),mv G J z->
 derives J(Eq(rn z F)(app(s 0)(s 1)))->derives J(Eq(rn z L)(tag(s 2)(s 3)(s 4)))->
 bounds J(observer(rr z e))((rr z e)31)(rn z uf)(rn z bl)->bounds J(observer(rr z e))((rr z e)30)(s 0)(s 3)->
 bounds J(observer(rr z e))((rr z e)31)(rn z ux)(rn z br)->bounds J(observer(rr z e))((rr z e)30)(s 1)(s 4)->
 derives J(route(rr z e)(rn z uf)(rn z bl)(s 0)(s 3))->derives J(route(rr z e)(rn z ux)(rn z br)(s 1)(s 4))->
 forall K h bit v,mv J K h->(forall i,i<ArithmeticLiftedPassProgram.arity(kind bit)->derives K(Le(v i)(rn h((rr z e)24))))->
 derives K(Eq(dest(kind bit)v)(rn h(rn z y)))->derives K(Eq(label(kind bit)v)(rn h(rn z b)))->
 derives K(observations(grid(rr h(rr z e)))(kind bit)v)->
 derives K(edge(rr h(rr z e))(rn h(s 0))(rn h(s 3))(fn(kind bit)v)(mark(kind bit)v))->
 derives K(edge(rr h(rr z e))(rn h(s 1))(rn h(s 4))(v 8)(v 10))->
 derives K(result R(rr h(rr z e))(rn h(rn z t))(rn h(rn z T))(rn h(rn z l))(rn h(s 0))(rn h(s 3))(fn(kind bit)v)(mark(kind bit)v))->
 derives K(rename_formula h(rename_formula z Z)).

Theorem at_parent G R e t T l uf ux bl br grade F L y b Z (bank:derives G(ArithmeticUniformStampObservers.models(observer e)))
 (tab:derives G(tables(grid e)))(src:bounds G(observer e)(e 31)(app uf ux)(tag grade bl br))(dst:bounds G(observer e)(e 30)F L)
 (path:derives G(route e(app uf ux)(tag grade bl br)F L))(pass:derives G(edge e F L y b))
 (child:derives G(demand R e t T l uf bl))(go:children G R e t T l uf ux bl br F L y b Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedPrefixSweep.located G(observer e)(grid e)(e 31)uf ux grade bl br(e 30)F L(e 30)y b Z bank src dst path pass).
 intros J z s more term0 mark0 fs ft xs xt left right step.
 pose proof(more _ child)as known;rewrite ArithmeticDevelopedPrefixDemand.demand_ren_at in known.
 pose(operator:=ArithmeticDevelopedPrefixDemand.use_at J R(rr z e)(rn z t)(rn z T)(rn z l)(rn z uf)(rn z bl)(s 0)(s 3)known fs ft left).
 pose proof(more _ tab)as ts;unfold tables in ts;rewrite ArithmeticLiftedPassProgram.model_ren in ts.
 eapply(ArithmeticDevelopedSpineSweepChildren.children J R(rr z e)(rn z t)(rn z T)(rn z l)(s 0)(s 1)(s 3)(s 4)(s 2)(rn z y)(rn z b)_ ts step operator).
 exact(go J z s more term0 mark0 fs ft xs xt left right).
Qed.
End ArithmeticDevelopedPhysicalSpineFold.
Print Assumptions ArithmeticDevelopedPhysicalSpineFold.at_parent.
