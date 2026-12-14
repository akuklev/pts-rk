(** Simultaneous descent on the two original children of a registered
    application. The two recursive results are read on their actual
    offset paths and their actual marked sweeps under the same parent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineDeclaration
 ArithmeticDevelopedPrefixDemand ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedPhysicalSpineFold ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticUniformStampObservers ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedPhysicalSpineReturn ArithmeticLiftedPassCases ArithmeticLiftedPassAgreementNodes.
Module ArithmeticDevelopedOperandInduction.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation demand:=ArithmeticDevelopedPrefixDemand.demand_at. Local Abbreviation motive:=ArithmeticDevelopedPrefixDemand.motive_at.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation observer:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid.
Local Abbreviation route:=ArithmeticDevelopedPrefixDemand.path. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge. Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result.
Local Abbreviation children:=ArithmeticDevelopedPhysicalSpineFold.children. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation copy:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation app_head:=ArithmeticFusedSelectedSpineSyntax.app_head. Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl.
Local Abbreviation endcase:=ArithmeticFusedOccurrenceCopySpineFold.endcase. Local Abbreviation line:=ArithmeticDevelopedSpineSweepDemand.line.


Local Abbreviation kind:=ArithmeticLiftedPassAgreementNodes.app. Local Abbreviation fn:=ArithmeticLiftedPassProgram.function.
Local Abbreviation mark:=ArithmeticLiftedPassProgram.function_label. Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest.
Local Abbreviation stamp:=ArithmeticLiftedPassProgram.label. Local Abbreviation observations:=ArithmeticLiftedPassCases.observations.
Definition both_children G R e t T l x U a uf ux bl br F L y b Z:=forall J z (s:nat->term),mv G J z->
 derives J(Eq(rn z F)(app(s 0)(s 1)))->derives J(Eq(rn z L)(tag(s 2)(s 3)(s 4)))->
 bounds J(observer(rr z e))((rr z e)31)(rn z uf)(rn z bl)->bounds J(observer(rr z e))((rr z e)30)(s 0)(s 3)->
 bounds J(observer(rr z e))((rr z e)31)(rn z ux)(rn z br)->bounds J(observer(rr z e))((rr z e)30)(s 1)(s 4)->
 derives J(route(rr z e)(rn z uf)(rn z bl)(s 0)(s 3))->derives J(route(rr z e)(rn z ux)(rn z br)(s 1)(s 4))->
 forall K h bit v,mv J K h->(forall i,i<ArithmeticLiftedPassProgram.arity(kind bit)->derives K(Le(v i)(rn h((rr z e)24))))->
 derives K(Eq(dest(kind bit)v)(rn h(rn z y)))->derives K(Eq(stamp(kind bit)v)(rn h(rn z b)))->
 derives K(observations(grid(rr h(rr z e)))(kind bit)v)->
 derives K(edge(rr h(rr z e))(rn h(s 0))(rn h(s 3))(fn(kind bit)v)(mark(kind bit)v))->
 derives K(edge(rr h(rr z e))(rn h(s 1))(rn h(s 4))(v 8)(v 10))->
 derives K(result R(rr h(rr z e))(rn h(rn z t))(rn h(rn z T))(rn h(rn z l))(rn h(s 0))(rn h(s 3))(fn(kind bit)v)(mark(kind bit)v))->
 derives K(result R(rr h(rr z e))(rn h(rn z x))(rn h(rn z U))(rn h(rn z a))(rn h(s 1))(rn h(s 4))(v 8)(v 10))->
 derives K(rename_formula h(rename_formula z Z)).

Lemma collect G R e t T l x U a uf ux bl br F L y b Z
 (arg:derives G(demand R e x U a ux br))(go:both_children G R e t T l x U a uf ux bl br F L y b Z):
 children G R e t T l uf ux bl br F L y b Z.
Proof.
 intros J z s more et el fs ft xs xt left0 right0.
 pose proof(more _ arg)as rec;rewrite ArithmeticDevelopedPrefixDemand.demand_ren_at in rec.
 pose(child:=ArithmeticDevelopedPrefixDemand.use_at J R(rr z e)(rn z x)(rn z U)(rn z a)(rn z ux)(rn z br)(s 1)(s 4)rec xs xt right0).
 intros K h bit v upper bd eu ea obs0 lhs rhs first.
 pose proof(upper _ child)as got;rewrite ArithmeticDevelopedSpineSweepDemand.line_ren in got.
 eapply(go J z s more et el fs ft xs xt left0 right0 K h bit v upper bd eu ea obs0 lhs rhs first).
 exact(ArithmeticDevelopedSpineSweepDemand.use K R(rr h(rr z e))(rn h(rn z x))(rn h(rn z U))(rn h(rn z a))(rn h(s 1))(rn h(s 4))(v 8)(v 10)got rhs).
Qed.
Definition at_children G R e f x T o uf ux bl br:=forall J z F L,mv G J z->
 bounds J(observer(rr z e))((rr z e)31)(rn z(app uf ux))(rn z(tag(o 5)bl br))->bounds J(observer(rr z e))((rr z e)30)F L->
 derives J(route(rr z e)(rn z(app uf ux))(rn z(tag(o 5)bl br))F L)->forall K h y b,mv J K h->
 derives K(edge(rr h(rr z e))(rn h F)(rn h L)y b)->
 both_children K R(rr h(rr z e))(rn h(rn z f))(rn h(rn z(pi(o 0)(o 1))))(rn h(rn z(o 10)))(rn h(rn z x))(rn h(rn z(o 0)))(rn h(rn z(o 12)))(rn h(rn z uf))(rn h(rn z ux))(rn h(rn z bl))(rn h(rn z br))(rn h F)(rn h L)y b
 (result R(rr h(rr z e))(rn h(rn z(app f x)))(rn h(rn z T))(rn h(rn z(label o)))(rn h F)(rn h L)y b).

Lemma assemble G R e f x T o uf ux bl br (m:derives G(bank(observer e)))(tab:derives G(tables(grid e)))
 (left0:derives G(demand R e f(pi(o 0)(o 1))(o 10)uf bl))(right0:derives G(demand R e x(o 0)(o 12)ux br))
 (go:at_children G R e f x T o uf ux bl br):derives G(demand R e(app f x)T(label o)(app uf ux)(tag(o 5)bl br)).
Proof.
 eapply(ArithmeticDevelopedPhysicalSpineReturn.extend G R e f x T o uf ux bl br m tab left0).
 intros J z F L more sc dc route0 K h y b ext op.
 pose proof(ext _ (more _ right0))as rec;rewrite !ArithmeticDevelopedPrefixDemand.demand_ren_at in rec.
 exact(collect K R(rr h(rr z e)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rec(go J z F L more sc dc route0 K h y b ext op)).
Qed.

Definition leaf G R X e:=forall J h z Y,mv G J h->(forall i,z i=rn h(e i))->Y=rx h X->
 forall t T l u a,derives J(signed Y(z 0)(z 1)(z 2)t T l)->derives J(copy(box z)(z 3)(z 4)(z 5)t l u a)->
 derives J(Imp(Not(app_head t))(demand R z t T l u a)).
Definition application G R X e:=forall J h z Y,mv G J h->(forall i,z i=rn h(e i))->Y=rx h X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->at_children J R z f x T o uf ux bl br.
Lemma decide G t A (yes:derives G(Imp(app_head t)A))(no0:derives G(Imp(Not(app_head t))A)):derives G A.
Proof. eapply or_elim;[apply classical|eapply imp_elim;[apply under;exact yes|apply here]|eapply imp_elim;[apply under;exact no0|apply here]]. Qed.
Theorem on_sweep G R X e t T l u a F L y b (ck:derives G(conditions(obs X)))(chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))(hd:derives G(app_head t))(typed:derives G(signed X(e 0)(e 1)(e 2)t T l))
 (copy0:derives G(copy(box e)(e 3)(e 4)(e 5)t l u a))(mp:derives G(bank(observer e)))(tab:derives G(tables(grid e)))
 (src:bounds G(observer e)(e 31)u a)(dst:bounds G(observer e)(e 30)F L)(path:derives G(route e u a F L))(pass:derives G(edge e F L y b))
 (leaves:leaf G R X e)(apps:application G R X e):derives G(result R e t T l F L y b).
Proof.
 assert(methods:ArithmeticFusedOccurrenceCopySpineFold.child_rows G(motive R)X e).
 { intros J g z Y ext same ey f x U o uf ux bl br fr recF recX.
   pose(combine:=apps J g z Y ext same ey f x U o uf ux bl br fr).
   destruct fr as [orig fn0 arg0 op0 val0 parent joined].
   assert(m:derives J(bank(observer z))).
   { pose proof(ext _ mp)as moved;rewrite ArithmeticUniformStampObservers.models_ren in moved.
     unfold bank,ArithmeticUniformStampObservers.ceiling_size,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size,observer,rr in moved|-*.
     repeat rewrite same;exact moved. }
   assert(ts:derives J(tables(grid z))).
   { pose proof(ext _ tab)as moved;unfold tables in moved|-*;rewrite ArithmeticLiftedPassProgram.model_ren in moved;unfold grid;repeat rewrite same;exact moved. }
   eapply(assemble J R z f x U o uf ux bl br m ts);[eapply decide;[exact recF|exact(leaves J g z Y ext same ey _ _ _ _ _ fn0 op0)]|
      eapply decide;[exact recX|exact(leaves J g z Y ext same ey _ _ _ _ _ arg0 val0)]|exact combine]. }
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_children G(motive R)X e t T l u a ck chart machine methods hd typed copy0).
 exact(ArithmeticDevelopedSpineSweepDemand.use G R e t T l F L y b(ArithmeticDevelopedPrefixDemand.use_at G R e t T l u a F L rows src dst path)pass).
Qed.
End ArithmeticDevelopedOperandInduction.
Print Assumptions ArithmeticDevelopedOperandInduction.on_sweep.
