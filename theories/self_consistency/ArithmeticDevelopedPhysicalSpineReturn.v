(** Fold the real offset and sweep frames at every original typed
    application. The property is indexed by the original judgment,
    physical input and the actual term/mark pair returned by that sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineDeclaration
 ArithmeticDevelopedPrefixDemand ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedPhysicalSpineFold ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticUniformStampObservers ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetInduction.
Module ArithmeticDevelopedPhysicalSpineReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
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

Definition reply G e t T l u a R:=
 forall J f F L,mv G J f->bounds J(observer(rr f e))((rr f e)31)(rn f u)(rn f a)->bounds J(observer(rr f e))((rr f e)30)F L->
 derives J(route(rr f e)(rn f u)(rn f a)F L)->forall K g y b,mv J K g->derives K(edge(rr g(rr f e))(rn g F)(rn g L)y b)->
 derives K(result R(rr g(rr f e))(rn g(rn f t))(rn g(rn f T))(rn g(rn f l))(rn g F)(rn g L)y b).
Lemma request G R e t T l u a (go:reply G e t T l u a R):
 derives G(demand R e t T l u a).
Proof.
 apply ArithmeticDevelopedPrefixDemand.introduce_at;intros J f F L more src dst path.
 apply ArithmeticDevelopedSpineSweepDemand.introduce;exact(go J f F L more src dst path).
Qed.

Definition ascent G R e f x T o uf ux bl br:=forall J z F L,mv G J z->
 bounds J(observer(rr z e))((rr z e)31)(rn z(app uf ux))(rn z(tag(o 5)bl br))->bounds J(observer(rr z e))((rr z e)30)F L->
 derives J(route(rr z e)(rn z(app uf ux))(rn z(tag(o 5)bl br))F L)->forall K h y b,mv J K h->
 derives K(edge(rr h(rr z e))(rn h F)(rn h L)y b)->
 children K R(rr h(rr z e))(rn h(rn z f))(rn h(rn z(pi(o 0)(o 1))))(rn h(rn z(o 10)))(rn h(rn z uf))(rn h(rn z ux))(rn h(rn z bl))(rn h(rn z br))(rn h F)(rn h L)y b
 (result R(rr h(rr z e))(rn h(rn z(app f x)))(rn h(rn z T))(rn h(rn z(label o)))(rn h F)(rn h L)y b).

Lemma extend G R e f x T o uf ux bl br (mp:derives G(bank(observer e)))(tab:derives G(tables(grid e)))
 (child:derives G(demand R e f(pi(o 0)(o 1))(o 10)uf bl))(go:ascent G R e f x T o uf ux bl br):
 derives G(demand R e(app f x)T(label o)(app uf ux)(tag(o 5)bl br)).
Proof.
 apply request;intros J z F L ext src dst path K h y b more op.
 pose(E:=rr h(rr z e)).
 pose proof(more _ (ext _ mp))as mc;rewrite !ArithmeticUniformStampObservers.models_ren in mc.
 pose proof(more _ (ext _ tab))as ts;unfold tables in ts;rewrite !ArithmeticLiftedPassProgram.model_ren in ts.
 pose proof(more _ (ext _ child))as ih;rewrite !ArithmeticDevelopedPrefixDemand.demand_ren_at in ih.
 pose(sc:=ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src).
 pose(dc:=ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst).
 pose proof(more _ path)as after;rewrite ArithmeticDevelopedPrefixedSpineFrame.path_ren in after.
 rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticDevelopedPrefixedSpineFrame.tag_ren in sc,after.
 eapply(ArithmeticDevelopedPhysicalSpineFold.at_parent K R E(rn h(rn z f))(rn h(rn z(pi(o 0)(o 1))))(rn h(rn z(o 10)))(rn h(rn z uf))(rn h(rn z ux))
 (rn h(rn z bl))(rn h(rn z br))(rn h(rn z(o 5)))(rn h F)(rn h L)y b _ mc ts sc dc after op ih).
 exact(go J z F L ext src dst path K h y b more op).
Qed.

Definition terminal G R X e:=forall J f z Y,mv G J f->(forall i,z i=rn f(e i))->Y=rx f X->
 forall fn x T o uf ux bl br,node J Y z fn x T o uf ux bl br->derives J(decl Y(z 1)(z 2)fn(pi(o 0)(o 1)))->
 derives J(endcase Y z fn o uf bl)->reply J z(app fn x)T(label o)(app uf ux)(tag(o 5)bl br) R.
Definition parent G R X e:=forall J f z Y,mv G J f->(forall i,z i=rn f(e i))->Y=rx f X->
 forall fn x T o uf ux bl br,node J Y z fn x T o uf ux bl br->derives J(app_head fn)->ascent J R z fn x T o uf ux bl br.
Theorem fold G R X e t T l u a F L y b (ck:derives G(conditions(obs X)))(chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))(hd:derives G(app_head t))(typed:derives G(signed X(e 0)(e 1)(e 2)t T l))
 (copy0:derives G(copy(box e)(e 3)(e 4)(e 5)t l u a))(mp:derives G(bank(observer e)))(tab:derives G(tables(grid e)))
 (src:bounds G(observer e)(e 31)u a)(dst:bounds G(observer e)(e 30)F L)(path:derives G(route e u a F L))(pass:derives G(edge e F L y b))
 (initial:terminal G R X e)(above:parent G R X e):derives G(result R e t T l F L y b).
Proof.
 assert(methods:ArithmeticFusedOccurrenceCopySpineFold.methods G(motive R)X e).
 { constructor.
   - intros J f z Y ext same ey fn x U o uf ux bl br frame canon last.
     apply request;exact(initial J f z Y ext same ey fn x U o uf ux bl br frame canon last).
   - intros J f z Y ext same ey fn x U o uf ux bl br frame head ih.
     assert(m:derives J(bank(observer z))).
     { pose proof(ext _ mp)as moved;rewrite ArithmeticUniformStampObservers.models_ren in moved.
       unfold bank,ArithmeticUniformStampObservers.ceiling_size,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size,observer,rr in moved|-*.
       repeat rewrite same;exact moved. }
     assert(ts:derives J(tables(grid z))).
     { pose proof(ext _ tab)as moved;unfold tables in moved|-*;rewrite ArithmeticLiftedPassProgram.model_ren in moved;unfold grid;repeat rewrite same;exact moved. }
     exact(extend J R z fn x U o uf ux bl br m ts ih(above J f z Y ext same ey fn x U o uf ux bl br frame head)). }
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_checked G(motive R)X e t T l u a ck chart machine methods hd typed copy0).
 exact(ArithmeticDevelopedSpineSweepDemand.use G R e t T l F L y b(ArithmeticDevelopedPrefixDemand.use_at G R e t T l u a F L rows src dst path)pass).
Qed.
End ArithmeticDevelopedPhysicalSpineReturn.
Print Assumptions ArithmeticDevelopedPhysicalSpineReturn.fold.
