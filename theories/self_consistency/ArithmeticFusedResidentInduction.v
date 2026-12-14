(** Discharge the non-application constructors of the bounded resident
    sort query at its original typing stamp. A remaining application
    receives the actual strict predecessor and the normalization read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedResidentStamp
 ArithmeticFusedResidentLeaves ArithmeticFusedResidentProductRule ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandDeclarationMaps ArithmeticFusedOperandBranches ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticCapturedBinderRows ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticFactTransport ArithmeticTypingOffsetParameters ArithmeticTypingRowDescent ArithmeticTypedHeadCases ArithmeticSortedHeadExclusion
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticFusedFutureTypedBinder.
Module ArithmeticFusedResidentInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation wide v:=(iterate 2471 v).
Local Abbreviation srt:=(unary TSort). Local Abbreviation app:=(binary TApp). Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Ltac lift m h law:=let t:=fresh in pose proof(m _ h)as t;rewrite law in t;exact t.
Local Ltac budget m h:=let t:=fresh in pose proof(m _ h)as t;cbn[rename_formula]in t;rewrite iterate_rename in t;exact t.
Local Opaque iterate.

Definition applications G Q M F v r:=forall J g j n k C D u f a c x h y U V ca av cb bv tr hc ha,
 mv G J g->let Q1:=rename_parameters g Q in let M1:=rename_parameters g M in let F1:=Oren g F in let v1:=rn g v in let r1:=rr g r in
 derives J(stamp Q1 M1 F1 v1 r1 j)->derives J(site Q1 F1 v1 r1 n k C D u)->derives J(Le j(low Q1))->
 derives J(nf M1(Succ n)(app f a))->derives J(mix Q1 M1 j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha)->
 derives J(row M1 n k u(app f a)x h y)->derives J(Le h(iterate 2352 v1))->derives J(Le y(iterate 652 v1))->
 derives J(ty M1 n D y(srt c)).
Lemma scene_ext Q F v r z n k C D u (same:forall i,i<4->r i=z i):site Q F v r n k C D u=site Q F v z n k C D u.
Proof. unfold site,ArithmeticFusedSymbolicOffsetEvidence.evidence,ArithmeticFusedSymbolicOffsetEvidence.point,ArithmeticFusedOperandDeclarationMaps.maps;
 repeat rewrite same by lia;reflexivity. Qed.
Lemma inputs_ext Q M F v r z j n k C D u t c x h y (same:forall i,i<4->r i=z i):
 ArithmeticFusedResidentStamp.inputs Q M F v r j n k C D u t c x h y=ArithmeticFusedResidentStamp.inputs Q M F v z j n k C D u t c x h y.
Proof. unfold ArithmeticFusedResidentStamp.inputs;rewrite(scene_ext Q F v r z n k C D u same);reflexivity. Qed.
Local Ltac roots:=intros i _;apply rename_term_comp.
Lemma carry G Q M F v r J g (m:mv G J g)(go:applications G Q M F v r):
 applications J(rename_parameters g Q)(rename_parameters g M)(Oren g F)(rn g v)(rr g r).
Proof.
 intros L e j n k C D u f a c x h y U V ca av cb bv tr hc ha more;cbn zeta.
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticFusedFutureTypedBinder.prefix_comp,rename_term_comp.
 rewrite (ArithmeticFusedResidentStamp.row_ext _ _ _ _ (rr e(rr g r))(rr(fun i=>e(g i))r) _ ltac:(roots)),
 (scene_ext _ _ _ (rr e(rr g r))(rr(fun i=>e(g i))r) _ _ _ _ _ ltac:(roots)).
 exact(go L(fun i=>e(g i))j n k C D u f a c x h y U V ca av cb bv tr hc ha(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
Qed.
Lemma application G Q K F T R v r j n k C D u f a c x h y (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (old:derives G(obs Q M(Succ j)(Succ n)C(app f a)(srt c)))(op:derives G(row M n k u(app f a)x h y))
 (script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v)))(go:applications G Q M F v r):derives G(ty M n D y(srt c)).
Proof.
 pose(norm:=and_right _ _ _ (and_left _ _ _ old)). pose(occur:=and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ old))(and_right _ _ _ old)).
 eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed G Q M j(Succ n)C(app f a)(srt c)f a _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))
 fit(ArithmeticFusedPathDeclarationProductRanks.normal rs)norm occur(eq_reflexivity _ _)).
 intros J g U V ca av cb bv tr hc ha m src;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in src.
 pose proof(m _ norm)as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0.
 pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in rd.
 exact(go J g(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g c)(rn g x)(rn g h)(rn g y)
 U V ca av cb bv tr hc ha m ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ (ArithmeticCallBounds.forget_successor _ _ _ fit))nf0 src rd ltac:(budget m script)ltac:(budget m value)).
Qed.
Lemma dispatch G Q K F T R v r j n k C D u t c x h y (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(obs Q M(Succ j)(Succ n)C t(srt c)))(op:derives G(row M n k u t x h y))
 (script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v)))(go:applications G Q M F v r):derives G(ty M n D y(srt c)).
Proof.
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)C t(srt c)_ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))(and_left _ _ _ (and_left _ _ _ old))).
 - intros J g flag a m shape.
   rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
   pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in o.
   pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
   pose(leaf:=ArithmeticFusedOperandBranches.change _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity J _)o).
   eapply(ArithmeticFusedResidentLeaves.leaf J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g M)(Oren g F)(rn g T)(rn g R)(rn g(wide v))(rn g v)(rr g r)
     (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)flag a(rn g c)(rn g x)(rn g h)(rn g y));[exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)|
     lift m loc ArithmeticFusedOperandScene.scene_ren|exact(and_left _ _ _ (and_left _ _ _ leaf))|
     exact(ArithmeticFusedOperandBranches.change_row _ _ _ _ _ _ _ _ _ _ shape rd)|budget m value].
 - intros J g kind a b m shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
   pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in o.
   pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
   pose(orig:=ArithmeticFusedOperandBranches.change _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity J _)o).
   pose(phys:=ArithmeticFusedOperandBranches.change_row _ _ _ _ _ _ _ _ _ _ shape rd).
   pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as later;rewrite iterate_rename in later.
   pose proof(m _ loc)as here0;rewrite ArithmeticFusedOperandScene.scene_ren in here0.
   pose proof(m _ prev)as prev1;rewrite ArithmeticFusedResidentStamp.row_ren in prev1.
   destruct kind.
   + eapply(ArithmeticFusedResidentProductRule.earlier J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)
     (rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)a b(srt(rn g c))(rn g x)(rn g h)(rn g y)later prev1 here0(m _ fit)
     ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)orig phys ltac:(budget m script)ltac:(budget m value)).
   + apply false_elim;eapply ArithmeticSortedHeadExclusion.lambda;[exact(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready later))|exact(and_left _ _ _ (and_left _ _ _ orig))].
   + exact(application J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)
      a b(rn g c)(rn g x)(rn g h)(rn g y)later prev1 here0(m _ fit)orig phys ltac:(budget m script)ltac:(budget m value)(carry _ _ _ _ _ _ _ _ m go)).
Qed.
Theorem all_rows G Q K F T R v r (M:=dst F T R)(rs:res G Q K M F T R(wide v)v r)
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(go:applications G Q M F v r):derives G(All(ArithmeticFusedResidentStamp.property Q M F v r)).
Proof.
 apply ArithmeticFusedResidentStamp.induction;intros J g j m prev;apply ArithmeticFusedResidentStamp.intro.
 intros L e s more data0. pose(move:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more). pose(f:=fun i=>e(g i)).
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticFusedFutureTypedBinder.prefix_comp,rename_term_comp in data0.
 rewrite (inputs_ext _ _ _ _ (rr e(rr g r))(rr f r) _ _ _ _ _ _ _ _ _ _ _ ltac:(roots))in data0.
 rewrite ArithmeticFusedFutureTypedBinder.prefix_comp.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move rs)as later;rewrite iterate_rename in later.
 pose proof(more _ prev)as smaller;rewrite ArithmeticFusedResidentStamp.row_ren,!ArithmeticCapturedBetaEndpoint.model_comp,
 ArithmeticFusedFutureTypedBinder.prefix_comp,rename_term_comp in smaller.
 rewrite(ArithmeticFusedResidentStamp.row_ext _ _ _ _ (rr e(rr g r))(rr f r) _ ltac:(roots))in smaller.
 pose(site0:=and_left _ _ _ data0). pose(ready:=and_right _ _ _ data0). pose(rest:=and_right _ _ _ ready).
 pose(rows:=and_right _ _ _ rest). pose(pay:=and_right _ _ _ rows).
 eapply(dispatch L(rename_parameters f Q)(rename_parameters f K)(Oren f F)(rn f T)(rn f R)(rn f v)(rr f r)(rn e j)(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)
 later smaller site0(and_left _ _ _ ready)ltac:(lift move seed ArithmeticTypedEnvironmentSyntax.typing_rename)(and_left _ _ _ rest)(and_left _ _ _ rows)
 (and_left _ _ _ pay)(and_right _ _ _ pay)(carry _ _ _ _ _ _ _ _ move go)).
Qed.
End ArithmeticFusedResidentInduction.
Print Assumptions ArithmeticFusedResidentInduction.all_rows.
