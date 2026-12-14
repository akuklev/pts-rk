(** Type the direct product return in the funded outer destination for
    every sort or variable in either component, including index one. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticNeutralClassifierReadback
 ArithmeticCapturedBinderRows ArithmeticFusedResidentBodyRules ArithmeticFusedResidentSortReturn ArithmeticFusedResidentProjection
 ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedResidentStamp
 ArithmeticFusedHiddenSweepWindow ArithmeticSourceLocations ArithmeticFusedOperandBranches ArithmeticTypingRowDescent ArithmeticRankStampNodes
 ArithmeticCapturedInnerReadCases ArithmeticCallBounds ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticSourceModelWitnesses
 ArithmeticFusedOperandDigitBudget ArithmeticFusedPathDeclarationSquarePrice ArithmeticPairDeductions
 ArithmeticFusedResidentProductLeaves ArithmeticFusedResidentOperandReads ArithmeticFusedResidentDirectBeta ArithmeticFusedResidentProductDestination ArithmeticFusedResidentDestinationRoom ArithmeticFusedPathDeclarationAllocation ArithmeticSourceBetaLeafCases ArithmeticSourceApplicationObservations ArithmeticProjectedBinderWeakening ArithmeticFusedResidentArgumentRead ArithmeticDiscreteOrder.
Module ArithmeticFusedResidentFiringDestination.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num M a i:=(fact(syntax_table M)(Succ(syntax_bound M))Natural[a;i]).
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation room:=ArithmeticFusedPathDeclarationVariableChild.budget. Local Abbreviation data:=ArithmeticFusedResidentSortReturn.result.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation site:=ArithmeticFusedOperandScene.scene.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source.
Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Opaque iterate.

Local Abbreviation product:=ArithmeticFusedResidentProductLeaves.family.
Local Abbreviation ready M Z v:=(ArithmeticProjectedBinderWeakening.available M Z(syntax_bound M)(iterate 3590 v)).
Local Ltac cost m v:=let z:=fresh in pose proof(m _ v)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Lemma priced G variable codvar Z e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w name other (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (fnraw:derives G(raw M k u f fr))(argraw:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))
 (space:derives G(ready M Z v))(shape:derives G(Eq(w 3)(product variable codvar name other)))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):
 derives G(ty Z n D y(srt c)).
Proof.
 pose(pair:=ArithmeticFusedResidentSortReturn.at_firing G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w
 window rs loc fit seed normal src fnraw argraw edge bs).
 pose(actual:=and_right _ _ _ pair). pose(cal:=and_right _ _ _ (and_right _ _ _ actual)).
 pose(arg:=and_left _ _ _ (and_right _ _ _ src)). pose(old:=and_left _ _ _ (and_left _ _ _ arg)).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)qb)).
 pose(dd:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ loc)(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 old)(transitive _ _ _ _ qb(increasing 1150 G v)))).
 pose(formed:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))))).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 formed)qb).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 assert(tail:derives G(row M n Zero ar(w 3)(w 4)(w 1)y))by exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))).

 pose(srcU:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ src)))).
 pose(reads:=ArithmeticFusedResidentOperandReads.from_source G Q K F T R budget v r j n k C D u a U(srt ca)ar(w 2)(w 3)
 rs prev loc fit srcU arg(and_left _ _ _ actual)(and_left _ _ _ (and_right _ _ _ actual))argraw).
 pose(compact:=ArithmeticFusedResidentArgumentRead.at_subject G e mid stop grade v q K F T R budget r n k C D u a U ar(syntax_bound M)(syntax_table M)
 window rs loc seed old(original_model _ _ mm)argraw bs).
 pose(small_ar:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;ar]3(and_left _ _ _ compact)))
 (transitive _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ksize rs))(height_monotone 1150 2352 ltac:(lia)G v))).
 pose(body_clock:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ (and_right _ _ _ edge)))script).
 pose(code:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G _ _))cc).
 pose(nbound:=transitive _ _ _ _ nn(increasing 1200 G v)).
 eapply ArithmeticFusedResidentSortReturn.use;[exact cal|].
 intros J g B m formation rd;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticFusedResidentProductLeaves.family_ren in sh.
 exact(ArithmeticFusedResidentProductDestination.at_family J variable codvar(rename_parameters g M)(rename_parameters g Z)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g(w 2))(rn g(w 3))B
 (rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c)(rn g(w 4))(rn g(w 1))(rn g y)(rn g name)(rn g other)
 ltac:(lift m mm conditions_rename)ltac:(let z:=fresh in pose proof(m _ (ArithmeticFusedPathDeclarationProductRanks.paid rs))as z;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in z;exact z)
 ltac:(lift m space ArithmeticFusedResidentProductDestination.space_ren)ltac:(cost m nbound)ltac:(cost m dd)ltac:(cost m small_ar)(ArithmeticFusedResidentOperandReads.later _ _ _ _ _ _ _ _ _ m reads)(m _ code)ltac:(cost m body_clock)ltac:(cost m value)
 ltac:(lift m tail ArithmeticCapturedBinderRows.row_ren)sh formation rd).
Qed.
Theorem at_family G variable codvar Z e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w name other (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (fnraw:derives G(raw M k u f fr))(argraw:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))
 (space:derives G(ready M Z v))(shape:derives G(Eq(w 3)(product variable codvar name other)))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):
 derives G(ty Z n D y(srt c)).
Proof.
 eapply(ArithmeticFusedOperandDigitBudget.choose G v _);intros J g P m mp cap bs bn.
 pose(old:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose(L:=rn g v).
 assert(lim:derives J(ArithmeticFusedPathDeclarationSquarePrice.bounds P(iterate 1150 L))).
 {apply and_intro;eapply transitive;[exact(and_left _ _ _ cap)|apply height_monotone;lia|exact(and_right _ _ _ cap)|apply height_monotone;lia]. }
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.Resources _ _ P _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready old)
 (ArithmeticFusedPathDeclarationProductRanks.incl old)(ArithmeticFusedPathDeclarationProductRanks.paid old)(ArithmeticFusedPathDeclarationProductRanks.qsize old)mp lim
 (ArithmeticFusedPathDeclarationProductRanks.normal old)(ArithmeticFusedPathDeclarationProductRanks.credit old)).
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ normal)as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0.
 pose proof(m _ src)as src0;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticArgumentPruning.unary_rename in src0.
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticFusedResidentProductLeaves.family_ren in sh.
 exact(priced J variable codvar(rename_parameters g Z)(rr g e)(moved g mid)(moved g stop)(rn g grade)L(rr g q)P(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)(rn g j)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g c)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g fr)(rn g ar)(rn g h)(rn g y)(rr g w)(rn g name)(rn g other)
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)rs1 ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)
 ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)(m _ fit)ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)nf0 src0
 ltac:(lift m fnraw fact_rename)ltac:(lift m argraw fact_rename)ltac:(lift m edge ArithmeticFusedResidentDirectBeta.beta_ren)bs ltac:(lift m space ArithmeticFusedResidentProductDestination.space_ren)sh ltac:(cost m script)ltac:(cost m value)).
Qed.

Definition family_case G mid stop v: Type :=
 forall (variable codvar:bool) K F T R r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w name other,
 let Q:=at_model mid in let M:=dst F T R in
 res G Q K M F T R(ArithmeticFusedPathDeclarationAllocation.wide v)v r->
 derives G(stamp Q M F v r j)->derives G(site Q F v r n k C D u)->derives G(Le j(low Q))->
 derives G(ty Q(r 0)(r 1)(r 2)(r 3))->derives G(nf M(Succ n)(app f a))->
 derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha)->
 derives G(raw M k u f fr)->derives G(raw M k u a ar)->derives G(beta M n fr ar h y w)->
 derives G(Eq(w 3)(product variable codvar name other))->derives G(Le h(iterate 2352 v))->derives G(Le y(iterate 652 v))->
 derives G(ty(at_model stop)n D y(srt c)).

Theorem beta_source G e a z c r d i k mid p wa wc wt wx v q j h u out
 (obs:ArithmeticSourceBetaLeafCases.observations G e a z c r d i k mid p wa wc wt wx v q j h u out):
 family_case G mid z v.
Proof.
 intros variable codvar K F T R root tick n cutoff C D arg f x s U V ca av cb bv tr hc ha fr ar clock y w name other Q M rs.
 intros prev loc fit seed normal src fnraw argraw edge shape script value.
 exact(at_family G variable codvar(at_model z)e mid z(p 12)v q K F T R _ root tick n cutoff C D arg f x s U V ca av cb bv tr hc ha fr ar clock y w name other
 (ArithmeticFusedHiddenSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)rs prev loc fit seed normal src fnraw argraw edge
 (ArithmeticFusedResidentDestinationRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K F T R root obs rs)shape script value).
Qed.

Theorem application_source G b e mid stop r d h C p w s mode v q j k u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 family_case G mid stop v.
Proof.
 intros variable codvar K F T R root tick n cutoff C0 D arg f x c U V ca av cb bv tr hc ha fr ar clock y branch name other Q M rs.
 intros prev loc fit seed normal src fnraw argraw edge shape script value.
 exact(at_family G variable codvar(at_model stop)e mid stop(w 15)v q K F T R _ root tick n cutoff C0 D arg f x c U V ca av cb bv tr hc ha fr ar clock y branch name other
 (ArithmeticFusedHiddenSweepWindow.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)rs prev loc fit seed normal src fnraw argraw edge
 (ArithmeticFusedResidentDestinationRoom.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K F T R root obs rs)shape script value).
Qed.
End ArithmeticFusedResidentFiringDestination.
Print Assumptions ArithmeticFusedResidentFiringDestination.at_family.
Print Assumptions ArithmeticFusedResidentFiringDestination.beta_source.
Print Assumptions ArithmeticFusedResidentFiringDestination.application_source.
