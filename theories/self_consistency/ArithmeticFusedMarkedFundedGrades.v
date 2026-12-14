(** Obtain both compact factor reads from independently observed normal
    sweep prefixes at the original source. Use one fresh compact checker
    for the two reads before returning the graded product at its binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticLambdaWorkerProfile ArithmeticSourceLocations
 ArithmeticFusedHiddenSweepWindow ArithmeticFusedHiddenRawHistory ArithmeticFusedHiddenFactorHistories ArithmeticFusedHiddenFactorRead
 ArithmeticFusedOperandDigitBudget ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedMarkedProductGrades ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSquare ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedResidentStamp
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax
 ArithmeticTypingOffsetParameters ArithmeticBinaryConstructors ArithmeticFusedSymbolicOffsetEvidence ArithmeticNormalizedApplicationOrigin ArithmeticFusedSymbolicVariableDepth.
Module ArithmeticFusedMarkedFundedGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation bound:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation bp:=ArithmeticFusedHiddenFactorRead.readable.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Ltac budget m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Definition observed P N n x y i:=And(frame P)(And(conditions N)(And(pre(P 0)(P 5)n x y i)(nf N n y))).
Lemma observed_ren P N n x y i f:rename_formula f(observed P N n x y i)=observed(rr f P)(rename_parameters f N)(rn f n)(rn f x)(rn f y)(rn f i).
Proof. unfold observed;cbn[rename_formula];rewrite ArithmeticParallelPassObservation.frame_rename,conditions_rename,ArithmeticLambdaWorkerProfile.prefix_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.

Lemma read_at G e mid stop grade v q P N n x y i K (w:win G e mid stop grade v q)
 (data:derives G(ArithmeticFusedHiddenFactorHistories.input v q(digit mid)n x))(len:derives G(Le i(Succ grade)))(seen:derives G(observed P N n x y i))
 (mk:derives G(conditions K))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):derives G(bp K v n x y).
Proof. exact(ArithmeticFusedHiddenFactorRead.compact _ _ _ _ _ _ _ _ _ _ _ _ _ _ w data len(and_left _ _ _ seen)
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ seen)))(and_left _ _ _ (and_right _ _ _ seen))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ seen)))mk bs bn). Qed.

Lemma both G e mid stop grade v q p N p1 N1 n ar br na nb i l X (w:win G e mid stop grade v q)
 (data:derives G(And(ArithmeticFusedHiddenFactorHistories.input v q(digit mid)n ar)(ArithmeticFusedHiddenFactorHistories.input v q(digit mid)(Succ n)br)))
 (ia:derives G(Le i(Succ grade)))(ib:derives G(Le l(Succ grade)))(oa:derives G(observed p N n ar na i))(ob:derives G(observed p1 N1(Succ n)br nb l))
 (go:forall J f K ha hb,mv G J f->derives J(conditions K)->derives J(bound K(iterate 1150(rn f v)))->
 derives J(read K(rn f n)(rn f ar)ha(rn f na))->derives J(read K(Succ(rn f n))(rn f br)hb(rn f nb))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticFusedOperandDigitBudget.choose G v X);intros J g K m mk cap bs bn.
 pose(w1:=ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m w).
 pose(left:=read_at J _ _ _ _ _ _ (rr g p)(rename_parameters g N)(rn g n)(rn g ar)(rn g na)(rn g i)K w1
 ltac:(lift m (and_left _ _ _ data) ArithmeticFusedHiddenFactorHistories.input_ren)(m _ ia)ltac:(lift m oa observed_ren)mk bs bn).
 pose(right:=read_at J _ _ _ _ _ _ (rr g p1)(rename_parameters g N1)(Succ(rn g n))(rn g br)(rn g nb)(rn g l)K w1
 ltac:(lift m (and_right _ _ _ data) ArithmeticFusedHiddenFactorHistories.input_ren)(m _ ib)ltac:(lift m ob observed_ren)mk bs bn).
 eapply(ArithmeticFusedHiddenFactorRead.use _ _ _ _ _ _ _ left);intros L h ha m1 ra.
 eapply(ArithmeticFusedHiddenFactorRead.use _ _ _ _ _ _ _ ltac:(lift m1 right ArithmeticFusedHiddenFactorRead.readable_ren));intros H b hb m2 rb.
 pose(hb0:=fun a=>b(h a)). pose(ghb:=fun a=>b(h(g a))).
 pose(mh:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m1 m2).
 pose(all0:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(m2 _ ra)as ra1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in ra1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in rb;cbn[rename_term]in rb;rewrite !rename_term_comp in rb.
 eapply(go H ghb(rename_parameters hb0 K)(rn b ha)hb all0 ltac:(lift mh mk conditions_rename));[|exact ra1|exact rb].
 pose proof(mh _ cap)as lim;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename,rename_term_comp in lim.
 apply and_intro;eapply transitive;[exact(and_left _ _ _ lim)|apply height_monotone;lia|exact(and_right _ _ _ lim)|apply height_monotone;lia].
Qed.

Theorem at_application G e mid stop grade v q pref rank sel bind K F T R r j n k C D u f y t X U V ca av cb bv tr hc ha o W S0 ar br ur total
 p N na i p1 N1 nb l after d a b
 (Q:=at_model mid)(M:=dst F T R)(label:=ArithmeticSelectedStampWitness.Settings Q pref rank sel bind)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R(iterate 2471 v)v r)(seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (outer:derives G(mix Q M j(Succ n)C(app f y)t X U V ca av cb bv tr hc ha))
 (inner:derives G(orig label(Succ n)C f y(pi U V)o))(square:derives G(diag W S0 n k u y(o 1)(o 6)ar br ur total))
 (ia:derives G(Le i(Succ grade)))(ib:derives G(Le l(Succ grade)))(oa:derives G(observed p N n ar na i))(ob:derives G(observed p1 N1(Succ n)br nb l))
 (raw:derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;na;nb;after]))(paid:derives G(read M n after d(pi a b)))
 (zb:derives G(Le(pi a b)(iterate 652 v)))(cost:derives G(Le after(iterate 1451 v)))(script:derives G(Le d(iterate 1451 v))):
 derives G(grades M n D a b ca av cb bv).
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ inner)).
 pose(data:=ArithmeticFusedHiddenFactorHistories.at_application G e mid stop grade v q K F T R(iterate 2471 v)r n k C D u f y(pi U V)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 6)(o 7)(o 8)W S0 ar br ur total w rs loc seed0 parts square).
 assert(ub:derives G(Le u v)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
   intros J g V0 m pt;pose(w1:=ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m w).
   pose(sm:=ArithmeticFusedHiddenRawHistory.offset J _ _ _ _ _ _ (rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g(iterate 2471 v))(rr g r)
   (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V0(rn g y)(rn g(o 0))w1
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(pose proof(m _ loc)as place;rewrite ArithmeticFusedOperandScene.scene_ren in place;exact(and_left _ _ _ (and_right _ _ _ place)))pt
   ltac:(lift m seed0 ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m (and_left _ _ _ (and_right _ _ _ parts)) ArithmeticTypedEnvironmentSyntax.typing_rename)).
   exact(transitive _ _ _ _ sm(transitive _ _ _ _ (height_monotone 79 384 ltac:(lia)J _)(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w1))). }
 eapply(both _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w data ia ib oa ob).
 intros J g P dh dk m mp bp0 left right;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as old;rewrite iterate_rename in old.
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.Resources _ _ P _ _ _ _ _ _ _
 (ArithmeticFusedPathDeclarationProductRanks.ready old)(ArithmeticFusedPathDeclarationProductRanks.incl old)(ArithmeticFusedPathDeclarationProductRanks.paid old)
 (ArithmeticFusedPathDeclarationProductRanks.qsize old)mp bp0(ArithmeticFusedPathDeclarationProductRanks.normal old)(ArithmeticFusedPathDeclarationProductRanks.credit old)).
 eapply(ArithmeticFusedMarkedProductGrades.at_square J(ArithmeticSelectedStampWitness.ren g label)P(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)
 (rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g y)(rn g t)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)
 (rr g o)(rn g W)(rn g S0)(rn g ar)(rn g br)(rn g ur)(rn g total)(rn g na)(rn g nb)dh dk(rn g after)(rn g d)(rn g a)(rn g b)rs1
 ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)(m _ fit)).
 - pose proof(m _ outer)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ inner)as h;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - lift m square ArithmeticFusedPathDeclarationSquare.diagram_ren.
 - exact left. - exact right. - lift m raw fact_rename.
 - pose proof(m _ paid)as h;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - exact(m _ ub).
 - pose proof(m _ zb)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename in h;exact h.
 - budget m cost. - budget m script.
Qed.
End ArithmeticFusedMarkedFundedGrades.
Print Assumptions ArithmeticFusedMarkedFundedGrades.at_application.
