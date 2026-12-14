(** The earlier caller already determines a read of its developed
    classifier. Transport it to a named operand digit and collect the
    actual raw substitution, script and both caller sort codes together.
    There is no rank test on the operand and no supplied callee row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticNeutralClassifierReadback ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticFusedMarkedOperandHistory ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallee
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces
 ArithmeticDevelopedClassifierCaller ArithmeticRankedLookupInterfaces ArithmeticGreedyClassifierGrades ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax
 ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticGuardedSubstitutionSweep.
Module ArithmeticFusedCallerDigitRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation width:=ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation domcode c:=(ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation codcode c:=(ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).

Theorem across G Q W R q n B x v len L j y raw d z Z (mq:derives G(conditions Q))(fr:derives G(pass q))
 (sx:sc G n x)(sb:sc G(Succ n)B)(mr:derives G(model W R(Succ W)))(sub:derives G(ArithmeticGuardedSubstitutionSweep.raw W R B x raw))
 (start:derives G(read Q n raw d z))(loc:derives G(pos q n x v len L j y))(use:ArithmeticFusedMarkedOperandHistory.bounded_reads G n y B z d Z):derives G Z.
Proof.
 eapply (ArithmeticFusedMarkedCalleeHistory.read_pair G Q W R n x B raw d z Z mq mr sub start).
 intros J f M m mm r.
 eapply (ArithmeticFusedMarkedOperandHistory.at_digit J M(ren f q)(rn f n)(rn f B)(rn f x)(rn f v)(rn f len)(rn f L)(rn f j)
   (rn f y)(rn f raw)(rn f d)(rn f z)_ mm ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
   (sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m sb)r ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros K g C u c more mc fee got;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in got;rewrite rename_term_comp in fee.
 exact (use K _ C u c (join _ _ _ _ _ m more) mc fee got).
Qed.

Definition priced P n D y B a b ca i cb j raw script:=And(receipt P n y B (pi a b)raw script)(grades P n D a b ca i cb j).
Lemma priced_ren P n D y B a b ca i cb j raw script f:rename_formula f(priced P n D y B a b ca i cb j raw script)=
 priced(rename_parameters f P)(rn f n)(rn f D)(rn f y)(rn f B)(rn f a)(rn f b)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f raw)(rn f script).
Proof. unfold priced;cbn [rename_formula];rewrite ArithmeticNeutralClassifierReadback.pair_ren,ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Lemma collect G P H C n D y B a b ca i cb j raw script Z
 (mp:derives G(conditions P))(mh:derives G(conditions H))(mc:derives G(conditions C))
 (r:derives G(receipt P n y B (pi a b)raw script))(left:derives G(sorted H n D a ca i))(right:derives G(sorted C(Succ n)(xt D a)b cb j))
 (use:forall K g M,mv G K g->derives K(conditions M)->derives K(priced M(rn g n)(rn g D)(rn g y)(rn g B)(rn g a)(rn g b)(rn g ca)(rn g i)(rn g cb)(rn g j)
   (rn g raw)(rn g script))->derives K(rename_formula g Z)):derives G Z.
Proof.
 pose (w:=ArithmeticFusedZeroSelection.sum [width P;width H;width C]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w);intros K g R N T E m _ _ _ _ mm.
 pose (M:=ArithmeticTypedModelSyntax.instance (rn g w)R N T E).
 assert (incl:forall Q,derives G(conditions Q)->derives G(Le(width Q)w)->derives K(ArithmeticTypedSourceTransfer.includes(rename_parameters g Q)M)).
 { intros Q mq bound;exact (ArithmeticGreedyClassifierGrades.inclusion _ _ _ _ _ _ _ ltac:(lift m mq conditions_rename) mm (m _ bound)). }
 pose(ip:=incl P mp ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose(ih:=incl H mh ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose(ic:=incl C mc ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose proof(m _ r)as raw0;rewrite ArithmeticNeutralClassifierReadback.pair_ren,ArithmeticBinaryConstructors.binary_rename in raw0.
 pose proof(m _ left)as dom;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in dom.
 pose proof(m _ right)as cod;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in cod.
 apply (use K g M m mm);apply and_intro;[exact (ArithmeticFusedMarkedCallee.pair_up _ _ _ _ _ _ _ _ _ ip raw0)|].
 apply and_intro;apply and_intro;
 [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ ih);exact (and_left _ _ _ dom)|
  eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ih);exact (and_right _ _ _ dom)|
  eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ ic);exact (and_left _ _ _ cod)|
  eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ic);exact (and_right _ _ _ cod)].
Qed.

Definition result G n D y B a b ca i cb j Z:=forall J f M raw script oldscript residual,mv G J f->derives J(conditions M)->
 derives J(Le script residual)->derives J(Le residual oldscript)->
 derives J(priced M (rn f n)(rn f D)(rn f y)(rn f B)(rn f a)(rn f b)(rn f ca)(rn f i)(rn f cb)(rn f j)raw script)->
 derives J(rename_formula f Z).

Theorem caller_read G q n D B x old new U t A C price terminal dom cod sh root a b count I av bv v len L j y Z
 (fr:derives G(pass q))(sx:sc G n x)(sb:sc G(Succ n)B)(loc:derives G(pos q n x v len L j y))
 (ad:adv G n B x old new)(path:prod G n U t A C price old terminal dom cod sh)(ref0:caller G root n D dom cod(pi a b)count I a b av bv)
 (use:result G n D y B a b (domcode ref0) av (codcode ref0) bv Z):derives G Z.
Proof.
 eapply (ArithmeticDevelopedClassifierCaller.at_product G n B x old new U t A C price terminal dom cod sh root D a b count I av bv Z ad path ref0).
 intros J f Q d c m mq fees before after. rewrite ArithmeticBinaryConstructors.binary_rename in after.
 destruct ad as [W R mr sub V F S0 m1 m2 step cap1 cap2].
 eapply (across J Q(rn f W)(rn f R)(ren f q)(rn f n)(rn f B)(rn f x)(rn f v)(rn f len)(rn f L)(rn f j)(rn f y)
   (rn f new)c(pi(rn f a)(rn f b))_ mq ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
   (sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m sb)ltac:(lift m mr model_rename) ltac:(lift m sub ArithmeticGuardedSubstitutionSweep.raw_ren)
   after ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros K g Y raw script more my cost r;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticBinaryConstructors.binary_rename in r;repeat rewrite rename_term_comp in r.
 pose (both:=join _ _ _ _ _ m more). pose (fg:=fun l=>g(f l)).
 destruct ref0 as [fm tr P p ca k walk [mp0 fp na da ea] H h cb l history [mh0 fh nb db eb]].
 pose proof(both _ db) as rb;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in rb.
 eapply (collect K Y (rename_parameters fg P)(rename_parameters fg H)(rn fg n)(rn fg D)(rn fg y)(rn fg B)(rn fg a)(rn fg b)
   (rn fg ca)(rn fg av)(rn fg cb)(rn fg bv)raw script _ my ltac:(lift both mp0 conditions_rename) ltac:(lift both mh0 conditions_rename)
   r ltac:(lift both da ArithmeticWorkerBodyLabelledLambda.sorted_rename) rb).
 intros O h1 M last ok info;rewrite ArithmeticDomainSyntax.rename_formula_comp. unfold fg in info;repeat rewrite rename_term_comp in info.
 pose proof(last _ cost)as fee;cbn [rename_formula] in fee;rewrite rename_term_comp in fee.
 pose proof((join _ _ _ _ _ more last) _ fees)as base.
 exact (use O _ M (rn h1 raw)(rn h1 script)(rn (fun l=>h1(g l)) d)(rn (fun l=>h1(g l)) c)
   (join _ _ _ _ _ both last) ok fee base info).
Qed.
End ArithmeticFusedCallerDigitRead.
Print Assumptions ArithmeticFusedCallerDigitRead.across.
Print Assumptions ArithmeticFusedCallerDigitRead.caller_read.
