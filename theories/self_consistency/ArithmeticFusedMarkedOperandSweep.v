(** Align a firing on a reducing operand with the lower call on the
    operand it returns. Both physical substitutions use the earlier digit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticProjectedRawInput ArithmeticFusedHigherSweepWorker ArithmeticFusedHigherReturnValue ArithmeticFusedHigherRankTwoReturn
 ArithmeticFusedHigherReturnCost ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets ArithmeticFusedWorkerStep
 ArithmeticSourceTypedEndpoint ArithmeticFusedOuterReadback ArithmeticTypedSourceTransfer ArithmeticTermTowerBounds
 ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticNormalHistoryConstructors ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile
 ArithmeticCallSyntax ArithmeticParallelPassBounds ArithmeticTypedSourcePackets ArithmeticNeutralClassifierReadback
 ArithmeticFusedMarkedCallee ArithmeticFusedCompactVariableOrigin ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticDevelopedReadbackAgreement
 ArithmeticPairDeductions ArithmeticProjectedBinderWeakening ArithmeticOuterCodomainVariable ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticParallelNormalEndpoint ArithmeticGuardedSubstitutionSweep ArithmeticCallBounds ArithmeticFusedHigherSweepFresh
 ArithmeticFusedHigherSweepSubstitution ArithmeticFusedHigherCalleeHistory ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedMarkedCalleeHistory ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticScopedRenaming ArithmeticClauseRenaming.
Module ArithmeticFusedMarkedOperandSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation one:=(Succ Zero). Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Abbreviation ret:=ArithmeticFusedHigherReturnValue.point. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation xt:=(binary GExtend).

Definition firing p n t x raw z:=And (sub p t x raw)(pass p n raw z).
Lemma firing_ren p n t x raw z f:rename_formula f (firing p n t x raw z)=firing (ren f p)(rn f n)(rn f t)(rn f x)(rn f raw)(rn f z).
Proof. unfold firing;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.contracted_rename,ArithmeticParallelPassObservation.actual_rename;reflexivity. Qed.

Lemma at_return G N p q s n D A t C x y c a b u z v V
 (mn:derives G (conditions N)) (mp:derives G (fr p)) (mq:derives G (fr q)) (ms:derives G (fr s))
 (sx:sc G n x) (nt:derives G (normal N (Succ n)t)) (nc:derives G (normal N (Succ n)C))
 (ny:derives G (normal N n y)) (edge:derives G (pass s n x y))
 (body:derives G (firing p n t x a u)) (class0:derives G (firing q n C x b z))
 (point:derives G (ret N one n D A t C y c v V)):derives G (typed N n D u z c).
Proof.
 pose (rows:=and_left _ _ _ point). pose (types:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rows))).
 pose (eu:=ArithmeticFusedHigherSweepWorker.agree G N p s n t x y a u v mn mp ms sx nt ny edge
   (and_left _ _ _ body)(and_right _ _ _ body)(and_left _ _ _ rows)).
 pose (ez:=ArithmeticFusedHigherSweepWorker.agree G N q s n C x y b z V mn mq ms sx nc ny edge
   (and_left _ _ _ class0)(and_right _ _ _ class0)(and_left _ _ _ (and_right _ _ _ rows))).
 eapply (ArithmeticFusedOuterReadback.typed G N N n D u v z V c);[|exact eu|exact ez|].
 - apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro;apply reflexive]].
 - apply and_intro;[field types|apply and_intro;[field types|exact (and_right _ _ _ point)]].
Qed.

Theorem funded G P N p q s v n D A t C x y ca i c a b u z
 (mp:derives G (conditions P)) (paid:derives G (room N v)) (bs:derives G (Le (syntax_bound P) v)) (bn:derives G (Le (normal_bound P) v))
 (operand:derives G (arg P n D y A ca i)) (low:derives G (Le i one)) (src:derives G (work true P n D A t C c))
 (fp:derives G (fr p)) (fq:derives G (fr q)) (fs:derives G (fr s)) (sx:sc G n x) (edge:derives G (pass s n x y))
 (body:derives G (firing p n t x a u)) (class0:derives G (firing q n C x b z)):derives G (typed N n D u z c).
Proof.
 pose (mn:=and_left _ _ _ paid).
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes P N)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro]];
   eapply transitive;[exact bs|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field paid]|
   exact bn|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field paid]]. }
 pose (up:=fun k w (h:derives G (normal P k w))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [k;w] inc h).
 assert (nt:derives G (normal N (Succ n)t)) by (apply up;field src).
 assert (nc:derives G (normal N (Succ n)C)) by (apply up;field (and_left _ _ _ src)).
 assert (ny:derives G (normal N n y)) by (apply up;field (and_left _ _ _ operand)).
 pose (r:=ArithmeticFusedHigherRankTwoReturn.run G P N n D A y ca i t C c v mp paid bs bn operand low src).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?L) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (ArithmeticFusedHigherReturnCost.output v) F);pose (result:=here L F) end.
 rewrite ArithmeticSourceTypedEndpoint.typed_ren. pose (f:=fun k=>2+k).
 eapply (at_return _ (rename_parameters f N)(ren f p)(ren f q)(ren f s)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)
   (rn f x)(rn f y)(rn f c)(rn f a)(rn f b)(rn f u)(rn f z)(Var 1)(Var 0));
   [lift m mn conditions_rename|lift m fp ArithmeticParallelPassObservation.frame_rename|lift m fq ArithmeticParallelPassObservation.frame_rename|
    lift m fs ArithmeticParallelPassObservation.frame_rename|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)|
    lift m nt ArithmeticHereditaryNormalSyntax.normal_rename|lift m nc ArithmeticHereditaryNormalSyntax.normal_rename|
    lift m ny ArithmeticHereditaryNormalSyntax.normal_rename|lift m edge ArithmeticParallelPassObservation.actual_rename|
    lift m body firing_ren|lift m class0 firing_ren|exact result].
Qed.

Lemma tails G N p q n D u z c U Z k j (mn:derives G (conditions N)) (mp:derives G (fr p)) (mq:derives G (fr q))
 (out:derives G (typed N n D u z c)) (body:derives G (pre (p 0)(p 5) n u U k))
 (class0:derives G (pre (q 0)(q 5) n z Z j)):derives G (typed N n D U Z c).
Proof.
 pose (eu:=ArithmeticParallelNormalEndpoint.from_normal G N p n u U k mn mp (and_left _ _ _ (and_right _ _ _ out)) body).
 pose (ez:=ArithmeticParallelNormalEndpoint.from_normal G N q n z Z j mn mq (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ out))) class0).
 eapply (ArithmeticFusedOuterReadback.typed _ N N);[|exact eu|exact ez|exact out].
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro;apply reflexive]].
Qed.

Lemma single_history G q n a z (edge:derives G (pass q n a z)):
 derives G (ArithmeticNormalHistorySyntax.history (q 0)(q 5)n a z one (ArithmeticNormalHistorySyntax.append (q 0)z Zero a)).
Proof.
 assert (price:derives G (Le one (q 0))).
 { eapply transitive;[|exact (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ edge))].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticPairDeductions.right_bound]. }
 eapply ArithmeticNormalHistoryConstructors.extend;
 [eapply ArithmeticNormalHistoryConstructors.singleton;apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [n;a;z] 2 edge)|exact price|exact edge].
Qed.

Lemma single_pass G q n a z (edge:derives G (pass q n a z)):derives G (pre (q 0)(q 5)n a z one).
Proof. eapply ArithmeticLambdaWorkerProfile.prefix_value;exact (single_history _ _ _ _ _ edge). Qed.

Local Abbreviation reads:=ArithmeticFusedMarkedCalleeHistory.reads.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation receipt P:= (ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.

Lemma read_firing G N p n t x a z Z (mn:derives G (conditions N)) (mp:derives G (fr p))
 (sx:sc G n x) (st:sc G (Succ n)t) (run:derives G (firing p n t x a z)) (nz:derives G (normal N n z))
 (go:reads G n x t z Z):derives G Z.
Proof.
 pose (mr:=and_left _ _ _ mp). pose (raw:=and_left _ _ _ run). pose (edge:=and_right _ _ _ run).
 eapply (ArithmeticFusedSymbolicClassifierAdvance.scope_of G (p 2)(p 1)n t x a Z mr raw sx st).
 intros J f m sa.
 pose (q:=ren f p). pose (nv:=rename_parameters f N).
 pose proof (m _ edge) as at0;rewrite ArithmeticParallelPassObservation.actual_rename in at0.
 eapply (ArithmeticFusedHigherCalleeHistory.observed J nv q (rn f n)(rn f a)(rn f z) one _
   ltac:(lift m mn conditions_rename) ltac:(lift m mp ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename) sa).
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [rn f n;rn f a;rn f z] 1 at0).
 - exact (single_pass _ _ _ _ _ at0).
 - intros K g Y d more my rd.
   pose (fg:=fun j=>g(f j)). pose (all0:=join _ _ _ _ _ m more).
   rewrite !rename_term_comp in rd. rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (ArithmeticFusedMarkedCalleeHistory.read_pair K Y (rn fg (p 2))(rn fg (p 1))(rn fg n)(rn fg x)(rn fg t)
     (rn fg a)d(rn fg z) _ my ltac:(lift all0 mr model_rename) ltac:(lift all0 raw ArithmeticParallelPassViewSyntax.contracted_rename) rd).
   intros H h M last mm received. rewrite ArithmeticDomainSyntax.rename_formula_comp.
   unfold fg in received;repeat rewrite rename_term_comp in received.
   exact (go H _ M _ _ (join _ _ _ _ _ all0 last) mm received).
Qed.

(** Recover the two-step certificate at the normal operand from the firing at
    its earlier value. The caller supplies no raw or read witness at y. *)
Theorem at_normal_operand G N p s n t x y a z Z (mn:derives G (conditions N)) (mp:derives G (fr p)) (ms:derives G (fr s))
 (sx:sc G n x) (sy:sc G n y) (st:sc G (Succ n)t)
 (edge:derives G (pass s n x y)) (ny:derives G (normal N n y)) (nz:derives G (normal N n z))
 (run:derives G (firing p n t x a z)) (go:reads G n y t z Z):derives G Z.
Proof.
 eapply (ArithmeticFusedHigherSweepFresh.choose G n t y Z st sy);intros J f q b w m mq raw digit.
 pose (N1:=rename_parameters f N). pose (p1:=ren f p). pose (s1:=ren f s).
 pose proof (m _ run) as seen;rewrite firing_ren in seen.
 pose (pfr:=ltac:(lift m mp ArithmeticParallelPassObservation.frame_rename):derives J (fr p1)).
 pose (model:=ltac:(lift m mn conditions_rename):derives J (conditions N1)).
 pose (ts:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st).
 pose (eq:=ArithmeticFusedHigherSweepSubstitution.agree J N1 s1 p1 q (p1 2)(p1 1)(q 2)(q 1)(rn f n)(rn f t)(rn f x)(rn f y)
    (rn f a)b(rn f z)w model ltac:(lift m ms ArithmeticParallelPassObservation.frame_rename) pfr mq
    (and_left _ _ _ pfr)(and_left _ _ _ mq) ts (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)
    ltac:(lift m edge ArithmeticParallelPassObservation.actual_rename) ltac:(lift m ny ArithmeticHereditaryNormalSyntax.normal_rename)
    (and_left _ _ _ seen) raw (or_right _ _ _ (and_right _ _ _ seen)) (or_right _ _ _ digit)).
 assert (back:derives J (firing q (rn f n)(rn f t)(rn f y)b(rn f z))).
 { apply and_intro;[exact raw|eapply ArithmeticFactTransport.transport;[|exact digit];repeat first [split|apply eq_reflexivity|apply symmetry;exact eq|exact tt]]. }
 eapply (read_firing J N1 q (rn f n)(rn f t)(rn f y)b(rn f z) _ model mq
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sy) ts back ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)).
 intros K g M u d more mm r;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in r.
 exact (go K _ M u d (join _ _ _ _ _ m more) mm r).
Qed.

Local Abbreviation slot:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation goal:=ArithmeticFusedMarkedCalleeHistory.answer.
Local Abbreviation packet:=ArithmeticFusedMarkedCallee.inputs.
Local Abbreviation decl:=ArithmeticFusedMarkedCalleeHistory.declaration.
Local Abbreviation tn:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation type0:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation number P a i:=(fact (syntax_table P)(Succ (syntax_bound P)) Natural [a;i]).
Local Abbreviation srt:=(unary TSort).

Lemma answer_up G s t Z J f (m:mv G J f) (go:goal G s t Z):goal J (act f s)(rn f t)(rename_formula f Z).
Proof.
 intros K g M x i y j more mm row h;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold act in row,h;unfold ArithmeticCapturedLowerEntry.row in row;repeat rewrite rename_term_comp in row;repeat rewrite rename_term_comp in h.
 eapply go;[exact (join _ _ _ _ _ m more)|exact mm|exact row|exact h].
Qed.

Lemma complete G P N s t x i y j Z (mp:derives G (conditions P)) (mn:derives G (conditions N))
 (before:derives G (packet P s t x i y j)) (after:derives G (typed N (s 0)(s 1)(s 5)(s 6)(s 9)))(go:goal G s t Z):derives G Z.
Proof.
 eapply (ArithmeticDevelopedReadbackAgreement.together G P N Zero Z mp mn).
 intros J f M move mm ip iq _.
 pose (s0:=act f s).
 pose (out:=ArithmeticFusedOuterReadback.typed J (rename_parameters f N) M (rn f (s 0))(rn f (s 1))
   (rn f (s 5))(rn f (s 5))(rn f (s 6))(rn f (s 6))(rn f (s 9)) iq (eq_reflexivity _ _)(eq_reflexivity _ _)
    ltac:(lift move after ArithmeticSourceTypedEndpoint.typed_ren)).
 eapply (go J f M (rn f x)(rn f i)(rn f y)(rn f j) move mm).
 - exact (ArithmeticFusedMarkedCallee.assemble J (rename_parameters f P) M s0 (rn f t)(rn f x)(rn f i)(rn f y)(rn f j)
      ip ltac:(lift move before ArithmeticFusedMarkedCallee.inputs_ren) out).
 - exact (and_left _ _ _ out).
Qed.

Lemma with_pairs G P N Y C s t x i y j Z
 (mp:derives G (conditions P)) (mn:derives G (conditions N)) (my:derives G (conditions Y)) (mc:derives G (conditions C))
 (src:derives G (decl P s t)) (operand:derives G (tn P (s 0)(s 1)(s 2)(s 3)))
 (body:derives G (receipt Y (s 0)(s 2)t(s 5)x i)) (class0:derives G (receipt C (s 0)(s 2)(s 4)(s 6)y j))
 (out:derives G (typed N (s 0)(s 1)(s 5)(s 6)(s 9))) (go:goal G s t Z):derives G Z.
Proof.
 eapply (ArithmeticFusedMarkedCalleeHistory.from_reads G P P Y C s t x i y j Z mp mp my mc src operand body class0).
 intros J f M b k a h m mm input.
 eapply (complete J M (rename_parameters f N)(act f s)(rn f t)b k a h _ mm ltac:(lift m mn conditions_rename) input
   ltac:(lift m out ArithmeticSourceTypedEndpoint.typed_ren) (answer_up _ _ _ _ _ _ m go)).
Qed.

Definition sources G P n D A t C y ca i c j u z (arg0:derives G (arg P n D y A ca i))
 (src:derives G (work true P n D A t C c)) (code:derives G (number P c j)):
 derives G (decl P (slot n D y A C u z ca i c j) t).
Proof.
 unfold decl,ArithmeticRankedLookupInterfaces.grades,ArithmeticWorkerBodyLabelledLambda.sorted,tn.
 unfold slot;cbn [nth]. pose (ann:=and_left _ _ _ (and_right _ _ _ arg0)).
 repeat first [exact code|field src|field (and_left _ _ _ src)|field arg0|field ann|apply and_intro].
Qed.

Definition supply G n y t z:=forall J f,mv G J f->forall Z,reads J (rn f n)(rn f y)(rn f t)(rn f z) Z->derives J Z.

Lemma supply_at G N p s n y t z x a (mn:derives G (conditions N)) (fp:derives G (fr p)) (fs:derives G (fr s))
 (sx:sc G n x) (ny:derives G (normal N n y)) (nt:derives G (normal N (Succ n)t)) (nz:derives G (normal N n z))
 (edge:derives G (pass s n x y)) (run:derives G (firing p n t x a z)):supply G n y t z.
Proof.
 intros J f m Z go.
 pose (N1:=rename_parameters f N). pose (Nok:=ltac:(lift m mn conditions_rename):derives J (conditions N1)).
 eapply (ArithmeticFusedHigherSweepWorker.scoped J N1 (rn f n)(rn f y) Z Nok ltac:(lift m ny ArithmeticHereditaryNormalSyntax.normal_rename)).
 intros K g more sy.
 pose (fg:=fun k=>g(f k)). pose (both:=join _ _ _ _ _ m more). rewrite !rename_term_comp in sy.
 eapply (ArithmeticFusedHigherSweepWorker.scoped K (rename_parameters fg N)(Succ (rn fg n))(rn fg t) _
   ltac:(lift both mn conditions_rename) ltac:(lift both nt ArithmeticHereditaryNormalSyntax.normal_rename)).
 intros H h last st. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (chain:=join _ _ _ _ _ both last). pose (full:=fun k=>h(g(f k))).
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ last sy) as sy1.
 cbn [rename_term] in st;unfold fg in st;repeat rewrite rename_term_comp in st;repeat rewrite rename_term_comp in sy1.
 eapply (at_normal_operand H (rename_parameters full N)(ren full p)(ren full s)(rn full n)(rn full t)(rn full x)(rn full y)(rn full a)(rn full z)
   _ ltac:(lift chain mn conditions_rename) ltac:(lift chain fp ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift chain fs ArithmeticParallelPassObservation.frame_rename) (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ chain sx) sy1 st
   ltac:(lift chain edge ArithmeticParallelPassObservation.actual_rename) ltac:(lift chain ny ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(lift chain nz ArithmeticHereditaryNormalSyntax.normal_rename) ltac:(lift chain run firing_ren)).
 intros L u M raw d final cfg received;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold full in received;repeat rewrite rename_term_comp in received.
 pose (fromJ:=join _ _ _ _ _ (join _ _ _ _ _ more last) final).
 eapply (go L (fun i=>u(h(g i))) M raw d fromJ cfg);repeat rewrite rename_term_comp;exact received.
Qed.

Lemma collect G P N s t Z (mp:derives G (conditions P))(mn:derives G (conditions N))
 (src:derives G (decl P s t)) (arg0:derives G (tn P (s 0)(s 1)(s 2)(s 3)))
 (out:derives G (typed N (s 0)(s 1)(s 5)(s 6)(s 9)))
 (body:reads G (s 0)(s 2)t(s 5) Z->derives G Z) (cod:supply G (s 0)(s 2)(s 4)(s 6))
 (go:goal G s t Z):derives G Z.
Proof.
 apply body;intros J f Y a i m my left.
 eapply (cod J f m _);intros K g C b j more mc right.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun k=>g(f k)). pose (all0:=join _ _ _ _ _ m more).
 pose proof (more _ left) as l0;rewrite ArithmeticNeutralClassifierReadback.pair_ren in l0;
   repeat rewrite rename_term_comp in l0;repeat rewrite rename_term_comp in right.
 eapply (with_pairs K (rename_parameters fg P)(rename_parameters fg N)(rename_parameters g Y) C (act fg s)(rn fg t)
   (rn g a)(rn g i)b j _ ltac:(lift all0 mp conditions_rename) ltac:(lift all0 mn conditions_rename)
   ltac:(lift more my conditions_rename) mc ltac:(lift all0 src ArithmeticFusedMarkedCalleeHistory.declaration_ren)
   ltac:(lift all0 arg0 ArithmeticFusedCompactVariableOrigin.typed_ren) l0 right
   ltac:(lift all0 out ArithmeticSourceTypedEndpoint.typed_ren) (answer_up _ _ _ _ _ _ all0 go)).
Qed.

Theorem row G P N p q s n D A t C x y ca i c j a b u z Z
 (v:term) (mp:derives G (conditions P)) (paid:derives G (room N v))
 (bs:derives G (Le (syntax_bound P) v)) (bn:derives G (Le (normal_bound P) v))
 (arg0:derives G (arg P n D y A ca i)) (low:derives G (Le i one))
 (src:derives G (work true P n D A t C c)) (code:derives G (number P c j))
 (fp:derives G (fr p)) (fq:derives G (fr q)) (fs:derives G (fr s))
 (sx:sc G n x) (edge:derives G (pass s n x y))
 (body:derives G (firing p n t x a u)) (class0:derives G (firing q n C x b z))
 (go:goal G (slot n D y A C u z ca i c j) t Z):derives G Z.
Proof.
 pose (mn:=and_left _ _ _ paid).
 pose (out:=funded G P N p q s v n D A t C x y ca i c a b u z mp paid bs bn arg0 low src fp fq fs sx edge body class0).
 pose (nu:=and_left _ _ _ (and_right _ _ _ out)). pose (nz:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ out))).
 pose (old:=sources _ _ _ _ _ _ _ _ _ _ _ _ u z arg0 src code).
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes P N)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro]];
   eapply transitive;[exact bs|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field paid]|
   exact bn|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field paid]]. }
 pose (up:=fun n0 t0 (h:derives G (normal P n0 t0))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [n0;t0] inc h).
 pose (ny:=up n y (and_right _ _ _ (and_left _ _ _ arg0))).
 pose (B:=supply_at G N p s n y t u x a mn fp fs sx ny (up _ _ ltac:(field src)) nu edge body).
 pose (K:=supply_at G N q s n y C z x b mn fq fs sx ny (up _ _ ltac:(field (and_left _ _ _ src))) nz edge class0).
 eapply (collect G P N (slot n D y A C u z ca i c j) t Z mp mn old (and_left _ _ _ arg0) out);[|exact K|exact go].
 intro use;eapply (B G (fun i=>i));[intros X h;rewrite ArithmeticScopedRenaming.identity;exact h|].
 repeat rewrite ArithmeticClauseRenaming.term_identity;exact use.
Qed.
End ArithmeticFusedMarkedOperandSweep.
Print Assumptions ArithmeticFusedMarkedOperandSweep.funded.
Print Assumptions ArithmeticFusedMarkedOperandSweep.at_normal_operand.
Print Assumptions ArithmeticFusedMarkedOperandSweep.row.
