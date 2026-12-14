(** Keep both formation sorts across the actual single-substitution environment.
    Recover the returned product in the small rank-zero worker before projecting
    its domain and its codomain under the lifted environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping
 ArithmeticTypedModelSyntax ArithmeticGreedyClassifierGrades ArithmeticFusedPathDeclarationRootProduct ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedSelectedResultCaptured ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationProductSource ArithmeticFusedZeroHead ArithmeticSourceBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness
 ArithmeticFusedReturnedFrameChoice ArithmeticFusedReturnedOrigin ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame
 ArithmeticFusedZeroTotality ArithmeticFusedReturnedProduct ArithmeticFusedReturnedApplication ArithmeticFusedObservedReturn ArithmeticFusedZeroReset
 ArithmeticGuardedArgumentWorker ArithmeticGuardedCodomain ArithmeticGuardedArgumentCarriers ArithmeticGuardedArgumentSelection ArithmeticWorkerBodyZeroOutputs
 ArithmeticFusedSelectedResultShiftRead ArithmeticTypedSourceTransfer ArithmeticSingleModelSelection ArithmeticTypedSingleModelLimits ArithmeticTypingShiftCarrier
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedWorkerStep ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticJointEnvironment ArithmeticFusedDataEnvironment ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticFusedWorkerRow
 ArithmeticFusedRankOneBeta ArithmeticFusedZeroObserved ArithmeticFusedZeroSelection ArithmeticTypingContext ArithmeticTypedDestinationCarriers ArithmeticFusedReturnedReset
 ArithmeticTypedSourceSubstitutionExposure ArithmeticTypedSingleSetup ArithmeticTypedSingleOperations ArithmeticTypedLiftSetup ArithmeticFusedBetaReset
 ArithmeticNormalizedFacts ArithmeticStructuralCallBounds ArithmeticFusedBinderAssembly ArithmeticTypedReplacementSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedSelectedGuardedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi := (binary TPi). Local Abbreviation xt := (binary GExtend). Local Abbreviation srt := (unary TSort).
Local Abbreviation typ := ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation val := ArithmeticTypedSourcePackets.nat_value. Local Abbreviation grades := ArithmeticFusedReturnedProduct.grades.
Local Abbreviation comp := ArithmeticTypedSourceProductTyping.components.
Local Abbreviation frame := ArithmeticFusedReturnedOrigin.frame.
Local Abbreviation obs := ArithmeticFusedZeroReset.observation.
Local Abbreviation layout := ArithmeticFusedZeroFrameProvider.layout.
Local Abbreviation replaced := ArithmeticTypedEnvironmentSyntax.replaced.
Local Ltac eqs := repeat first [split|exact tt|assumption|apply eq_reflexivity].

Lemma at_frame G O S w v k C U V c g a i b j L H J (F := layout O S w)
 (W := ArithmeticFusedZeroFrameSyntax.terminal F) (Q := ArithmeticFusedZeroFrameSyntax.destination F)
 (fr : frame G O S w v k C) (ok : derives G (obs W Q J))
 (form : derives G (typ O k C (pi U V) (srt c))) (normal : derives G (nf O k (pi U V)))
 (number : derives G (val O c g)) (parts : derives G (comp O k C U V g a i b j))
 (image : derives G (replaced J Zero (v 12) (v 14) (pi U V) (pi L H))) :
 derives G (grades J (v 12) (v 13) L H a i b j).
Proof.
 pose (ready := ArithmeticFusedReturnedOrigin.models fr).
 pose (supplied := ArithmeticFusedReturnedOrigin.supply fr).
 pose (bound := ArithmeticFusedReturnedOrigin.bounded fr).
 pose (state := ArithmeticFusedReturnedOrigin.current fr).
 pose (out := ArithmeticFusedZeroTotality.total G O S w ready supplied v k C (pi U V) (srt c) bound form
   (ArithmeticFusedZeroInitialFrame.normalized G O S w ready k (pi U V) normal) state).
 pose (small := ArithmeticFusedReturnedApplication.term_result G (ArithmeticFusedZeroFrameSyntax.classes F) W Q J
   (ArithmeticFusedZeroFrameSyntax.width F) Zero k C (v 12) (v 13) (v 14) (pi U V) (srt c) (pi L H)
   ltac:(get ok) ltac:(get ok) ltac:(get ok) ltac:(get ok) image out).
 eapply (ArithmeticFusedObservedReturn.grades G W J Q); [exact ok|].
 exact (ArithmeticFusedReturnedProduct.from_source G O S w v k C U V c g a i b j L H ready supplied bound state form normal number parts small).
Qed.

Theorem in_environment G O K J k C n D cap age e U V c g a i b j L H
 (setup : derives G (ArithmeticFusedReturnedFrameChoice.input O K J k C n D cap age e))
 (form : derives G (typ O k C (pi U V) (srt c))) (normal : derives G (nf O k (pi U V)))
 (number : derives G (val O c g)) (parts : derives G (comp O k C U V g a i b j))
 (image : derives G (replaced J Zero n e (pi U V) (pi L H))) :
 derives G (grades J n D L H a i b j).
Proof.
 eapply (ArithmeticFusedReturnedFrameChoice.choose _ _ _ _ _ _ _ _ _ _ _ _ setup).
 intros G1 f m S w root fr ok; rewrite ArithmeticFusedReturnedProduct.grades_ren.
 pose proof (m _ form) as tf; rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,
    ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in tf.
 pose proof (m _ normal) as nf0; rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0.
 pose proof (m _ image) as rp; rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,!ArithmeticBinaryConstructors.binary_rename in rp.
 unfold val in number.
 exact (at_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr ok tf nf0 ltac:(lift m number fact_rename)
   ltac:(lift m parts ArithmeticTypedSourceProductTyping.components_rename) rp).
Qed.
Local Abbreviation env := ArithmeticJointEnvironment.environment.
Local Abbreviation limit := ArithmeticFusedDataEnvironment.limit.
Local Abbreviation room := ArithmeticFusedRankOneBeta.room.
Local Abbreviation worker N op xs := (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Abbreviation sf J n t a v := (worker J ArithmeticHereditaryProgram.SubstituteForm [Zero;Zero;n;t;a;v]).
Local Abbreviation wf := ArithmeticFusedWorkerRow.wf.
Local Abbreviation src := ArithmeticTypedSingleSetup.source.
Local Abbreviation born := ArithmeticTypedSingleSetup.new_source.
Local Abbreviation dst := ArithmeticTypedSingleSetup.target.

Lemma concrete G O K J n D A arg I U V c g a i b j L H
 (mo : derives G (conditions O)) (mk : derives G (conditions K)) (mj : derives G (conditions J))
 (pay : derives G (room O K J n D A (pi U V) A (srt c) arg))
 (valid : derives G (wf K n D))
 (bound : derives G (Le (xt I arg) (ArithmeticFusedRankOneBeta.maximum_env n arg)))
 (push0 : derives G (worker K ArithmeticHereditaryProgram.Push [Zero;n;arg;xt I arg]))
 (en : derives G (env O K K (limit n D A arg) Zero (Succ n) (xt D A) n D (xt I arg)))
 (form : derives G (typ O (Succ n) (xt D A) (pi U V) (srt c)))
 (normal : derives G (nf O (Succ n) (pi U V))) (number : derives G (val O c g))
 (parts : derives G (comp O (Succ n) (xt D A) U V g a i b j))
 (sub : derives G (sf J n (pi U V) arg (pi L H))) : derives G (grades J n D L H a i b j).
Proof.
 pose (fs := and_left _ _ _ pay); pose (fw := and_left _ _ _ (and_right _ _ _ pay)); pose (fn := and_right _ _ _ (and_right _ _ _ pay)).
 assert (old : derives G (ArithmeticFusedZeroObserved.room O K J (Succ n) (xt D A) n D
   (ArithmeticFusedRankOneBeta.maximum_env n arg) (limit n D A arg))).
 { apply and_intro; [eapply transitive;[|exact fw]|apply and_intro;[eapply transitive;[|exact fs]|eapply transitive;[|exact fn]]];
     unfold ArithmeticFusedRankOneBeta.expense;ArithmeticFusedZeroSelection.pick. }
 pose (before := ArithmeticTypingContext.typing_context G _ _ _ _ (Succ n) (xt D A) (pi U V) (srt c) (normal_model _ _ mo) form).
 assert (identity : derives G (worker J ArithmeticHereditaryProgram.Identity [n;I])).
 { eapply (ArithmeticTypedDestinationCarriers.worker G K J ArithmeticHereditaryProgram.Identity); [exact mk|exact mj|
     eapply transitive;[|exact fs];unfold ArithmeticFusedRankOneBeta.expense;ArithmeticFusedZeroSelection.pick|
     eapply transitive;[|exact fw];unfold ArithmeticFusedRankOneBeta.expense;ArithmeticFusedZeroSelection.pick|
     exact (ArithmeticFusedReturnedReset.identity _ _ _ _ _ mk push0)]. }
 eapply (in_environment G O K J (Succ n) (xt D A) n D (ArithmeticFusedRankOneBeta.maximum_env n arg)
   (limit n D A arg) (xt I arg) U V c g a i b j L H); [|exact form|exact normal|exact number|exact parts|].
 - repeat (apply and_intro;[assumption|]); exact en.
 - exact (ArithmeticTypedSourceSubstitutionExposure.replace G _ _ _ _ Zero n I arg (pi U V) (pi L H)
    (original_model _ _ mj) (worker_model _ _ mj) identity sub).
Qed.

Lemma single G S J n D A arg U V c g a i b j L H
 (ms : derives G (ArithmeticTypedSingleSetup.conditions S)) (mj : derives G (conditions J))
 (pay : derives G (room (born S) (dst S) J n D A (pi U V) A (srt c) arg))
 (ta : derives G (typ (src S) n D arg A)) (init : derives G (ArithmeticFusedBetaReset.result S Zero n D A arg))
 (form : derives G (typ (born S) (Succ n) (xt D A) (pi U V) (srt c)))
 (normal : derives G (nf (born S) (Succ n) (pi U V))) (number : derives G (val (born S) c g))
 (parts : derives G (comp (born S) (Succ n) (xt D A) U V g a i b j))
 (sub : derives G (sf J n (pi U V) arg (pi L H))) : derives G (grades J n D L H a i b j).
Proof.
 pose (O := born S); pose (K := dst S); pose (mh := ArithmeticTypedSingleSetup.models _ _ ms).
 pose (mo := ArithmeticTypedLiftSetup.new_source_model _ _ mh); pose (mk := ArithmeticTypedLiftSetup.new_target_model _ _ mh).
 pose (typed := ArithmeticTypedSingleOperations.target_typing _ _ _ _ _ _ ms ta).
 pose (valid := ArithmeticTypingContext.typing_context G _ _ _ _ n D arg A (normal_model _ _ mk) typed).
 eapply ex_elim; [exact init|].
 match goal with |-derives (?F::?K0) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F); pose (row:=here K0 F) end.
 unfold shift_formula; rewrite ArithmeticFusedReturnedProduct.grades_ren.
 pose proof (m _ pay) as pp; rewrite ArithmeticFusedRankOneBeta.room_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in pp.
 pose proof (m _ form) as ty0; rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ty0.
 pose proof (m _ normal) as norm; rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in norm.
 pose proof (m _ parts) as pts; rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in pts.
 pose proof (m _ sub) as sf0; rewrite ArithmeticHereditaryFacts.fact_rename in sf0;
   cbn [map] in sf0; rewrite !ArithmeticBinaryConstructors.binary_rename in sf0.
 pose proof (m _ valid) as wf0; unfold ArithmeticFusedWorkerRow.wf,ArithmeticNormalizedFacts.fact in wf0; rewrite fact_rename in wf0.
 unfold val in number.
 eapply (concrete _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S J)
   (shift_term n) (shift_term D) (shift_term A) (shift_term arg) (Var 0) (shift_term U) (shift_term V)
   (shift_term c) (shift_term g) (shift_term a) (shift_term i) (shift_term b) (shift_term j) (shift_term L) (shift_term H));
   [lift m mo conditions_rename|lift m mk conditions_rename|lift m mj conditions_rename|exact pp|exact wf0|
    |eapply and_left; do 2 eapply and_right;exact row|do 3 eapply and_right;exact row|
    exact ty0|exact norm|lift m number fact_rename|exact pts|exact sf0].
 unfold ArithmeticFusedRankOneBeta.maximum_env,binary,unary; apply ArithmeticStructuralCallBounds.pair_monotone;
   [apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left;eapply and_right;exact row|apply reflexive]].
Qed.
Local Abbreviation done0 := ArithmeticFusedWorkerStep.completed.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation wit := ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation wm := ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation size := ArithmeticGuardedArgumentSelection.size.
Local Abbreviation funded := ArithmeticGuardedArgumentSelection.funded.
Local Abbreviation argin := ArithmeticGuardedCodomain.input.

Lemma computed G N Q n D A t C a raw script out budget d
 (mn : derives G (conditions N)) (mq : derives G (ArithmeticTypedSourceTransfer.models Q))
 (data : derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) d n t a))
 (sub : wit G Substitute [Zero;a;t;raw]) (rd : derives G (read Q n raw script out))
 (run : derives G (done0 N budget Zero n D A t C a)) : derives G (sf N n t a out).
Proof.
 destruct sub as [W [R [model action]]].
 pose (same := ArithmeticGuardedArgumentWorker.original G N W R d n a t raw mn model data action).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 budget); [|exact run].
 unfold ArithmeticQuantifierBlocks.raise; rewrite ArithmeticHereditaryFacts.fact_rename.
 match goal with |-derives (?F::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G budget F);
   pose (J:=F::K);pose (row:=here K F) end.
 pose (g := fun i=>2+i).
 pose (actual := and_left _ _ _ row).
 pose (eq0 := same J g (Var 1) m actual).
 assert (r : derives J (read (rename_parameters g Q) (rn g n) (Var 1) (rn g script) (rn g out))).
 { pose proof (m _ rd) as rr; rewrite ArithmeticTypedSourcePackets.read_rename in rr.
   eapply ArithmeticFactTransport.transport; [|exact rr]; repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact eq0]. }
 pose (eq1 := ArithmeticFusedSelectedResultShiftRead.identity J (rename_parameters g N) (rename_parameters g Q)
   (rn g n) (Var 1) (rn g script) (rn g out) (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift m mn conditions_rename))
   ltac:(lift m mq ArithmeticTypedSourceTransfer.models_rename) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row)))) r).
 eapply ArithmeticFactTransport.transport; [|exact actual]; eqs.
Qed.

Lemma source_inclusion G S (ms : derives G (ArithmeticTypedSingleSetup.conditions S)) :
 derives G (ArithmeticTypedSourceTransfer.includes (src S) (born S)).
Proof.
 pose (L := ArithmeticTypedSingleSetup.lift_setup S); pose (lifted := ArithmeticTypedSingleSetup.models _ _ ms).
 pose (mt := ArithmeticTypedLiftSetup.source_transport_model _ L lifted).
 apply and_intro; [apply ArithmeticTypedSourceTransfer.joint;exact (ArithmeticTypedLiftSetup.source_model _ L lifted)|apply and_intro];
 [apply ArithmeticTypedSourceTransfer.joint;exact (ArithmeticTypedLiftSetup.new_source_model _ L lifted)|apply and_intro].
 - eapply transitive; [exact (ArithmeticTypedLiftSetup.source_syntax_cover _ L lifted)|].
   eapply transitive; [exact (ArithmeticTypingShiftCarrier.source_target_bound _ _ mt)|exact (ArithmeticTypedLiftSetup.source_output_cover _ L lifted)].
 - eapply transitive; [exact (ArithmeticTypedLiftSetup.source_normal_cover _ L lifted)|].
   eapply transitive; [exact (ArithmeticTypingShiftCarrier.source_auxiliary_bound _ _ mt)|exact (ArithmeticTypedLiftSetup.source_output_normal_cover _ L lifted)].
Qed.

Lemma carry_components G P Q n D U V total ca i cb j (inc : derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (parts : derives G (comp P n D U V total ca i cb j)) : derives G (comp Q n D U V total ca i cb j).
Proof.
 unfold ArithmeticTypedSourceProductTyping.components; repeat first [eapply (ArithmeticTypedSourceTransfer.numeric _ P Q Natural _ inc);get parts|
        eapply (ArithmeticTypedSourceTransfer.numeric _ P Q Maximum _ inc);get parts|
        eapply (ArithmeticTypedSourceTransfer.auxiliary _ P Q ArithmeticNormalizedProgram.Normal _ inc);get parts|
        eapply (ArithmeticTypedSourceTransfer.auxiliary _ P Q ArithmeticNormalizedProgram.Typing _ inc);get parts|apply and_intro].
Qed.

Theorem at_read G P N Q n D A arg code rank U V c g a i b j L H raw script
 (mp : derives G (conditions P)) (mn : derives G (conditions N)) (mq : derives G (ArithmeticTypedSourceTransfer.models Q))
 (pay : derives G (funded N (size P n D A (pi U V) (pi U V) arg c)))
 (packet : derives G (argin P n D A arg code rank (pi U V) c))
 (number : derives G (val P c g)) (parts : derives G (comp P (Succ n) (xt D A) U V g a i b j))
 (sub : wit G Substitute [Zero;arg;pi U V;raw]) (rd : derives G (read Q n raw script (pi L H))) :
 derives G (grades N n D L H a i b j).
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P); [exact mp|].
 intros J f R Z IR IV IT IU IA s m ms; rewrite ArithmeticFusedReturnedProduct.grades_ren.
 pose (Pj := rename_parameters f P); pose (Nj := rename_parameters f N).
 pose (S := ArithmeticTypedSingleModelLimits.instance Pj R Z IR IV IT IU IA s).
 pose proof (m _ pay) as fee; rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticGuardedArgumentSelection.size_ren,
   ArithmeticBinaryConstructors.binary_rename in fee.
 pose (paid := ArithmeticGuardedArgumentSelection.spend J S Nj (rn f n) (rn f D) (rn f A)
    (pi (rn f U) (rn f V)) (pi (rn f U) (rn f V)) (rn f arg) (rn f c)
    ltac:(unfold S;rewrite ArithmeticGuardedArgumentSelection.independent;exact fee)).
 pose proof (m _ packet) as p; rewrite ArithmeticGuardedCodomain.input_ren,ArithmeticBinaryConstructors.binary_rename in p.
 pose (ai := and_left _ _ _ p); pose (ta := and_left _ _ _ ai); pose (ann := and_left _ _ _ (and_right _ _ _ ai)).
 pose (guard := and_left _ _ _ (and_right _ _ _ p)); pose (typed := and_right _ _ _ (and_right _ _ _ p)).
 pose proof (m _ mp) as mP; rewrite conditions_rename in mP. pose proof (m _ mn) as mN; rewrite conditions_rename in mN.
 pose (term0 := pi (rn f U) (rn f V)).
 pose (data := ArithmeticGuardedArgumentCarriers.data_from_source J Pj Nj (rn f n) term0 (rn f arg) mP mN
   ltac:(get paid) ltac:(get paid) ltac:(get paid) (and_right _ _ _ typed) (and_right _ _ _ ta)).
 pose (run := ArithmeticGuardedArgumentWorker.run J S Nj (rn f n) (rn f D) (rn f A) (rn f arg) (rn f code) (rn f rank)
   term0 (srt (rn f c)) ms mN ltac:(get paid) (and_left _ _ _ ann) (and_right _ _ _ ann) (and_left _ _ _ ta) (and_right _ _ _ ta)
   ltac:(get ai) guard (and_left _ _ _ typed) (and_right _ _ _ typed)).
 pose (init := ArithmeticFusedBetaReset.construct_guarded J S Zero (rn f n) (rn f D) (rn f A) (rn f arg) (rn f code) (rn f rank)
   ms (and_left _ _ _ ann) (and_right _ _ _ ann) (and_left _ _ _ ta) (and_right _ _ _ ta) ltac:(get ai) guard (zero _ _)).
 pose proof (m _ rd) as reading; rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in reading.
 pose (raw0 := wm _ _ _ _ _ m sub); cbn [map] in raw0; rewrite ArithmeticBinaryConstructors.binary_rename in raw0.
 pose (op := computed _ _ _ _ _ _ _ _ _ _ _ _ _ _ mN ltac:(lift m mq ArithmeticTypedSourceTransfer.models_rename) data raw0 reading run).
 pose (incl := source_inclusion J S ms).
 pose proof (m _ parts) as formed; rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in formed.
 unfold val in number.
 eapply (single J S Nj (rn f n) (rn f D) (rn f A) (rn f arg) (rn f U) (rn f V) (rn f c) (rn f g)
   (rn f a) (rn f i) (rn f b) (rn f j) (rn f L) (rn f H)); [exact ms|exact mN|get paid|exact (and_left _ _ _ ta)|exact init| | | | |exact op].
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl); exact (and_left _ _ _ typed).
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ incl); exact (and_right _ _ _ typed).
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl); lift m number fact_rename.
 - eapply carry_components; [exact incl|exact formed].
Qed.
Local Abbreviation ranks := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation models := ArithmeticTypedSourceTransfer.models.
Local Abbreviation stamp := ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation guard a i := (Imp (ArithmeticTypedEnvironmentSyntax.lambda a) (Le i Zero)).
Local Abbreviation foot := ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ready := ArithmeticSelectedStampLeaves.ready.
Local Abbreviation obs0 := ArithmeticSelectedStampWitness.obs.

Lemma compare_read G P Q n D A arg code rank U V c g a i b j L H raw script l x h y
 (mp : derives G (conditions P)) (mq : derives G (models Q))
 (packet : derives G (argin P n D A arg code rank (pi U V) c))
 (number : derives G (val P c g)) (parts : derives G (comp P (Succ n) (xt D A) U V g a i b j))
 (sub : wit G Substitute [Zero;arg;pi U V;raw]) (rd : derives G (read Q n raw script (pi L H)))
 (caller : derives G (ranks Q n D L H l x h y)) : derives G (And (Eq x i) (Eq y j)).
Proof.
 pose (w := size P n D A (pi U V) (pi U V) arg c).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R Z T B m _ _ _ _ cfg.
 pose (N := ArithmeticTypedModelSyntax.instance (rn f w) R Z T B).
 pose proof (m _ packet) as pk; rewrite ArithmeticGuardedCodomain.input_ren,ArithmeticBinaryConstructors.binary_rename in pk.
 pose proof (m _ parts) as ps; rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in ps.
 pose proof (m _ rd) as reading; rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in reading.
 pose (raw0 := wm _ _ _ _ _ m sub); cbn [map] in raw0; rewrite ArithmeticBinaryConstructors.binary_rename in raw0.
 unfold val in number.
 assert (fund : derives J (funded N (size (rename_parameters f P) (rn f n) (rn f D) (rn f A) (pi (rn f U) (rn f V))
   (pi (rn f U) (rn f V)) (rn f arg) (rn f c)))).
 { rewrite <-!ArithmeticBinaryConstructors.binary_rename,<-ArithmeticGuardedArgumentSelection.size_ren.
   apply and_intro; [apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply reflexive|apply ArithmeticTypedModelSyntax.normal_cover]]. }
 pose (p := at_read _ _ N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lift m mp conditions_rename) cfg
     ltac:(lift m mq ArithmeticTypedSourceTransfer.models_rename) fund pk ltac:(lift m number fact_rename) ps raw0 reading).
 exact (ArithmeticFusedPathDeclarationRootProduct.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   ltac:(lift m mq ArithmeticTypedSourceTransfer.models_rename) (ArithmeticTypedSourceTransfer.joint _ _ cfg)
   ltac:(lift m caller ArithmeticRankedLookupInterfaces.grades_ren) p).
Qed.

Lemma collect G S P Q n D A arg code rank U V c g a i b j L H l x h y raw script
 (ms : derives G (conditions S)) (mp : derives G (conditions P)) (mq : derives G (conditions Q))
 (na : derives G (nf S n A)) (np : derives G (nf S (Succ n) (pi U V)))
 (ta : derives G (typ Q n D arg A)) (norm : derives G (nf Q n arg))
 (ann : derives G (stamp Q n D A code rank)) (guarded : derives G (guard arg rank))
 (tp : derives G (typ Q (Succ n) (xt D A) (pi U V) (srt c))) (number : derives G (val Q c g))
 (parts : derives G (comp P (Succ n) (xt D A) U V g a i b j))
 (sub : wit G Substitute [Zero;arg;pi U V;raw]) (rd : derives G (read Q n raw script (pi L H)))
 (caller : derives G (ranks Q n D L H l x h y)) : derives G (And (Eq x i) (Eq y j)).
Proof.
 pose (w := ArithmeticFusedZeroSelection.sum [foot S;foot P;foot Q]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R Z T B m _ _ _ _ cfg.
 pose (K := ArithmeticTypedModelSyntax.instance (rn f w) R Z T B).
 assert (incl : forall Y, derives G (conditions Y) -> derives G (Le (foot Y) w) ->
   derives J (ArithmeticTypedSourceTransfer.includes (rename_parameters f Y) K)).
 { intros Y model bound; eapply ArithmeticGreedyClassifierGrades.inclusion; [lift m model conditions_rename|exact cfg|exact (m _ bound)]. }
 pose (is0 := incl S ms ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (ip := incl P mp ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (iq := incl Q mq ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (jj := ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ iq ltac:(lift m ann ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 pose proof (m _ tp) as type0; rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in type0.
 pose proof (m _ np) as norm0; rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in norm0.
 pose proof (m _ guarded) as gd; cbn [rename_formula] in gd; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in gd.
 pose proof (m _ parts) as old; rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in old.
 pose proof (m _ rd) as rd0; rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rd0.
 pose (sub0 := wm _ _ _ _ _ m sub); cbn [map] in sub0; rewrite ArithmeticBinaryConstructors.binary_rename in sub0.
 pose proof (m _ mq) as qj; rewrite conditions_rename in qj.
 unfold val in number.
 eapply (compare_read J K (rename_parameters f Q) (rn f n) (rn f D) (rn f A) (rn f arg) (rn f code) (rn f rank)
   (rn f U) (rn f V) (rn f c) (rn f g) (rn f a) (rn f i) (rn f b) (rn f j) (rn f L) (rn f H) (rn f raw) (rn f script)
   (rn f l) (rn f x) (rn f h) (rn f y) cfg (ArithmeticTypedSourceTransfer.joint _ _ qj)); [| |exact (carry_components _ _ _ _ _ _ _ _ _ _ _ _ ip old)|exact sub0|exact rd0|lift m caller ArithmeticRankedLookupInterfaces.grades_ren].
 - unfold ArithmeticGuardedCodomain.input,ArithmeticSourceBinderOffsets.input,ArithmeticProjectedBinderWeakening.typed,ArithmeticGuardedArgumentWorker.result.
   apply and_intro; [apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]]|apply and_intro;[|apply and_intro]].
   + eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ iq); lift m ta ArithmeticTypedEnvironmentSyntax.typing_rename.
   + eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ iq); lift m norm ArithmeticHereditaryNormalSyntax.normal_rename.
   + exact (and_left _ _ _ jj).
   + eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ is0); lift m na ArithmeticHereditaryNormalSyntax.normal_rename.
   + exact (and_right _ _ _ jj).
   + exact gd.
   + eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ iq); exact type0.
   + eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ is0); exact norm0.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ iq); lift m number fact_rename.
Qed.
(** The original application supplies the raw substitution, its readback and the
    binder's sort.  The source formation can live in a different observer. *)
Lemma from_parts G X n D f a L H o U V P ca i cb j l x h y
 (mx : derives G (ready X)) (mp : derives G (conditions P))
 (inner : derives G (orig X n D f a (pi L H) o)) (shape : derives G (Eq (o 1) (pi U V)))
 (guarded : derives G (guard a (o 3)))
 (parts : derives G (comp P (Succ n) (xt D (o 0)) U V (o 5) ca i cb j))
 (caller : derives G (ranks (obs0 X) n D L H l x h y)) : derives G (And (Eq x i) (Eq y j)).
Proof.
 pose (Q := obs0 X); pose (cfg := and_left _ _ _ mx); pose (source := and_left _ _ _ (and_right _ _ _ inner)).
 assert (tf : derives G (typ Q n D f (pi (o 0) (o 1)))) by get source.
 assert (ta : derives G (typ Q n D a (o 0))) by get source.
 assert (grades0 : derives G (ranks Q n D (o 0) (o 1) (o 2) (o 3) (o 4) (o 5))) by get (and_left _ _ _ inner).
 assert (formed : derives G (typ Q (Succ n) (xt D (o 0)) (pi U V) (srt (o 4)))).
 { assert (t : derives G (typ Q (Succ n) (xt D (o 0)) (o 1) (srt (o 4)))) by get source.
   eapply ArithmeticFactTransport.transport; [|exact t]; eqs. }
 assert (number : derives G (val Q (o 4) (o 5))) by get source.
 assert (sub : wit G Substitute [Zero;a;pi U V;o 6]).
 { exists (syntax_bound Q),(syntax_table Q); split; [exact (original_model _ _ cfg)|].
   assert (t : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;a;o 1;o 6])) by get source.
   eapply ArithmeticFactTransport.transport; [|exact t]; eqs. }
 assert (rd : derives G (read Q n (o 6) (o 7) (pi L H))) by get source.
 assert (nf_a : derives G (nf Q n a)) by exact (and_right _ _ _ (ArithmeticFusedZeroHead.children G Q
   ArithmeticBinaryConstructors.AppNode n f a cfg (and_left _ _ _ (and_left _ _ _ inner)))).
 eapply (ArithmeticFusedPathDeclarationProductSource.normals G Q n D f (o 0) (o 1) _ cfg tf).
 intros J z S m ms ann cod.
 pose proof (m _ shape) as literal; cbn [rename_formula] in literal; rewrite ArithmeticBinaryConstructors.binary_rename in literal.
 assert (nf_pi : derives J (nf S (Succ (rn z n)) (pi (rn z U) (rn z V)))).
 { eapply ArithmeticFactTransport.transport; [|exact cod]; eqs. }
 pose proof (m _ formed) as type0; rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,
   ArithmeticArgumentPruning.unary_rename in type0.
 pose proof (m _ parts) as prices; rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in prices.
 pose proof (m _ guarded) as gd; cbn [rename_formula] in gd; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in gd.
 pose proof (m _ rd) as reading; rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in reading.
 pose (raw := wm _ _ _ _ _ m sub); cbn [map] in raw; rewrite ArithmeticBinaryConstructors.binary_rename in raw.
 unfold val in number.
 eapply (collect J S (rename_parameters z P) (rename_parameters z Q) (rn z n) (rn z D) (rn z (o 0))
   (rn z a) (rn z (o 2)) (rn z (o 3)) (rn z U) (rn z V) (rn z (o 4)) (rn z (o 5))
   (rn z ca) (rn z i) (rn z cb) (rn z j) (rn z L) (rn z H) (rn z l) (rn z x) (rn z h) (rn z y) (rn z (o 6)) (rn z (o 7)));
   [exact ms|lift m mp conditions_rename|lift m cfg conditions_rename|exact ann|exact nf_pi|
    lift m ta ArithmeticTypedEnvironmentSyntax.typing_rename|lift m nf_a ArithmeticHereditaryNormalSyntax.normal_rename|
    lift m (and_left _ _ _ grades0) ArithmeticWorkerBodyLabelledLambda.sorted_rename|exact gd|exact type0|
    lift m number fact_rename|exact prices|exact raw|exact reading|lift m caller ArithmeticRankedLookupInterfaces.grades_ren].
Qed.

Theorem at_call G X n D f a L H o U V Y ca i cb j l x h y
 (mx : derives G (ready X)) (my : derives G (models Y))
 (inner : derives G (orig X n D f a (pi L H) o)) (shape : derives G (Eq (o 1) (pi U V)))
 (guarded : derives G (guard a (o 3)))
 (prior : derives G (ranks Y (Succ n) (xt D (o 0)) U V ca i cb j))
 (caller : derives G (ranks (obs0 X) n D L H l x h y)) : derives G (And (Eq x i) (Eq y j)).
Proof.
 eapply (ArithmeticFusedSelectedResultCaptured.return_components G X n D f a (pi L H) o U V _ mx inner shape).
 intros J z P ca0 i0 cb0 j0 m cfg formed.
 pose proof (m _ prior) as old; rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in old.
 assert (here0 : derives J (ranks P (Succ (rn z n)) (xt (rn z D) (rn z (o 0))) (rn z U) (rn z V) ca0 i0 cb0 j0)).
 { apply and_intro;apply and_intro;get formed. }
 pose (eq0 := ArithmeticFusedPathDeclarationRootProduct.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ArithmeticTypedSourceTransfer.joint _ _ cfg) ltac:(lift m my ArithmeticTypedSourceTransfer.models_rename) here0 old).
 pose proof (m _ guarded) as gd; cbn [rename_formula] in gd; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in gd.
 pose proof (m _ inner) as it; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in it.
 pose proof (m _ shape) as lit; cbn [rename_formula] in lit; rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 pose (cur := from_parts J (ArithmeticSelectedStampWitness.ren z X) (rn z n) (rn z D) (rn z f) (rn z a)
   (rn z L) (rn z H) (fun t=>rn z (o t)) (rn z U) (rn z V) P ca0 i0 cb0 j0 (rn z l) (rn z x) (rn z h) (rn z y)
   ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) cfg it lit gd formed ltac:(lift m caller ArithmeticRankedLookupInterfaces.grades_ren)).
 cbn [rename_formula]; apply and_intro; eapply transitivity; [exact (and_left _ _ _ cur)|exact (and_left _ _ _ eq0)|
    exact (and_right _ _ _ cur)|exact (and_right _ _ _ eq0)].
Qed.

Theorem selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j
 (X := ArithmeticSelectedStampWitness.Settings (ArithmeticFusedSymbolicOffsetRoot.target F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (ArithmeticFusedPathDeclarationAllocation.wide v) v r p q root s D C)
 (point : derives G (ArithmeticFusedSymbolicOffsetEvidence.point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X))
 (outer : derives G (orig X (Succ (s 0)) (s 1) (binary TApp (unary TVar name) a) x T1 parent))
 (inner : derives G (orig X (Succ (s 0)) (s 1) (unary TVar name) a (pi (parent 0) (parent 1)) o))
 (index : derives G (val (obs0 X) name (s 2))) (guarded : derives G (guard a (o 3)))
 (my : derives G (models Y)) (target : derives G (ranks Y (Succ (s 0)) (xt D A) B E ca i cb j)) :
 derives G (And (Eq (parent 3) i) (Eq (parent 5) j)).
Proof.
 assert (old : derives G (ranks (obs0 X) (Succ (s 0)) (s 1)
   (parent 0) (parent 1) (parent 2) (parent 3) (parent 4) (parent 5))) by get (and_left _ _ _ outer).
 eapply (ArithmeticFusedSelectedResultCaptured.at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0
   name a (pi (parent 0) (parent 1)) o Y ca i cb j _ held point shape mx inner index my target).
 intros J f U V P c b m literal cfg components cost.
 pose proof (m _ guarded) as gd; cbn [rename_formula] in gd; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in gd.
 pose proof (m _ inner) as it; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in it.
 exact (at_call J (ArithmeticSelectedStampWitness.ren f X) (Succ (rn f (s 0))) (rn f (s 1))
   (unary TVar (rn f name)) (rn f a) (rn f (parent 0)) (rn f (parent 1)) (fun t=>rn f (o t)) U V P
   c (rn f i) b (rn f j) (rn f (parent 2)) (rn f (parent 3)) (rn f (parent 4)) (rn f (parent 5))
   ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) (ArithmeticTypedSourceTransfer.joint _ _ cfg)
   it literal gd components ltac:(lift m old ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.
End ArithmeticFusedSelectedGuardedProduct.
Print Assumptions ArithmeticFusedSelectedGuardedProduct.in_environment.
Print Assumptions ArithmeticFusedSelectedGuardedProduct.single.
Print Assumptions ArithmeticFusedSelectedGuardedProduct.at_read.
Print Assumptions ArithmeticFusedSelectedGuardedProduct.at_call.
Print Assumptions ArithmeticFusedSelectedGuardedProduct.selected.
