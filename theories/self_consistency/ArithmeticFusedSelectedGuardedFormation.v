(** Transport the original sort of a normal formation across the recorded
    substitution and ReadN. The guarded rank-zero worker supplies typing and
    normality of the raw output, even if the domain has positive grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticProjectedBinderWeakening ArithmeticCapturedBetaEndpoint ArithmeticSourceBinderOffsets ArithmeticGuardedCodomain ArithmeticGuardedArgumentWorker ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentCarriers
 ArithmeticGuardedSubstitutionSort ArithmeticTypedSingleModelLimits ArithmeticSingleModelSelection ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticTypedModelSyntax ArithmeticFusedSelectedResultShiftRead ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticFusedSelectedResultCaptured ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticMaximumFunctionality ArithmeticDiscreteOrder ArithmeticRankStampGrade
 ArithmeticFusedSelectedResultComponents ArithmeticFusedPathDeclarationProductSource ArithmeticNormalizedApplicationOrigin
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration
 ArithmeticFusedZeroHead ArithmeticTypedSourceProductTyping ArithmeticFusedZeroSelection ArithmeticNormalizedProgram ArithmeticRankStampVariableGrade ArithmeticRankedLookupInterfaces
 ArithmeticModelCarrier ArithmeticGreedyClassifierGrades ArithmeticWorkerBodyLabelledLambda ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticDomainSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable.
Module ArithmeticFusedSelectedGuardedFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation wit := ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation sorted := ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation arg := ArithmeticSourceBinderOffsets.input.
Local Abbreviation srt := (unary TSort).
Local Abbreviation xt := (binary GExtend).
Local Abbreviation input := ArithmeticGuardedCodomain.input.
Local Abbreviation size := ArithmeticGuardedArgumentSelection.size.
Local Abbreviation funded := ArithmeticGuardedArgumentSelection.funded.
Local Ltac eqs := repeat first [split|apply eq_reflexivity|exact tt|assumption].

Theorem in_model G P N Q n D A a code grade t level raw script out
 (mp : derives G (conditions P)) (mn : derives G (conditions N)) (mq : derives G (ArithmeticTypedSourceTransfer.models Q))
 (fund : derives G (funded N (size P n D A t t a level)))
 (forms : derives G (input P n D A a code grade t level))
 (sub : wit G Substitute [Zero;a;t;raw])
 (rd : derives G (read Q n raw script out)) : derives G (sorted N n D out level).
Proof.
 destruct sub as [W [R [model action]]].
 eapply (ArithmeticSingleModelSelection.choose_at G P); [exact mp|].
 intros J f T V IR IV IT IU IA s m single.
 pose (Pj := rename_parameters f P); pose (Nj := rename_parameters f N).
 pose (H := ArithmeticTypedSingleModelLimits.instance Pj T V IR IV IT IU IA s).
 pose proof (m _ forms) as I; rewrite ArithmeticGuardedCodomain.input_ren in I.
 pose proof (m _ fund) as fee; rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticGuardedArgumentSelection.size_ren in fee.
 pose (paid := ArithmeticGuardedArgumentSelection.spend J H Nj (rn f n) (rn f D) (rn f A) (rn f t) (rn f t)
   (rn f a) (rn f level) ltac:(unfold H; rewrite ArithmeticGuardedArgumentSelection.independent;exact fee)).
 pose (mP := m _ mp); rewrite conditions_rename in mP.
 pose (mN := m _ mn); rewrite conditions_rename in mN.
 pose (ai := and_left _ _ _ I); pose (tu := and_left _ _ _ ai); pose (ta := and_left _ _ _ (and_right _ _ _ ai)).
 pose (guard := and_left _ _ _ (and_right _ _ _ I)); pose (ty := and_right _ _ _ (and_right _ _ _ I)).
 pose (run := ArithmeticGuardedArgumentWorker.run J H Nj (rn f n) (rn f D) (rn f A) (rn f a)
   (rn f code) (rn f grade) (rn f t) (srt (rn f level)) single mN ltac:(get paid)
   (and_left _ _ _ ta) (and_right _ _ _ ta) (and_left _ _ _ tu) (and_right _ _ _ tu)
   ltac:(get ai) guard (and_left _ _ _ ty) (and_right _ _ _ ty)).
 pose (data := ArithmeticGuardedArgumentCarriers.data_from_source J Pj Nj (rn f n) (rn f t) (rn f a)
   mP mN ltac:(get paid) ltac:(get paid) ltac:(get paid) (and_right _ _ _ ty) (and_right _ _ _ tu)).
 pose (sel := ArithmeticGuardedArgumentWorker.original J Nj (rn f W) (rn f R) (normal_bound Pj)
   (rn f n) (rn f a) (rn f t) (rn f raw) mN ltac:(lift m model model_rename) data ltac:(lift m action fact_rename)).
 pose (raw_ok := ArithmeticGuardedArgumentWorker.observe _ _ _ _ _ _ _ _ _ _ _ sel
   (ArithmeticGuardedSubstitutionSort.determines _ _ _ _ _ mN) run).
 pose (same := ArithmeticFusedSelectedResultShiftRead.identity J Nj (rename_parameters f Q)
   (rn f n) (rn f raw) (rn f script) (rn f out) (ArithmeticTypedSourceTransfer.joint _ _ mN)
   ltac:(lift m mq ArithmeticTypedSourceTransfer.models_rename) (and_right _ _ _ raw_ok)
   ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename)).
 rewrite ArithmeticOuterCodomainVariable.sorted_ren; apply and_intro;
   eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ raw_ok)| |exact (and_right _ _ _ raw_ok)]; eqs.
Qed.

Theorem at_read G P Q n D A a code grade t level raw script out result
 (mp : derives G (conditions P)) (mq : derives G (ArithmeticTypedSourceTransfer.models Q))
 (forms : derives G (input P n D A a code grade t level))
 (sub : wit G Substitute [Zero;a;t;raw]) (rd : derives G (read Q n raw script out))
 (use : forall J f N, mv G J f -> derives J (conditions N) ->
   derives J (sorted N (rn f n) (rn f D) (rn f out) (rn f level)) ->
   derives J (rename_formula f result)) : derives G result.
Proof.
 pose (w := size P n D A t t a level).
 eapply (ArithmeticSourceModelWitnesses.with_model G w result); intros J f R Z T U m _ _ _ _ cfg.
 pose (N := ArithmeticTypedModelSyntax.instance (rn f w) R Z T U).
 eapply (use J f N m cfg).
 eapply (in_model J (rename_parameters f P) N (rename_parameters f Q) (rn f n) (rn f D) (rn f A)
           (rn f a) (rn f code) (rn f grade) (rn f t) (rn f level) (rn f raw) (rn f script) (rn f out)).
 - lift m mp conditions_rename.
 - exact cfg.
 - lift m mq ArithmeticTypedSourceTransfer.models_rename.
 - rewrite <-ArithmeticGuardedArgumentSelection.size_ren; apply and_intro;
     [apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply reflexive|apply ArithmeticTypedModelSyntax.normal_cover]].
 - lift m forms ArithmeticGuardedCodomain.input_ren.
 - exact (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m sub).
 - lift m rd ArithmeticTypedSourcePackets.read_rename.
Qed.
Theorem grade_at_read G P Q n D A a code grade t level i raw script out label j
 (mp : derives G (conditions P)) (mq : derives G (conditions Q))
 (forms : derives G (input P n D A a code grade t level))
 (value : derives G (ArithmeticTypedSourcePackets.nat_value P level i))
 (sub : wit G Substitute [Zero;a;t;raw]) (rd : derives G (read Q n raw script out))
 (observed : derives G (ArithmeticWorkerBodyLabelledLambda.sorted Q n D out label j)) :
 derives G (Eq i j).
Proof.
 pose (budget := size P n D A t t a level); pose (w := Add budget (syntax_bound P)).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R Z T U m _ _ _ _ cfg.
 pose (N := ArithmeticTypedModelSyntax.instance (rn f w) R Z T U).
 pose (Pj := rename_parameters f P); pose (Qj := rename_parameters f Q).
 pose (sm := ArithmeticTypedModelSyntax.syntax_cover J (rn f w)).
 assert (paid : derives J (funded N (size Pj (rn f n) (rn f D) (rn f A) (rn f t) (rn f t) (rn f a) (rn f level)))).
 { unfold Pj; rewrite <-ArithmeticGuardedArgumentSelection.size_ren.
   assert (le : derives J (Le (rn f budget) (rn f w))) by exact (m _ (ArithmeticAdditionCancellation.extend_right G budget (syntax_bound P))).
   apply and_intro; [eapply transitive;[exact le|exact sm]|apply and_intro;[exact le|eapply transitive;[exact le|apply ArithmeticTypedModelSyntax.normal_cover]]]. }
 pose proof (m _ mp) as mj; rewrite conditions_rename in mj.
 pose proof (m _ mq) as qj; rewrite conditions_rename in qj.
 pose (fact0 := in_model J Pj N Qj (rn f n) (rn f D) (rn f A) (rn f a) (rn f code) (rn f grade)
   (rn f t) (rn f level) (rn f raw) (rn f script) (rn f out) mj cfg (ArithmeticTypedSourceTransfer.joint _ _ qj) paid
   ltac:(lift m forms ArithmeticGuardedCodomain.input_ren) (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m sub)
   ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename)).
 cbn [rename_formula]; eapply (ArithmeticGreedyClassifierGrades.agree J N Qj (rn f n) (rn f D)
   (rn f out) (rn f out) (rn f level) (rn f label) (rn f i) (rn f j)); [exact cfg|exact qj|apply eq_reflexivity| |lift m observed ArithmeticWorkerBodyLabelledLambda.sorted_rename].
 apply and_intro; [exact (and_left _ _ _ fact0)|].
 eapply (ArithmeticModelCarrier.original_fact J (syntax_bound Pj) (syntax_bound N) (syntax_table Pj) (syntax_table N) Natural).
 - eapply transitive; [exact (m _ (ArithmeticDigitBounds.extend_left G budget (syntax_bound P)))|exact sm].
 - exact (original_model _ _ mj).
 - exact (original_model _ _ cfg).
 - unfold ArithmeticTypedSourcePackets.nat_value in value; lift m value fact_rename.
Qed.
Local Abbreviation pi := (binary TPi). Local Abbreviation app := (binary TApp).
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation val := ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation stamp := ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation guard a v := (Imp (ArithmeticTypedEnvironmentSyntax.lambda a) (Le v Zero)).
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ready := ArithmeticSelectedStampLeaves.ready.
Local Abbreviation foot := ArithmeticGreedyClassifierGrades.footprint.

Lemma collect G S P Q n D A a c v U b i L label j raw script
 (ms : derives G (conditions S)) (mp : derives G (conditions P)) (mq : derives G (conditions Q))
 (domain : derives G (stamp Q n D A c v)) (argument : derives G (ty Q n D a A))
 (normal_a : derives G (nf Q n a)) (normal_A : derives G (nf S n A)) (normal_U : derives G (nf S (Succ n) U))
 (form : derives G (stamp P (Succ n) (xt D A) U b i))
 (guarded : derives G (guard a v))
 (sub : wit G Substitute [Zero;a;U;raw]) (rd : derives G (read Q n raw script L))
 (caller : derives G (stamp Q n D L label j)) : derives G (Eq i j).
Proof.
 pose (w := ArithmeticFusedZeroSelection.sum [foot S;foot P;foot Q]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R N T B m _ _ _ _ mk.
 pose (K := ArithmeticTypedModelSyntax.instance (rn f w) R N T B).
 assert (include0 : forall Y, derives G (conditions Y) -> derives G (Le (foot Y) w) ->
   derives J (ArithmeticTypedSourceTransfer.includes (rename_parameters f Y) K)).
 { intros Y cfg bound. eapply ArithmeticGreedyClassifierGrades.inclusion;
     [lift m cfg conditions_rename|exact mk|exact (m _ bound)]. }
 pose (fromS := include0 S ms ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (fromP := include0 P mp ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (fromQ := include0 Q mq ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose proof (m _ form) as typed; rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in typed.
 pose (u := ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ fromP typed).
 pose (ann := ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ fromQ
   ltac:(lift m domain ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 assert (data : derives J (input K (rn f n) (rn f D) (rn f A) (rn f a) (rn f c) (rn f v) (rn f U) (rn f b))).
 { unfold input,arg,ArithmeticProjectedBinderWeakening.typed,ArithmeticGuardedArgumentWorker.result.
   apply and_intro; [apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]]|apply and_intro;[|apply and_intro]].
   - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ fromQ);
       lift m argument ArithmeticTypedEnvironmentSyntax.typing_rename.
   - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ fromQ);
       lift m normal_a ArithmeticHereditaryNormalSyntax.normal_rename.
   - exact (and_left _ _ _ ann).
   - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ fromS);
       lift m normal_A ArithmeticHereditaryNormalSyntax.normal_rename.
   - exact (and_right _ _ _ ann).
   - pose proof (m _ guarded) as g; cbn [rename_formula] in g; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in g; exact g.
   - exact (and_left _ _ _ u).
   - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ fromS);
       lift m normal_U ArithmeticHereditaryNormalSyntax.normal_rename. }
 eapply (grade_at_read J K (rename_parameters f Q) (rn f n) (rn f D) (rn f A) (rn f a) (rn f c) (rn f v)
   (rn f U) (rn f b) (rn f i) (rn f raw) (rn f script) (rn f L) (rn f label) (rn f j) mk
   ltac:(lift m mq conditions_rename) data (and_right _ _ _ u)
   (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m sub)
   ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename)
   ltac:(lift m caller ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.

Theorem domain_at_call G X n D f a L H o U V P c i label j
 (mx : derives G (ready X)) (mp : derives G (conditions P))
 (inner : derives G (orig X n D f a (pi L H) o)) (shape : derives G (Eq (o 1) (pi U V)))
 (form : derives G (stamp P (Succ n) (xt D (o 0)) U c i)) (guarded : derives G (guard a (o 3)))
 (caller : derives G (stamp (obs X) n D L label j)) : derives G (Eq i j).
Proof.
 pose (Q := obs X); pose (cfg := and_left _ _ _ mx); pose (src := and_left _ _ _ (and_right _ _ _ inner)).
 assert (tf : derives G (ty Q n D f (pi (o 0) (o 1)))) by get src.
 assert (ta : derives G (ty Q n D a (o 0))) by get src.
 assert (ranks : derives G (ArithmeticRankedLookupInterfaces.grades Q n D (o 0) (o 1) (o 2) (o 3) (o 4) (o 5)))
   by get (and_left _ _ _ inner).
 assert (arg_nf : derives G (nf Q n a)) by exact (and_right _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f a cfg
   (and_left _ _ _ (and_left _ _ _ inner)))).
 eapply (ArithmeticFusedPathDeclarationProductSource.normals G Q n D f (o 0) (o 1) _ cfg tf).
 intros J g S m ms ann cod.
 pose proof (m _ shape) as eq0; cbn [rename_formula] in eq0; rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 assert (pn : derives J (nf S (Succ (rn g n)) (pi (rn g U) (rn g V)))).
 { eapply ArithmeticFactTransport.transport; [|exact cod]; eqs. }
 pose (normal := and_left _ _ _ (ArithmeticTypedSourceProductTyping.normal_children J S _ _ _ ms pn)).
 pose (Xj := ArithmeticSelectedStampWitness.ren g X); pose (oj := fun t => rn g (o t)).
 pose proof (m _ inner) as it; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in it.
 eapply (ArithmeticFusedSelectedResultComponents.application_read J Xj (rn g n) (rn g D) (rn g f) (rn g a)
   (rn g L) (rn g H) oj (rn g U) (rn g V) _ ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) it eq0).
 intros K z raised raw other dl dr more _ sub _ rd _.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more); pose (gz := fun l => z (g l)).
 pose proof (both _ form) as shape1; rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in shape1.
 pose proof (more _ ann) as ann_nf; rewrite ArithmeticHereditaryNormalSyntax.normal_rename in ann_nf; repeat rewrite rename_term_comp in ann_nf.
 pose proof (more _ normal) as cod_nf; rewrite ArithmeticHereditaryNormalSyntax.normal_rename in cod_nf; cbn [rename_term] in cod_nf; repeat rewrite rename_term_comp in cod_nf.
 pose proof (both _ guarded) as gd; cbn [rename_formula] in gd; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in gd.
 repeat rewrite rename_term_comp in sub.
 change (derives K (read (rename_parameters z (rename_parameters g Q)) (rn z (rn g n)) raw dl (rn z (rn g L)))) in rd.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in rd; repeat rewrite rename_term_comp in rd.
 eapply (collect K (rename_parameters z S) (rename_parameters gz P) (rename_parameters gz Q) (rn gz n) (rn gz D)
   (rn gz (o 0)) (rn gz a) (rn gz (o 2)) (rn gz (o 3)) (rn gz U) (rn gz c) (rn gz i) (rn gz L)
   (rn gz label) (rn gz j) raw dl); [lift more ms conditions_rename|lift both mp conditions_rename|
   lift both cfg conditions_rename|lift both (and_left _ _ _ ranks) ArithmeticWorkerBodyLabelledLambda.sorted_rename|
   lift both ta ArithmeticTypedEnvironmentSyntax.typing_rename|lift both arg_nf ArithmeticHereditaryNormalSyntax.normal_rename|
   exact ann_nf|exact cod_nf|exact shape1|exact gd|exact sub|exact rd|lift both caller ArithmeticWorkerBodyLabelledLambda.sorted_rename].
Qed.
Lemma strict_right G a b v (M : derives G (ArithmeticMaximumFunctionality.view a b v))
 (strict : derives G (Le (Succ a) v)) : derives G (Eq v b).
Proof.
 eapply or_elim; [exact (and_right _ _ _ (and_right _ _ _ M))| |apply here].
 apply false_elim; eapply imp_elim; [apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply right_equality; [apply here|apply under;exact strict].
Qed.

Theorem selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j
 (X := ArithmeticSelectedStampWitness.Settings (ArithmeticFusedSymbolicOffsetRoot.target F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (ArithmeticFusedPathDeclarationAllocation.wide v) v r p q root s D C)
 (hit : derives G (ArithmeticFusedSymbolicOffsetEvidence.point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X)) (outer : derives G (orig X (Succ (s 0)) (s 1) (app (unary TVar name) a) x T1 parent))
 (inner : derives G (orig X (Succ (s 0)) (s 1) (unary TVar name) a (pi (parent 0) (parent 1)) o))
 (index : derives G (val (obs X) name (s 2))) (guarded : derives G (guard a (o 3)))
 (my : derives G (ArithmeticTypedSourceTransfer.models Y))
 (target : derives G (ArithmeticRankedLookupInterfaces.grades Y (Succ (s 0)) (xt D A) B E ca i cb j)) :
 derives G (And (Eq (parent 3) i) (Imp (Le (Succ (Succ i)) (o 5)) (Eq (parent 5) j))).
Proof.
 assert (old : derives G (ArithmeticRankedLookupInterfaces.grades (obs X) (Succ (s 0)) (s 1)
   (parent 0) (parent 1) (parent 2) (parent 3) (parent 4) (parent 5))) by get (and_left _ _ _ outer).
 pose (maximum := and_left _ _ _ (ArithmeticFusedSelectedResultCaptured.maxima G Q F T Z v r p q root s D C V0 A B E
   PS R W M0 name a x T1 parent o Y ca i cb j held hit shape mx outer inner index my target)).
 eapply (ArithmeticFusedSelectedResultCaptured.at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0
   name a (pi (parent 0) (parent 1)) o Y ca i cb j _ held hit shape mx inner index my target).
 intros J f U V P c b m literal cfg components cost.
 pose proof (m _ guarded) as safe; cbn [rename_formula] in safe; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in safe.
 pose proof (m _ inner) as step; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in step.
 pose (left := domain_at_call J (ArithmeticSelectedStampWitness.ren f X) (Succ (rn f (s 0))) (rn f (s 1))
   (unary TVar (rn f name)) (rn f a) (rn f (parent 0)) (rn f (parent 1)) (fun t=>rn f (o t)) U V P c (rn f i)
   (rn f (parent 2)) (rn f (parent 3)) ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) cfg step literal
   (and_left _ _ _ components) safe ltac:(lift m (and_left _ _ _ old) ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 cbn [rename_formula]; apply and_intro; [apply symmetry;exact left|apply imp_intro].
 pose proof (m _ maximum) as original; rewrite ArithmeticMaximumFunctionality.view_rename in original.
 eapply transitivity; [apply symmetry;eapply strict_right;[apply under;exact original|]|eapply strict_right;[apply under;exact cost|apply here]].
 eapply left_equality; [apply successor,successor,under;exact left|apply here].
Qed.
End ArithmeticFusedSelectedGuardedFormation.
Print Assumptions ArithmeticFusedSelectedGuardedFormation.at_read.
Print Assumptions ArithmeticFusedSelectedGuardedFormation.grade_at_read.
Print Assumptions ArithmeticFusedSelectedGuardedFormation.domain_at_call.
Print Assumptions ArithmeticFusedSelectedGuardedFormation.selected.
