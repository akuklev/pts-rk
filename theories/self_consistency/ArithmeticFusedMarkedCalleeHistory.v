(** Reconstruct ordinary substitution and readback from the very digit
    selected in a callee history. The two histories may have different
    clocks and lie in different tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticDiscreteOrder ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram
 ArithmeticCallSyntax ArithmeticAuxiliaryScope ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile
 ArithmeticFusedHigherCalleeHistory ArithmeticFusedSymbolicClassifierAdvance ArithmeticProjectedRawInput
 ArithmeticTypedSourcePackets ArithmeticGuardedSubstitutionSweep ArithmeticFusedPathDeclarationSquareRows
 ArithmeticGuardedArgumentEndpoint ArithmeticNormalizedProgram ArithmeticCapturedBetaEndpoint
 ArithmeticFusedMarkedCallee ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticNeutralClassifierReadback ArithmeticGreedyClassifierGrades ArithmeticTypedModelSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticModelCarrier ArithmeticFusedZeroSelection ArithmeticGuardedCapturedAlignment
 ArithmeticTypedSourceProductTyping ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedSelectedProductFrame
 ArithmeticCapturedLiteralEntry ArithmeticSelectedStampWitness ArithmeticFusedCompactVariableOrigin
 ArithmeticTypedProductGrades ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticParallelPassBounds ArithmeticTypedSourcePackets ArithmeticTypingNormality ArithmeticFusedSymbolicDeclarationRead
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticFactTransport
 ArithmeticFusedHigherSweepWorker ArithmeticCapturedDependentApplication ArithmeticSuccessorDeductions.
Module ArithmeticFusedMarkedCalleeHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join := ArithmeticSourceStageSelection.compose.
Local Abbreviation fr := ArithmeticParallelPassObservation.frame.
Local Abbreviation ren := ArithmeticParallelPassObservation.ren.
Local Abbreviation next := ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation sc := ArithmeticProjectedRawInput.scoped.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation pair := ArithmeticFusedMarkedCallee.inputs.
Local Abbreviation receipt Q := (ArithmeticNeutralClassifierReadback.pair (syntax_bound Q) (syntax_table Q) (normal_bound Q) (normal_table Q)).
Local Abbreviation scope_up := ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation inc := ArithmeticTypedSourceTransfer.includes.
Local Abbreviation width := ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation sum := ArithmeticFusedZeroSelection.sum.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation xt := (binary GExtend).
Local Abbreviation srt := (unary TSort).

Lemma read_pair G Q W R n a t x d v Z (mq:derives G (conditions Q)) (mr:derives G (model W R (Succ W)))
 (op:derives G (fact R (Succ W) Substitute [Zero;a;t;x])) (rd:derives G (read Q n x d v))
 (go:forall J f M, mv G J f -> derives J (conditions M) ->
   derives J (receipt M (rn f n) (rn f a) (rn f t) (rn f v) (rn f x) (rn f d)) -> derives J (rename_formula f Z)): derives G Z.
Proof.
 pose (w := Add W (width Q)).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f V N T A m _ _ _ _ big.
 pose (M := ArithmeticTypedModelSyntax.instance (rn f w) V N T A).
 pose (i := ArithmeticGreedyClassifierGrades.inclusion J (rename_parameters f Q) (rn f w) V N T A
   ltac:(lift m mq conditions_rename) big (ArithmeticDigitBounds.extend_left J _ _)).
 apply (go J f M m big); apply and_intro.
 - eapply (ArithmeticModelCarrier.original_fact J (rn f W) (syntax_bound M) (rn f R) (syntax_table M)).
   + eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover].
   + lift m mr model_rename.
   + exact (original_model _ _ big).
   + lift m op fact_rename.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ i); lift m rd ArithmeticTypedSourcePackets.read_rename.
Qed.

Definition reads G n a t v Z := forall J f M x d, mv G J f -> derives J (conditions M) ->
 derives J (receipt M (rn f n) (rn f a) (rn f t) (rn f v) x d) -> derives J (rename_formula f Z).
Lemma selected G Q q n a t v l r Z (mq:derives G (conditions Q)) (fq:derives G (fr q))
 (normal:derives G (nf Q n v)) (sa:sc G n a) (st:sc G (Succ n) t)
 (history:derives G (next q n t a l r v)) (go:reads G n a t v Z): derives G Z.
Proof.
 eapply ex_elim; [exact history|].
 match goal with |-derives (?F::?L) _ => pose (J:=F::L); pose (m:=ArithmeticSourceModelWitnesses.under_binder G F); pose (h:=here L F) end.
 pose (run := and_right _ _ _ h). pose (qr := ren S q).
 pose (raw := and_left _ _ _ (and_right _ _ _ run)).
 pose (trace := and_right _ _ _ (and_right _ _ _ run)).
 pose (frame := ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename) : derives J (fr qr)).
 pose (mr := and_left _ _ _ frame).
 eapply (ArithmeticFusedSymbolicClassifierAdvance.scope_of J (qr 2) (qr 1) (rn S n) (rn S t) (rn S a) (Var 0)
   _ mr raw (scope_up _ _ _ _ _ m sa) (scope_up _ _ _ _ _ m st)).
 intros K f more scoped.
 pose (p := ren f qr). pose (N := rename_parameters f (rename_parameters S Q)).
 pose proof (m _ normal) as nv; rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nv.
 pose proof (m _ mq) as mm; rewrite conditions_rename in mm.
 eapply (ArithmeticFusedHigherCalleeHistory.observed K N p (rn f (rn S n)) (rn f (Var 0)) (rn f (rn S v)) (rn f (rn S r)) _).
 - lift more mm conditions_rename.
 - lift more frame ArithmeticParallelPassObservation.frame_rename.
 - lift more nv ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact scoped.
 - exact (more _ (and_left _ _ _ h)).
 - lift more trace ArithmeticLambdaWorkerProfile.prefix_rename.
 - intros L g M d last ok rd.
   pose proof (more _ raw) as r0; rewrite ArithmeticParallelPassViewSyntax.contracted_rename in r0.
   pose proof (last _ r0) as r1; rewrite ArithmeticParallelPassViewSyntax.contracted_rename in r1.
   pose proof (more _ mr) as m0; rewrite model_rename in m0.
   eapply (read_pair L M (rn g (rn f (qr 2))) (rn g (rn f (qr 1))) _ _ _ _ _ _ _ ok
     ltac:(lift last m0 model_rename) r1 rd).
   intros C z Y end0 cfg paired. unfold shift_formula; repeat rewrite ArithmeticDomainSyntax.rename_formula_comp.
   unfold ren,shift_term in paired; repeat rewrite rename_term_comp in paired.
   exact (go C _ Y _ _ (join _ _ _ _ _ (join _ _ _ _ _ (join _ _ _ _ _ m more) last) end0) cfg paired).
Qed.
Local Abbreviation act := ArithmeticParallelPassBounds.acted.
Local Abbreviation room := ArithmeticFusedSymbolicDeclarationRead.room.
Local Abbreviation grades := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation val := ArithmeticTypedSourcePackets.nat_value.

Definition declaration P (s:nat->term) body := And (grades P (s 0) (s 1) (s 3) (s 4) (s 7) (s 8) (s 9) (s 10))
 (typed P (Succ (s 0)) (xt (s 1) (s 3)) body (s 4)).
Lemma declaration_ren P s body f : rename_formula f (declaration P s body) =
 declaration (rename_parameters f P) (act f s) (rn f body).
Proof. unfold declaration; cbn [rename_formula]; rewrite ArithmeticRankedLookupInterfaces.grades_ren,
 ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename; reflexivity. Qed.

Lemma classifier_normal G P M n D t A (mp:derives G (conditions P)) (mm:derives G (conditions M))
 (bs:derives G (Le (room P) (syntax_bound M))) (bn:derives G (Le (room P) (normal_bound M)))
 (ht:derives G (ty P n D t A)): derives G (nf M n A).
Proof.
 eapply (ArithmeticTypingNormality.type_normal G (normal_bound P) (syntax_bound P) (syntax_bound M)
 (normal_bound M) (syntax_table P) (syntax_table M) (normal_table P) (normal_table M) n D t A);
 [eapply transitive;[|exact bs]|eapply transitive;[|exact bn]|exact (original_model _ _ mp)|
 exact (original_model _ _ mm)|exact (normal_model _ _ mp)|exact (normal_model _ _ mm)|exact ht];
 unfold room;ArithmeticFusedZeroSelection.pick.
Qed.

Definition prepared G s t Z := forall J f M x h y j, mv G J f -> derives J (conditions M) ->
 derives J (pair M (act f s) (rn f t) x h y j) -> derives J (rename_formula f Z).

Local Ltac member budget := unfold budget;ArithmeticFusedZeroSelection.pick.

Theorem from_reads G P K Y C s t x h y j Z
 (mp:derives G (conditions P)) (mk:derives G (conditions K)) (my:derives G (conditions Y)) (mc:derives G (conditions C))
 (source:derives G (declaration P s t)) (operand:derives G (typed K (s 0) (s 1) (s 2) (s 3)))
 (subject:derives G (receipt Y (s 0) (s 2) t (s 5) x h)) (classifier:derives G (receipt C (s 0) (s 2) (s 4) (s 6) y j))
 (go:prepared G s t Z): derives G Z.
Proof.
 pose (w:=sum [width P;width K;width Y;width C;room P;room K]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R N T A m _ _ _ _ cfg.
 pose (M:=ArithmeticTypedModelSyntax.instance (rn f w) R N T A).
 assert (include0:forall Q, derives G (conditions Q) -> derives G (Le (width Q) w) -> derives J (inc (rename_parameters f Q) M)).
 { intros Q mq bound; apply ArithmeticGreedyClassifierGrades.inclusion; [lift m mq conditions_rename|exact cfg|exact (m _ bound)]. }
 pose (ip:=include0 P mp ltac:(member w)). pose (ik:=include0 K mk ltac:(member w)).
 pose (iy:=include0 Y my ltac:(member w)). pose (ic:=include0 C mc ltac:(member w)).
 pose proof (m _ source) as old; rewrite declaration_ren in old.
 pose proof (m _ operand) as u; rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in u.
 pose (c := and_left _ _ _ old). pose (b := and_right _ _ _ old).
 pose (ranks := ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ ip c).
 pose (arg0 := ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ ik u).
 pose (term0 := ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ ip b).
 assert (cn:forall Q n D t0 B,derives G (conditions Q) -> derives G (Le (room Q) w) ->
   derives J (ty (rename_parameters f Q) n D t0 B) -> derives J (nf M n B)).
 { intros Q n D t0 B mq large ty0.
   pose proof (m _ large) as bound; cbn [rename_formula] in bound; rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in bound.
   eapply classifier_normal; [lift m mq conditions_rename|exact cfg|eapply transitive;[exact bound|apply ArithmeticTypedModelSyntax.syntax_cover]|
    eapply transitive;[exact bound|apply ArithmeticTypedModelSyntax.normal_cover]|exact ty0]. }
 pose (ann := cn _ _ _ _ _ mk ltac:(member w) (and_left _ _ _ u)).
 pose (cod := cn _ _ _ _ _ mp ltac:(member w) (and_left _ _ _ b)).
 pose (lt0 := and_left _ _ _ ranks). pose (rt0 := and_right _ _ _ ranks).
 apply (go J f M (rn f x) (rn f h) (rn f y) (rn f j) m cfg).
 unfold pair; apply and_intro;[apply and_intro;[exact arg0|apply and_intro;[apply and_intro;[field lt0|exact ann]|field lt0]]|].
 apply and_intro;[exact term0|apply and_intro;[apply and_intro;[field rt0|exact cod]|apply and_intro;[field rt0|]]].
 apply and_intro; [apply (ArithmeticFusedMarkedCallee.pair_up _ _ _ _ _ _ _ _ _ iy);lift m subject ArithmeticNeutralClassifierReadback.pair_ren|
   apply (ArithmeticFusedMarkedCallee.pair_up _ _ _ _ _ _ _ _ _ ic);lift m classifier ArithmeticNeutralClassifierReadback.pair_ren].
Qed.

Lemma prepared_up G J f s t Z (m:mv G J f) (go:prepared G s t Z):
 prepared J (act f s) (rn f t) (rename_formula f Z).
Proof.
 intros K g M x h y j more cfg p. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold pair,act in p; repeat rewrite rename_term_comp in p.
 exact (go K _ M x h y j (join _ _ _ _ _ m more) cfg p).
Qed.

Lemma at_scopes G P K Y C q r s t d1 k1 d2 k2 Z
 (mp:derives G (conditions P)) (mk:derives G (conditions K)) (my:derives G (conditions Y)) (mc:derives G (conditions C))
 (source:derives G (declaration P s t)) (operand:derives G (typed K (s 0) (s 1) (s 2) (s 3)))
 (fq:derives G (fr q)) (fr0:derives G (fr r))
 (na:derives G (nf Y (s 0) (s 5))) (nb:derives G (nf C (s 0) (s 6)))
 (sa:sc G (s 0) (s 2)) (st:sc G (Succ (s 0)) t) (sb:sc G (Succ (s 0)) (s 4))
 (a:derives G (next q (s 0) t (s 2) d1 k1 (s 5)))
 (b:derives G (next r (s 0) (s 4) (s 2) d2 k2 (s 6))) (go:prepared G s t Z): derives G Z.
Proof.
 eapply (selected _ _ _ _ _ _ _ _ _ _ my fq na sa st a); intros J f A x h m ma subject.
 eapply (selected J (rename_parameters f C) (ren f r) (rn f (s 0)) (rn f (s 2)) (rn f (s 4)) (rn f (s 6))
   (rn f d2) (rn f k2) _ ltac:(lift m mc conditions_rename) ltac:(lift m fr0 ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift m nb ArithmeticHereditaryNormalSyntax.normal_rename) (scope_up _ _ _ _ _ m sa) (scope_up _ _ _ _ _ m sb)
   ltac:(lift m b ArithmeticTypedSourceParallelContractum.next_rename)).
 intros L g B y j more mb classifier; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (all0:=join _ _ _ _ _ m more). pose (fg:=fun i=>g(f i)).
 pose proof (more _ subject) as aa; rewrite ArithmeticNeutralClassifierReadback.pair_ren in aa;
   repeat rewrite rename_term_comp in aa.
 repeat rewrite rename_term_comp in classifier.
 eapply (from_reads L (rename_parameters fg P) (rename_parameters fg K) (rename_parameters g A) B
           (act fg s) (rn fg t) (rn g x) (rn g h) y j).
 - lift all0 mp conditions_rename.
 - lift all0 mk conditions_rename.
 - lift more ma conditions_rename.
 - exact mb.
 - lift all0 source declaration_ren.
 - lift all0 operand ArithmeticFusedCompactVariableOrigin.typed_ren.
 - exact aa.
 - exact classifier.
 - exact (prepared_up _ _ _ _ _ _ all0 go).
Qed.

Theorem histories G P K Y C q r s t d1 k1 d2 k2 Z
 (mp:derives G (conditions P)) (mk:derives G (conditions K)) (my:derives G (conditions Y)) (mc:derives G (conditions C))
 (source:derives G (declaration P s t)) (operand:derives G (typed K (s 0) (s 1) (s 2) (s 3)))
 (fq:derives G (fr q)) (fr0:derives G (fr r))
 (na:derives G (nf Y (s 0) (s 5))) (nb:derives G (nf C (s 0) (s 6)))
 (a:derives G (next q (s 0) t (s 2) d1 k1 (s 5)))
 (b:derives G (next r (s 0) (s 4) (s 2) d2 k2 (s 6))) (go:prepared G s t Z): derives G Z.
Proof.
 pose (w:=sum [syntax_bound P;syntax_bound K;invoke Scope [s 0;s 2];invoke Scope [Succ (s 0);t];invoke Scope [Succ (s 0);s 4]]).
 eapply (ArithmeticProjectedRawInput.fresh G w); intros J f R m mr.
 assert (scoped:forall Q n D u B, derives G (conditions Q) -> derives G (Le (syntax_bound Q) w) ->
   derives G (Le (invoke Scope [n;u]) w) -> derives G (ty Q n D u B) -> sc J (rn f n) (rn f u)).
 { intros Q n D u B mq bs hd ht. exists (rn f w),R; split; [exact mr|].
   pose proof (m _ mq) as cfg; rewrite conditions_rename in cfg.
   pose proof (m _ hd) as hh; cbn [rename_formula] in hh; rewrite ArithmeticCallSyntax.invoke_rename in hh.
   eapply (ArithmeticAuxiliaryScope.typing_scope J (normal_bound (rename_parameters f Q)) _ _ _ _ _
      (rn f n) (rn f D) (rn f u) (rn f B)); [exact (m _ bs)|exact (original_model _ _ cfg)|exact mr|
     exact (normal_model _ _ cfg)|lift m ht ArithmeticTypedEnvironmentSyntax.typing_rename|exact hh]. }
 pose (body:=and_right _ _ _ source). pose (ranks:=and_left _ _ _ source).
 eapply (at_scopes J (rename_parameters f P) (rename_parameters f K) (rename_parameters f Y) (rename_parameters f C)
          (ren f q) (ren f r) (act f s) (rn f t) (rn f d1) (rn f k1) (rn f d2) (rn f k2)).
 - lift m mp conditions_rename.
 - lift m mk conditions_rename.
 - lift m my conditions_rename.
 - lift m mc conditions_rename.
 - lift m source declaration_ren.
 - lift m operand ArithmeticFusedCompactVariableOrigin.typed_ren.
 - lift m fq ArithmeticParallelPassObservation.frame_rename.
 - lift m fr0 ArithmeticParallelPassObservation.frame_rename.
 - lift m na ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift m nb ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact (scoped K (s 0) (s 1) (s 2) (s 3) mk ltac:(member w) ltac:(member w) (and_left _ _ _ operand)).
 - exact (scoped P (Succ (s 0)) (xt (s 1) (s 3)) t (s 4) mp ltac:(member w) ltac:(member w) (and_left _ _ _ body)).
 - exact (scoped P (Succ (s 0)) (xt (s 1) (s 3)) (s 4) (srt (s 9)) mp ltac:(member w) ltac:(member w) (and_left _ _ _ (and_right _ _ _ ranks))).
 - lift m a ArithmeticTypedSourceParallelContractum.next_rename.
 - lift m b ArithmeticTypedSourceParallelContractum.next_rename.
 - exact (prepared_up _ _ _ _ _ _ m go).
Qed.

Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation marked := ArithmeticFusedSelectedProductFrame.functional.
Local Abbreviation slots := ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation row := ArithmeticCapturedLowerEntry.row.
Local Abbreviation lam := ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation one := (Succ Zero).

Definition answer G (s:nat->term) t Z := forall J f M x h y j, mv G J f -> derives J (conditions M) ->
 derives J (row M (act f s) (rn f t) x h y j) -> derives J (ty M (rn f (s 0)) (rn f (s 1)) (rn f (s 5)) (rn f (s 6))) ->
 derives J (rename_formula f Z).

Definition consume G s t Z (safe:derives G (Imp (lam (s 2)) (Le (s 8) one))) (go:answer G s t Z): prepared G s t Z.
Proof.
 intros J f P x h y j m mp input.
 pose proof (m _ safe) as guard; cbn [rename_formula] in guard; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in guard.
 eapply (ArithmeticFusedMarkedCallee.safe J P (act f s) (rn f t) x h y j _ mp input guard).
 intros K g M more mm incl call typed0. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold row,act in call; repeat rewrite rename_term_comp in call.
 unfold act in typed0; repeat rewrite rename_term_comp in typed0.
 exact (go K _ M _ _ _ _ (join _ _ _ _ _ m more) mm call typed0).
Qed.

(** The operand of the new call is [a]. The body [t], range [B] and
    grades [i,j] belong to the same signed abstraction. *)
Theorem at_mark G X table n D u T l v A t B ca i cb j g al bl height
 K Y C q r a result classifier d1 k1 d2 k2 Z
 (s:=slots n D a A B result classifier ca i cb j)
 (mp:derives G (conditions (obs X))) (mk:derives G (conditions K)) (my:derives G (conditions Y)) (mc:derives G (conditions C))
 (origin:derives G (marked X table n D u T l v A t B ca i cb j g al bl height))
 (operand:derives G (typed K n D a A))
 (fq:derives G (fr q)) (fr0:derives G (fr r))
 (na:derives G (nf Y n result)) (nb:derives G (nf C n classifier))
 (body_run:derives G (next q n t a d1 k1 result))
 (type_run:derives G (next r n B a d2 k2 classifier))
 (go:prepared G s t Z): derives G Z.
Proof.
 pose (tail:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ origin))).
 assert (source:derives G (declaration (obs X) s t)).
 { unfold declaration; apply and_intro;[field tail|apply and_intro;field tail]. }
 exact (histories G (obs X) K Y C q r s t d1 k1 d2 k2 Z mp mk my mc source operand fq fr0 na nb body_run type_run go).
Qed.

Theorem rank_two G X table n D u T l v A t B ca i cb j g al bl height
 K Y C q r a result classifier d1 k1 d2 k2 Z
 (s:=slots n D a A B result classifier ca i cb j)
 (mp:derives G (conditions (obs X))) (mk:derives G (conditions K)) (my:derives G (conditions Y)) (mc:derives G (conditions C))
 (origin:derives G (marked X table n D u T l v A t B ca i cb j g al bl height))
 (operand:derives G (typed K n D a A))
 (fq:derives G (fr q)) (fr0:derives G (fr r))
 (na:derives G (nf Y n result)) (nb:derives G (nf C n classifier))
 (body_run:derives G (next q n t a d1 k1 result))
 (type_run:derives G (next r n B a d2 k2 classifier))
 (small:derives G (Le v (Succ one))) (go:answer G s t Z): derives G Z.
Proof.
 eapply (at_mark G X table n D u T l v A t B ca i cb j g al bl height K Y C q r a result classifier d1 k1 d2 k2 Z
   mp mk my mc origin operand fq fr0 na nb body_run type_run).
 apply consume; [apply imp_intro,under|exact go].
 pose (bounds:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ origin))))).
 apply ArithmeticDiscreteOrder.reflects; eapply transitive; [exact (and_left _ _ _ bounds)|exact small].
Qed.
End ArithmeticFusedMarkedCalleeHistory.
Print Assumptions ArithmeticFusedMarkedCalleeHistory.selected.
Print Assumptions ArithmeticFusedMarkedCalleeHistory.histories.
Print Assumptions ArithmeticFusedMarkedCalleeHistory.at_mark.
Print Assumptions ArithmeticFusedMarkedCalleeHistory.rank_two.
