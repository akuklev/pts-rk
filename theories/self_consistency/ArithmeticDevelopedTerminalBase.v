(** A neutral replacement preserves a normal classifier. The fixed pass table
    can therefore replay it for the entire paid interval. At grade zero the
    original typing rules force the replacement to be neutral. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticSourceBinderOffsets
 ArithmeticSourceLambdaGrades ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroHead ArithmeticFusedRetainedCalleeFormation
 ArithmeticFusedCompactVariableOrigin ArithmeticDevelopedDomainGradeCases ArithmeticDevelopedNeutralClassifierRead
 ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds ArithmeticProjectedNormalSweeps
 ArithmeticTermTowerBounds ArithmeticDevelopedCompactPackage ArithmeticDevelopedProjectedHistory ArithmeticDevelopedJoinedWindowRead
 ArithmeticTypedSourceParallelContractum ArithmeticLambdaWorkerProfile ArithmeticParallelNormalEndpoint ArithmeticPositiveBinderSplit
 ArithmeticDevelopedTerminalRow.
Module ArithmeticDevelopedTerminalBase.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticDevelopedTerminalRow.ArithmeticDevelopedTerminalRow
 EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation rm := rename_parameters.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation fund := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation ready := ArithmeticParallelPassBounds.ready.
Local Abbreviation normal := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation shape := ArithmeticTypedEnvironmentSyntax.lambda.
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma positive G M n D z A ca i (model : derives G (conditions M))
 (input : derives G (ArithmeticSourceBinderOffsets.input M n D z A ca i))
 L body (lit : derives G (Eq z (binary TLam L body))) : derives G (Le (Succ Zero) i).
Proof.
 eapply (ArithmeticSourceLambdaGrades.supply G M n D z A ca i L body _ model input lit).
 intros J f X S C a lo b hi U V l h r y more identity tables frame eq grades origin.
 eapply transitive; [apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact (and_left _ _ _ grades)].
Qed.

Lemma zero_neutral G M n D z A ca i (model : derives G (conditions M))
 (input : derives G (ArithmeticSourceBinderOffsets.input M n D z A ca i))
 (eq0 : derives G (Eq i Zero)) : derives G (Not (shape z)).
Proof.
 apply (ArithmeticDevelopedDomainGradeCases.split_result G z); intros J f more.
 change ((forall L body, derives J (Eq (rn f z) (binary TLam L body)) -> derives J (Not (rename_formula f (shape z)))) *
         (derives J (Not (shape (rn f z))) -> derives J (Not (rename_formula f (shape z)))))%type.
 rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename. split; [|exact (fun h => h)].
 intros L t lit; apply false_elim.
 pose (pos := positive J (rm f M) (rn f n) (rn f D) (rn f z) (rn f A) (rn f ca) (rn f i)
       ltac:(lift more model conditions_rename) ltac:(lift more input ArithmeticSourceBinderOffsets.input_ren) L t lit).
 eapply imp_elim; [apply arithmetic,successor_nonzero|].
 eapply forward; [apply arithmetic,order_zero|].
 exact (right_equality _ _ _ _ (more _ eq0) pos).
Qed.

Section Window.
Context (G : list formula) (K P : parameters) (e : nat -> term) (mid : ArithmeticSourceLocations.location)
 (len v : term) (pass : nat -> term) (n z C raw d : term)
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v) (time : derives G (Le d len))
 (tables : derives G (ready (dst v) pass)) (depth : derives G (Le n (src mid)))
 (value : ArithmeticProjectedRawInput.value G (src mid) n Zero z C raw)
 (mk : derives G (conditions K)) (cash : derives G (fund v K)) (mp : derives G (conditions P)).

Lemma neutral (nz : derives G (normal P n z)) (nc : derives G (normal P (Succ n) C))
 (no : derives G (Not (shape z))) : derives G (terminal K (dst v) (pass 4) n raw d).
Proof.
 pose (size := transitive _ _ _ _ (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ depth value)
                          (ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window)).
 assert (initial : derives G (normal K n raw)).
 { eapply (ArithmeticDevelopedNeutralClassifierRead.normal G P (src mid) n z C raw _ mp nz nc no value).
   intros J f N more mn nf; rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
   eapply (in_window J (rm f K) N (rn f v)); [lift more mk conditions_rename|exact mn|
     lift more cash ArithmeticDevelopedCompactPackage.funded_ren| |exact nf].
   pose proof (more _ size) as bound; cbn [rename_formula rename_term] in bound.
   unfold dst in bound; rewrite ArithmeticTermTowerBounds.iterate_rename in bound; exact bound. }
 eapply (ArithmeticDevelopedJoinedWindowRead.walk G e mid len v pass n Zero z C raw d _ window time tables depth value).
 intros J f y H more tr; rewrite terminal_ren.
 pose proof (more _ tables) as tb; rewrite ArithmeticParallelPassBounds.ready_rename in tb.
 pose (nf := ltac:(lift more initial ArithmeticHereditaryNormalSyntax.normal_rename) : derives J (normal (rm f K) (rn f n) (rn f raw))).
 apply (pack J (rm f K) (rn f (dst v)) (ArithmeticParallelPassBounds.acted f pass) (rn f n) (rn f raw) (rn f d) y H tr).
 eapply ArithmeticPositiveBinderSplit.eq_normal; [|exact nf].
 eapply (ArithmeticParallelNormalEndpoint.from_normal J (rm f K)
   (ArithmeticTypedSourceParallelContractum.shared (rn f (dst v)) (ArithmeticParallelPassBounds.acted f pass))
    (rn f n) (rn f raw) y (rn f d)); [lift more mk conditions_rename|
    exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tb)|exact nf|].
 exact (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ (and_left _ _ _ tr)).
Qed.

Theorem base D A ca (input : derives G (ArithmeticSourceBinderOffsets.input P n D z A ca d))
 (nc : derives G (normal P (Succ n) C)) (grade : derives G (Eq d Zero)) :
 derives G (terminal K (dst v) (pass 4) n raw d).
Proof.
 apply neutral; [exact (and_right _ _ _ (and_left _ _ _ input))|exact nc|
 exact (zero_neutral G P n D z A ca d mp input grade)].
Qed.
End Window.
End ArithmeticDevelopedTerminalBase.
Print Assumptions ArithmeticDevelopedTerminalBase.neutral.
Print Assumptions ArithmeticDevelopedTerminalBase.base.
