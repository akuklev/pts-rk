(** Formation in a prescribed comparison checker at an arbitrary application
    on the signed operator spine. The original application supplies both
    sort codes of its function's returned product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping
 ArithmeticWorkerBodyLabelledLambda ArithmeticGreedyClassifierGrades ArithmeticFusedMarkedCalleeGrades ArithmeticFusedMarkedCalleeHistory
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedSelectedGuardedProduct ArithmeticFusedSelectedOneProduct ArithmeticFusedZeroHead
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMark
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedProductFrame ArithmeticDomainSyntax
 ArithmeticFusedSymbolicDeclarationRead ArithmeticGuardedArgumentWorker ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedSelectedSpineSyntax ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedApplication
 ArithmeticPrefixVariableSyntax ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineDeclaration
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticParallelPassBounds.
Module ArithmeticFusedSpineProductFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation one:=(Succ Zero).
Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation val:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].

Definition allowed a k:=Imp(lambda a)(Le k one).
Lemma allowed_ren a k f:rename_formula f(allowed a k)=allowed (rn f a)(rn f k).
Proof. unfold allowed;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Lemma prices G X n D f a L H o U V Y da i db j ca x cb y
 (mx:derives G(ready X))(my:derives G(conditions Y))(source:derives G(orig X n D f a (pi L H)o))
 (literal:derives G(Eq(o 1)(pi U V)))(safe:derives G(allowed a (o 3)))
 (before:derives G(grades Y (Succ n)(xt D (o 0))U V da i db j))
 (after:derives G(grades (obs X)n D L H ca x cb y)):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (o 3) one)| |].
 - eapply ArithmeticFusedSelectedOneProduct.at_call;[apply under;exact mx|apply under;exact (ArithmeticTypedSourceTransfer.joint _ _ my)|
   apply under;exact source|apply under;exact literal|apply here|apply under;exact before|apply under;exact after].
 - eapply ArithmeticFusedSelectedGuardedProduct.at_call;[apply under;exact mx|apply under;exact (ArithmeticTypedSourceTransfer.joint _ _ my)|
   apply under;exact source|apply under;exact literal| |apply under;exact before|apply under;exact after].
   apply ArithmeticGuardedArgumentWorker.admissible,imp_intro.
   eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[apply under,here|eapply imp_elim;[apply under,under;exact safe|apply here]].
Qed.

Lemma covers_ren P Q f:rename_formula f(covers P Q)=covers (rename_parameters f P)(rename_parameters f Q).
Proof. unfold covers;cbn [rename_formula];rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren;reflexivity. Qed.

Theorem certify_by G X M n D f a L H o U V ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M (obs X)))
 (source:derives G(orig X n D f a (pi L H)o))(literal:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades (obs X)n D L H ca x cb y))
 (compare:forall J g da i db j, mv G J g ->
   derives J(grades (rename_parameters g M) (Succ(rn g n))(xt(rn g D)(rn g(o 0)))(rn g U)(rn g V) da i db j) ->
   derives J(fact (syntax_table(rename_parameters g M))(Succ(syntax_bound(rename_parameters g M))) Maximum
      [Succ i;j;rn g(o 5)]) -> derives J(And(Eq(rn g x)i)(Eq(rn g y)j))):
 derives G(grades M (Succ n)(xt D (o 0))U V ca x cb y).
Proof.
 pose (Q:=obs X). pose (mq:=and_left _ _ _ mx). pose (inc:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ mq mm space).
 pose (terms:=and_left _ _ _ (and_right _ _ _ source)).
 assert (fn:derives G(ty Q n D f (pi (o 0)(o 1)))) by field terms.
 pose (normal:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q M n D f (pi (o 0)(o 1)) mq mm
   (and_left _ _ _ space)(and_right _ _ _ space)fn).
 pose (cod:=and_right _ _ _ (ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n (o 0)(o 1) mm normal)).
 assert (f0:derives G(ty Q (Succ n)(xt D (o 0))(o 1)(srt (o 4)))) by field terms.
 pose (f1:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ inc f0).
 assert (well:derives G(ty M (Succ n)(xt D (o 0))(pi U V)(srt (o 4)))) by
   (eapply ArithmeticFactTransport.transport;[|exact f1];eqs).
 assert (nc:derives G(nf M (Succ n)(pi U V))) by (eapply ArithmeticFactTransport.transport;[|exact cod];eqs).
 assert (num:derives G(val M (o 4)(o 5))) by (eapply (ArithmeticTypedSourceTransfer.numeric G Q M Natural _ inc);field terms).
 eapply (ArithmeticBetaProductTyping.at_sort G M (Succ n)(xt D (o 0))U V (srt(o 4))(o 4)(o 5) _ mm nc well (eq_reflexivity _ _)num).
 intros J g da i db j m part;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename.
 pose (M1:=rename_parameters g M). pose (X1:=ren g X).
 pose (mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 assert (before:derives J(grades M1 (Succ(rn g n))(xt(rn g D)(rn g(o 0)))(rn g U)(rn g V)da i db j)).
 { pose proof part as fields;rewrite ArithmeticBinaryConstructors.binary_rename in fields;apply and_intro;apply and_intro;field fields. }
 pose proof (m _ after) as out;rewrite ArithmeticRankedLookupInterfaces.grades_ren in out.
 pose (equal:=compare J g da i db j m before ltac:(field part)).
 pose (mq1:=ltac:(lift m mq conditions_rename):derives J(conditions (rename_parameters g Q))).
 apply and_intro;eapply ArithmeticFusedMarkedCalleeGrades.identify_sort;[exact mq1|exact mm1|exact (and_left _ _ _ out)|
 exact (and_left _ _ _ before)|exact (and_left _ _ _ equal)|exact mq1|exact mm1|exact (and_right _ _ _ out)|
 exact (and_right _ _ _ before)|exact (and_right _ _ _ equal)].
Qed.
Theorem certify G X M n D f a L H o U V ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M (obs X)))
 (source:derives G(orig X n D f a (pi L H)o))(literal:derives G(Eq(o 1)(pi U V)))(safe:derives G(allowed a (o 3)))
 (after:derives G(grades (obs X)n D L H ca x cb y)):
 derives G(grades M (Succ n)(xt D (o 0))U V ca x cb y).
Proof.
 eapply (certify_by G X M n D f a L H o U V ca x cb y mx mm space source literal after).
 intros J g da i db j m before _.
 pose proof (m _ source) as original;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in original.
 pose proof (m _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 exact (prices J (ren g X)(rn g n)(rn g D)(rn g f)(rn g a)(rn g L)(rn g H)(act g o)(rn g U)(rn g V)(rename_parameters g M)
   da i db j (rn g ca)(rn g x)(rn g cb)(rn g y) ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)
   ltac:(lift m mm conditions_rename) original lit ltac:(lift m safe allowed_ren) before ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.
End ArithmeticFusedSpineProductFormation.
Print Assumptions ArithmeticFusedSpineProductFormation.certify.
