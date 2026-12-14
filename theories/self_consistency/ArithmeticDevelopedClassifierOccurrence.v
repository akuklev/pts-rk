(** Recover the classifier inputs of an original application in the fixed
    checker. A larger observer identifies the product and the sort codes.
    Only the original application's checker enters the capacity estimate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallCongruence ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality ArithmeticNaturalFunctionality
 ArithmeticSourceModelWitnesses ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticTypingInversion ArithmeticTypedSourcePackets ArithmeticDevelopedReadbackAgreement ArithmeticReadbackNormalTransport ArithmeticNormalCarrier
 ArithmeticFusedZeroBinderPrice ArithmeticTermTowerBounds ArithmeticFusedZeroHead ArithmeticBinaryConstructors
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedRetainedSelectedDomain ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedMarkedCalleeGrades ArithmeticParallelPassObservation ArithmeticGuardedSubstitutionSweep
 ArithmeticSuperdevelopmentComparisonTables ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticLiftedPassAgreementEffects ArithmeticCapturedBinderRows ArithmeticDevelopedPhysicalOperandPredecessor
 ArithmeticDevelopedClassifierNormal ArithmeticDevelopedClassifierRow ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces.
Module ArithmeticDevelopedClassifierOccurrence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation app := (binary TApp). Local Abbreviation pi := (binary TPi). Local Abbreviation xt := (binary GExtend).
Local Abbreviation srt := (unary TSort). Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation includes := ArithmeticTypedSourceTransfer.includes.
Local Abbreviation subject := ArithmeticDevelopedClassifierRow.subject. Local Abbreviation grades := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation size := ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation move := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation rule := ArithmeticNormalizedProgram.typing_application.
Local Abbreviation num P a i := (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]).
Local Ltac eqs := repeat first [split|exact tt|apply eq_reflexivity|assumption].

Local Lemma at_rule G P K M v n D f x U V a k b A C ca i cb j
 (mp : derives G (conditions P)) (mk : derives G (conditions K)) (mm : derives G (conditions M))
 (small : derives G (size P v)) (paid : derives G (radius v K)) (km : derives G (includes K M))
 (operand : derives G (nf K n x)) (fn : derives G (ty P n D f (pi U V))) (tx : derives G (ty P n D x U))
 (td : derives G (ty P n D U (srt a))) (tc : derives G (ty P (Succ n) (xt D U) V (srt b))) (digit : derives G (num P a k))
 (callee : derives G (ty M n D f (pi A C))) (requested : derives G (grades M n D A C ca i cb j)) :
 derives G (subject K n D x A C ca i cb).
Proof.
 pose (pk := ArithmeticFusedMarkedCallerReturn.include_source G P K mp mk (ArithmeticFusedRetainedSelectedDomain.covers G P K v small paid)).
 pose (copy := ArithmeticTypedSourceTransfer.auxiliary G P K ArithmeticNormalizedProgram.Typing).
 pose (product := ArithmeticDevelopedClassifierNormal.fixed G P K v n D f (pi U V) mp mk small paid fn).
 pose (op := ArithmeticTypedSourceTransfer.auxiliary G K M ArithmeticNormalizedProgram.Typing _ km (copy _ pk fn)).
 pose (same := ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mm) (normal_model _ _ mm) op callee).
 pose (dom := ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ same).
 pose (cod := ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same).
 pose (ctx := ArithmeticBinaryConstructors.binary_equal G GExtend D U D A (eq_reflexivity _ _) dom).
 assert (domainK : derives G (ty K n D A (srt a))).
 { eapply ArithmeticFactTransport.transport;[|exact (copy [n;D;U;srt a] pk td)];eqs. }
 assert (codK : derives G (ty K (Succ n) (xt D A) C (srt b))).
 { eapply ArithmeticFactTransport.transport;[|exact (copy [Succ n;xt D U;V;srt b] pk tc)];eqs. }
 pose (left := and_left _ _ _ requested). pose (right := and_right _ _ _ requested).
 pose (up := ArithmeticTypedSourceTransfer.auxiliary G K M ArithmeticNormalizedProgram.Typing).
 pose (unique := ArithmeticTypingFunctionality.grade_unique G (normal_bound M) (syntax_bound M) (syntax_table M) (normal_table M)).
 pose (da := unique n D A a ca (original_model _ _ mm) (normal_model _ _ mm) (up _ km domainK) (and_left _ _ _ left)).
 pose (db := unique (Succ n) (xt D A) C b cb (original_model _ _ mm) (normal_model _ _ mm) (up _ km codK) (and_left _ _ _ right)).
 pose (numbers := ArithmeticTypedSourceTransfer.numeric G P K Natural [a;k] pk digit).
 assert (observed : derives G (num M ca k)).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.numeric G K M Natural _ km numbers)];eqs. }
 pose (price := ArithmeticNaturalFunctionality.natural_unique G _ _ ca k i (original_model _ _ mm) observed (and_right _ _ _ left)).
 assert (sa : derives G (Eq (srt a) (srt ca))) by (apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact da]).
 assert (sb : derives G (Eq (srt b) (srt cb))) by (apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact db]).
 apply and_intro;[apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]]|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact (copy [n;D;x;U] pk tx)];eqs.
 - exact operand.
 - eapply ArithmeticFactTransport.transport;[|exact domainK];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticFusedZeroHead.first G K PiNode n U V mk product)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact numbers];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact codK];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticFusedZeroHead.second G K PiNode n U V mk product)];eqs.
Qed.

(** The third recursive typing premise is about the endpoint of the argument
    read. Its source can reduce before the callee receives it. *)
Local Lemma argument G P n D f x T goal (mp : derives G (conditions P)) (original : derives G (ty P n D (app f x) T))
 (use : forall J g U V a k b script y raw h, move G J g ->
  derives J (ty (rm g P) (rn g n) (rn g D) (rn g f) (pi U V)) ->
  derives J (ty (rm g P) (rn g n) (rn g D) y U) ->
  derives J (ty (rm g P) (rn g n) (rn g D) U (srt a)) ->
  derives J (ty (rm g P) (Succ (rn g n)) (xt (rn g D) U) V (srt b)) ->
  derives J (num (rm g P) a k) -> derives J (read (rm g P) (rn g n) (rn g x) script y) ->
  derives J (ArithmeticCapturedBinderRows.row (rm g P) (rn g n) Zero y V raw h (rn g T)) ->
  derives J (rename_formula g goal)) : derives G goal.
Proof.
 pose (B := normal_bound P). pose (R := syntax_table P). pose (m := Succ (syntax_bound P)). pose (N := normal_table P).
 pose (args := [n;D;app f x;T]). pose (typ := ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TApp B R m N (Succ B) n D _ T (normal_model _ _ mp) original)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose (g := fun i=>15+i).
 match goal with |- derives (?H::?C) _ => pose (J := H::C);pose (inst0 := here C H);pose (more := ArithmeticSourceModelWitnesses.under_block 15 G B H) end.
 pose (head := ArithmeticRelativeHornArguments.argument J rule R m N (Succ B) typ [Var 0;Var 1;app (Var 2) (Var 3);Var 6] args).
 pose (nn := head 0 eq_refl inst0). pose (cd := head 1 eq_refl inst0). pose (ttype := head 3 eq_refl inst0).
 pose proof (head 2 eq_refl inst0) as shape;cbn [nth args] in shape;unfold up in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose (ff := ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape). pose (xx := ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape).
 pose (ctx := ArithmeticBinaryConstructors.binary_equal J GExtend (Var 1) (Var 4) (rn g D) (Var 4) cd (eq_reflexivity _ _)).
 pose (ns := successor _ _ _ nn).
 pose (key := ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing args).
 pose (rec := ArithmeticRelativeHornArguments.recursive_premise J rule R m N (Succ B) key).
 pose (ext := ArithmeticRelativeHornArguments.external_premise J rule R m N (Succ B) key).
 eapply (use J g (Var 4) (Var 5) (Var 9) (Var 10) (Var 11) (Var 7) (Var 8) (Var 14) (Var 13) more).
 - eapply ArithmeticFactTransport.transport;[|exact (rec 0 typ [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl inst0)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (rec 2 typ [Var 0;Var 1;Var 8;Var 4] ltac:(cbn;lia) eq_refl inst0)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (rec 3 typ [Var 0;Var 1;Var 4;srt (Var 9)] ltac:(cbn;lia) eq_refl inst0)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (rec 4 typ [Succ (Var 0);xt (Var 1) (Var 4);Var 5;srt (Var 11)] ltac:(cbn;lia) eq_refl inst0)];eqs.
 - exact (ext 0 Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl inst0).
 - eapply ArithmeticFactTransport.transport;[|exact (rec 7 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
     [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl inst0)];eqs.
 - apply and_intro;[exact (ext 2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl inst0)|].
   eapply ArithmeticFactTransport.transport;[|exact (rec 8 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
     [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl inst0)];eqs.
Qed.
Local Lemma normal_at_read G P K v n x h y (mp : derives G (conditions P)) (mk : derives G (conditions K))
 (small : derives G (size P v)) (paid : derives G (radius v K)) (rd : derives G (read P n x h y)) : derives G (nf K n y).
Proof.
 pose (pk := ArithmeticFusedMarkedCallerReturn.include_source G P K mp mk (ArithmeticFusedRetainedSelectedDomain.covers G P K v small paid)).
 eapply (ArithmeticReadbackNormalTransport.readback_normal G true);[field pk| |exact (original_model _ _ mp)|exact (original_model _ _ mk)|
   exact (normal_model _ _ mp)|exact (normal_model _ _ mk)|exact rd].
 pose (height := ArithmeticTermTowerBounds.height (ArithmeticNormalCarrier.limit (Var 0))).
 eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ height ArithmeticNormalCarrier.limit_subst eq_refl);exact (and_right _ _ _ small)|].
 eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone height 3413);unfold height;vm_compute;lia|exact (and_right _ _ _ paid)].
Qed.

Theorem application G P K M v n D f x T z h A C ca i cb j
 (mp : derives G (conditions P)) (mk : derives G (conditions K)) (mm : derives G (conditions M))
 (small : derives G (size P v)) (paid : derives G (radius v K)) (km : derives G (includes K M))
 (original : derives G (ty P n D (app f x) T)) (result : derives G (read M n x h z))
 (callee : derives G (ty M n D f (pi A C))) (requested : derives G (grades M n D A C ca i cb j)) :
 derives G (subject K n D z A C ca i cb).
Proof.
 eapply (argument G P n D f x T _ mp original).
 intros J g U V a k b script y raw h0 more fn tx td tc digit rd receipt;rewrite ArithmeticDevelopedClassifierRow.subject_ren.
 pose (P1 := rm g P). pose (K1 := rm g K). pose (M1 := rm g M).
 pose (mp1 := ltac:(lift more mp conditions_rename) : derives J (conditions P1)).
 pose (mk1 := ltac:(lift more mk conditions_rename) : derives J (conditions K1)).
 pose (mm1 := ltac:(lift more mm conditions_rename) : derives J (conditions M1)).
 pose (small1 := ltac:(lift more small ArithmeticFusedPathDeclarationSquarePrice.bounds_ren) : derives J (size P1 (rn g v))).
 pose (paid1 := ltac:(lift more paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren) : derives J (radius (rn g v) K1)).
 pose (same := ArithmeticDevelopedReadbackAgreement.agree J P1 M1 true (rn g n) (rn g x) script (rn g h) y (rn g z)
       mp1 mm1 rd ltac:(lift more result ArithmeticTypedSourcePackets.read_rename)).
 pose proof (more _ callee) as seen;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in seen.
 eapply (at_rule J P1 K1 M1 (rn g v) (rn g n) (rn g D) (rn g f) (rn g z) U V a k b (rn g A) (rn g C) (rn g ca) (rn g i) (rn g cb) (rn g j));
   try assumption.
 - lift more km ArithmeticTypedSourceTransfer.includes_rename.
 - eapply ArithmeticFactTransport.transport;[|exact (normal_at_read J P1 K1 (rn g v) (rn g n) (rn g x) script y mp1 mk1 small1 paid1 rd)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact tx];eqs.
 - lift more requested ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
(** The original application's final read already certifies its dependent
    classifier after the physical argument has reduced. Use that very read
    when the later call is at the same operator occurrence. *)
Local Lemma original_read G P K M n D f x T z A C W R raw goal
 (mp : derives G (conditions P)) (mm : derives G (conditions M)) (pk : derives G (includes P K))
 (original : derives G (ty P n D (app f x) T))
 (at_operand : forall J g sx y, move G J g -> derives J (read (rm g P) (rn g n) (rn g x) sx y) -> derives J (Eq y (rn g z)))
 (callee : derives G (ty M n D f (pi A C))) (mr : derives G (model W R (Succ W)))
 (called : derives G (fact R (Succ W) Substitute [Zero;z;C;raw]))
 (use : forall J g script, move G J g ->
    derives J (ArithmeticCapturedBinderRows.row (rm g K) (rn g n) Zero (rn g z) (rn g C) (rn g raw) script (rn g T)) ->
    derives J (rename_formula g goal)) : derives G goal.
Proof.
 eapply (argument G P n D f x T _ mp original).
 intros J g U V a k b sx y raw0 script more fn tx td tc digit rd receipt.
 pose (P1 := rm g P). pose (M1 := rm g M). pose (K1 := rm g K).
 pose (mp1 := ltac:(lift more mp conditions_rename) : derives J (conditions P1)).
 pose (mm1 := ltac:(lift more mm conditions_rename) : derives J (conditions M1)).
 pose (arg := at_operand J g sx y more rd).
 pose proof (more _ callee) as seen;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in seen.
 assert (cod : derives J (Eq V (rn g C))).
 { eapply (ArithmeticDevelopedReadbackAgreement.together J P1 M1 Zero _ mp1 mm1).
   intros H l L next ml il jl _;cbn [rename_formula].
   pose proof (next _ fn) as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in old.
   pose proof (next _ seen) as new;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in new.
   eapply ArithmeticBinaryConstructors.binary_second.
   eapply ArithmeticTypingFunctionality.type_unique;[exact (original_model _ _ ml)|exact (normal_model _ _ ml)|
    exact (ArithmeticTypedSourceTransfer.auxiliary H _ L ArithmeticNormalizedProgram.Typing _ il old)|
    exact (ArithmeticTypedSourceTransfer.auxiliary H _ L ArithmeticNormalizedProgram.Typing _ jl new)]. }
 assert (sub : derives J (fact (syntax_table P1) (Succ (syntax_bound P1)) Substitute [Zero;rn g z;rn g C;raw0])).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ receipt)];eqs. }
 pose (same := ArithmeticLiftedPassAgreementEffects.raw J _ _ (rn g W) (rn g R) (rn g z) (rn g C) raw0 (rn g raw)
       (original_model _ _ mp1) ltac:(lift more mr model_rename) sub ltac:(lift more called fact_rename)).
 pose (inc := ltac:(lift more pk ArithmeticTypedSourceTransfer.includes_rename) : derives J (includes P1 K1)).
 apply (use J g script more),and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.numeric J P1 K1 Substitute _ inc sub)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary J P1 K1 ArithmeticNormalizedProgram.ReadN _ inc (and_right _ _ _ receipt))];eqs.
Qed.

Theorem read_at_application G P K M n D f x T z h A C W R raw
 (mp : derives G (conditions P)) (mm : derives G (conditions M)) (pk : derives G (includes P K))
 (original : derives G (ty P n D (app f x) T)) (result : derives G (read M n x h z))
 (callee : derives G (ty M n D f (pi A C))) (mr : derives G (model W R (Succ W)))
 (called : derives G (fact R (Succ W) Substitute [Zero;z;C;raw])) :
 derives G (ArithmeticDevelopedPhysicalOperandPredecessor.observed K n z C raw).
Proof.
 refine (original_read G P K M n D f x T z A C W R raw _ mp mm pk original _ callee mr called _).
 - intros J g sx y more rd;exact (ArithmeticDevelopedReadbackAgreement.agree J (rm g P) (rm g M) true (rn g n) (rn g x) sx (rn g h) y (rn g z)
       ltac:(lift more mp conditions_rename) ltac:(lift more mm conditions_rename) rd ltac:(lift more result ArithmeticTypedSourcePackets.read_rename)).
 - intros J g script more exact_read;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 eapply ArithmeticDevelopedPhysicalOperandPredecessor.pack;exact exact_read.
Qed.
(** The argument of the original rule may take the physical sweep before
    its endpoint is read by the callee. Its source script determines the same
    normal form after that sweep. *)
Theorem at_result G P K M q n D f x T a z h A C W R raw goal
 (mp : derives G (conditions P)) (mm : derives G (conditions M)) (pk : derives G (includes P K))
 (original : derives G (ty P n D (app f x) T)) (frame : derives G (ArithmeticParallelPassObservation.frame q))
 (step : derives G (ArithmeticParallelPassObservation.obs q n x a)) (result : derives G (read M n a h z))
 (callee : derives G (ty M n D f (pi A C))) (mr : derives G (model W R (Succ W)))
 (called : derives G (fact R (Succ W) Substitute [Zero;z;C;raw]))
 (use : forall J g script, move G J g ->
    derives J (ArithmeticCapturedBinderRows.row (rm g K) (rn g n) Zero (rn g z) (rn g C) (rn g raw) script (rn g T)) ->
    derives J (rename_formula g goal)) : derives G goal.
Proof.
 refine (original_read G P K M n D f x T z A C W R raw goal mp mm pk original _ callee mr called use).
 intros J g sx y more rd.
 pose (q1 := ArithmeticParallelPassObservation.ren g q). pose (B := Add (q1 0) (q1 2)).
 eapply (ArithmeticSuperdevelopmentComparisonTables.tables J B Zero);intros H l R0 S0 unused later model graph _.
 pose (q2 := ArithmeticParallelPassObservation.ren l q1).
 pose (m1 := ltac:(lift more mp conditions_rename) : derives J (conditions (rm g P))).
 pose (m2 := ltac:(lift more mm conditions_rename) : derives J (conditions (rm g M))).
 pose (machine := ltac:(lift more frame ArithmeticParallelPassObservation.frame_rename) : derives J (ArithmeticParallelPassObservation.frame q1)).
 pose proof (more _ step) as e;rewrite ArithmeticParallelPassObservation.obs_rename in e.
 pose proof (more _ result) as dst;rewrite ArithmeticTypedSourcePackets.read_rename in dst.
 pose (edge := ArithmeticGuardedSubstitutionSweep.promote_body H q2 (rn l B) R0 S0 (rn l (rn g n)) (rn l (rn g x)) (rn l (rn g a))
       ltac:(lift later machine ArithmeticParallelPassObservation.frame_rename) model graph (ArithmeticAdditionCancellation.extend_right _ _ _)
       (ArithmeticDigitBounds.extend_left _ _ _) ltac:(lift later e ArithmeticParallelPassObservation.obs_rename)).
 exact (ArithmeticFusedMarkedCalleeGrades.optional H (rm l (rm g P)) (rm l (rm g M)) (rn l B) R0 (rn l B) S0
       (rn l (rn g n)) (rn l (rn g x)) (rn l (rn g a)) (rn l sx) (rn l (rn g h)) (rn l y) (rn l (rn g z))
       ltac:(lift later m1 conditions_rename) ltac:(lift later m2 conditions_rename) model graph edge
       ltac:(lift later rd ArithmeticTypedSourcePackets.read_rename) ltac:(lift later dst ArithmeticTypedSourcePackets.read_rename)).
Qed.
End ArithmeticDevelopedClassifierOccurrence.
Print Assumptions ArithmeticDevelopedClassifierOccurrence.application.
Print Assumptions ArithmeticDevelopedClassifierOccurrence.at_result.
Print Assumptions ArithmeticDevelopedClassifierOccurrence.read_at_application.
