(** At the actual signed booking, initialize the two typing observers on its
    operand and read the original body's derivation clock.  If that body is an
    application, inversion exposes its original premises one clock earlier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds
 ArithmeticFusedSelectedIndexedEndpoint ArithmeticFusedSelectedIndexedInitialize ArithmeticDevelopedClassifierLaunch
 ArithmeticSourceBinderOffsets ArithmeticDevelopedSourcePolicy ArithmeticDevelopedOriginalClassifier ArithmeticDevelopedQueryInclusion ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedOriginalOperandBudget ArithmeticDevelopedClassifierStageInduction ArithmeticDevelopedClassifierRow
 ArithmeticDevelopedClassifierTables ArithmeticDevelopedDeclarationLink ArithmeticSourceLocations ArithmeticTypedSourceTransfer ArithmeticSelectedStampWitness
 ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticDevelopedCompactPackage ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticTypingRowDescent ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypedModelSyntax
 ArithmeticBinaryConstructors ArithmeticSelectedStampLeaves ArithmeticRankedOccurrenceInduction
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticDevelopedDeclarationGate ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPath ArithmeticDevelopedBookedChart ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticDevelopedHistoryClock ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds.
Module ArithmeticDevelopedBookedOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 EAProofTactics.TransportLift EAProofTactics.ProjectGet.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation bank:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation controls:=ArithmeticDevelopedOriginalOperandBudget.controls.
Local Abbreviation seen:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation fs:=(nat->term). Local Abbreviation extent:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation account:=ArithmeticDevelopedClassifierStageInduction.account. Local Abbreviation subject:=ArithmeticDevelopedClassifierRow.subject.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation bill:=ArithmeticDevelopedClassifierTables.bill.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin. Local Abbreviation fund:=ArithmeticDevelopedCompactPackage.funded.
Local Opaque iterate.

Definition consume G Q peak (w:fs) D V T c i goal:=forall J f K F T0 R, mv G J f ->
 let M:=dst F T0 R in let P:=rm f Q in let v:=rn f peak in
 let r:=controls (rn f(w 3)) (rn f D) (rn f(w 5)) (rn f V) (rn f c) (rn f i) in
 bank J P K M F T0 R (wide v) v r ->
 derives J (ArithmeticFusedOperandScene.scene P F v r (rn f(w 3)) (rn f(w 4)) (rn f(w 1)) (rn f D) (rn f(w 5))) ->
 derives J (seen P M (low P) (rn f(w 0)) (rn f(w 1)) (rn f(w 12)) (rn f T)) ->
 derives J (fund v K) -> derives J (extent M (iterate 3590 v)) -> derives J (rename_formula f goal).

Definition purchase G Q peak w D V T c i:=forall goal, consume G Q peak w D V T c i goal -> derives G goal.

Theorem at_booking G e mid rem v extra K pass table X r0 n0 t0 h0 n D z A C c i cb Z (w p:fs) D0 V T y mark grade oh th flag
 (env:account G e mid rem v extra K pass table) (input:derives G(subject (at_model mid) n D z A C c i cb))
 (into:derives G (inc (at_model mid) (obs X))) (model:obs X=inst (bill(at_model mid)) r0 n0 t0 h0)
 (depth:w 3=n) (index:w 4=Zero) (ctx:w 1=xt D A) (classifier:V=A) (ambient:D0=D) (operand:w 5=z)
 (source:derives G(origin X Z w p D0 V T y mark grade oh th Zero flag)):
 purchase G (obs X) v w D0 V T c i.
Proof.
 intros goal use.
 assert (typed:derives G(ArithmeticTypedEnvironmentSyntax.typing (obs X) (w 0) (w 1) (w 12) T)) by get source.
 assert (normal:derives G(ArithmeticHereditaryNormalSyntax.normal (obs X) (w 0) (w 12))) by get source.
 pose (mq:=and_left _ _ _ (and_left _ _ _ source)).
 eapply (ArithmeticDevelopedOriginalOperandBudget.at_classifier G e mid rem v extra K pass table X r0 n0 t0 h0 n D z A C c i cb goal env input mq into model).
 intros J f K0 F T0 R more rs place money room.
 apply (use J f K0 F T0 R more).
 - rewrite depth,ambient,operand,classifier;exact rs.
 - rewrite depth,index,ctx,ambient,operand,classifier,ArithmeticBinaryConstructors.binary_rename;exact place.
 - pose proof (more _ typed) as ty;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ty.
   pose proof (more _ normal) as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
   apply and_intro;[apply and_intro;[exact ty|]|apply ArithmeticTypingRowDescent.from_typing;[lift more mq conditions_rename|exact ty]].
   exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal [rn f(w 0);rn f(w 12)]
     (ArithmeticFusedPathDeclarationProductRanks.incl rs) nf).
 - exact money.
 - exact room.
Qed.

(** The recorded root body's typing is available even when its own shape was
    hidden by the signed-substitution interface. *)
Theorem application G Q M n E t T fn x goal (mq:derives G(conditions Q)) (mm:derives G(conditions M))
 (old:derives G(seen Q M (low Q) n E t T)) (shape:derives G(Eq t(binary TApp fn x)))
 (use:forall J f A B ca av cb bv tr hc ha,mv G J f ->
 derives J(ArithmeticFusedPathDeclarationApplicationSource.mixture (rm f Q)(rm f M)(rn f(normal_bound Q))(rn f n)(rn f E)(rn f fn)(rn f x)(rn f T)
   A B ca av cb bv tr hc ha) -> derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply (ArithmeticFusedPathDeclarationApplicationSource.descend_mixed G Q M (normal_bound Q) n E t T fn x goal mq (reflexive _ _) mm
   (and_right _ _ _ (and_left _ _ _ old)));[apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ old))|exact(and_right _ _ _ old)]|exact shape|exact use].
Qed.

Local Abbreviation loc:=ArithmeticDevelopedClassifierLaunch.address.
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedEndpoint.source_position.
Local Abbreviation chart:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation permit:=ArithmeticDevelopedDeclarationGate.permit. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation endv:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.

(** The history constructor receives the original booking, with an eliminator
    that spends the source budget at those same physical coordinates. *)
Definition continuation:=list formula -> ArithmeticRankedOccurrenceInduction.motive ->
 (nat->term) -> (nat->term) -> term -> Type.
Definition history R:continuation:=fun J policy p q d=>
 derives J(ArithmeticDevelopedHistoryClock.line(clocked(fixed R)policy)p(q 0)(q 5)d).
Definition requests_with (finish:continuation) G R X v pass n key y d c i:=forall J f Z P w base Q U D V T oh th mark flag,
 let Y:=rx f X in let p:=chart base Q U(cap Y w) in let q:=sh(endv(rn f v))(act f pass) in
 let pol:=permit Y Z P w base Q U D V T oh th in mv G J f -> pos true key w D V T n f ->
 derives J(ArithmeticDevelopedClassifierLaunch.source_certificate Y Z P w Q U D V T oh th) ->
 derives J(origin Y Z w p D V T (rn f y) mark (rn f d) oh th Zero flag) ->
 derives J(ArithmeticSourceBinderOffsets.input (obs Y)(w 3) D (w 5) V (rn f c)(rn f i)) ->
 purchase J (obs Y) (rn f v) w D V T (rn f c) (rn f i) ->
 derives J(ArithmeticDevelopedBookedChart.booked p q (rn f d) (rn f n) (rn f y) mark Zero flag) ->
 derives J(ArithmeticUniformSweepSite.allowed pol p q) ->
 derives J(ArithmeticFusedOccurrenceCopyTreeLive.good (fixed R) p (rn f n) (rn f y) mark) ->
 finish J pol p q (rn f d).
Definition requests G R:=requests_with (history R) G R.

Theorem preceding G e mid rem v extra K pass table R X r0 n0 t0 h0 n D z A C c i cb y
 (key:=loc true Zero (xt D A) A D z C (unary TSort cb))
 (env:account G e mid rem v extra K pass table) (input:derives G(subject (at_model mid) n D z A C c i cb))
 (into:derives G(inc (at_model mid) (obs X))) (model:obs X=inst (bill(at_model mid)) r0 n0 t0 h0)
 (use:requests G R X v pass n key y i c i):
 ArithmeticDevelopedClassifierLaunch.preceding_at G R X v pass n key y i.
Proof.
 intros J f Z P w base Q U D0 V T oh th mark flag;cbn zeta;intros more size facts source.
 pose proof size as location.
 destruct location as [[depth child] [index [ctx [classifier [ambient [operand [body result]]]]]]].
 rewrite ArithmeticBinaryConstructors.binary_rename in ctx.
 pose proof (more _ input) as fields;rewrite ArithmeticDevelopedClassifierRow.subject_ren,at_model_rename in fields.
 pose proof (more _ into) as into1;rewrite ArithmeticTypedSourceTransfer.includes_rename,at_model_rename in into1.
 assert (model1:obs(rx f X)=inst (bill(at_model(moved f mid))) (rn f r0)(rn f n0)(rn f t0)(rn f h0)).
 { change (rm f (obs X)=inst (bill(at_model(moved f mid))) (rn f r0)(rn f n0)(rn f t0)(rn f h0)). rewrite model,ArithmeticTypedModelSyntax.instance_rename,ArithmeticDevelopedClassifierTables.bill_ren,at_model_rename;reflexivity. }
 apply (use J f Z P w base Q U D0 V T oh th mark flag more size facts source).
 - rewrite depth,ambient,operand,classifier. exact (ArithmeticDevelopedOriginalOperandBudget.move_input _ _ _ _ _ _ _ _ _ into1 (and_left _ _ _ fields)).
 - exact (at_booking J _ (moved f mid) _ _ _ _ _ _ (rx f X) _ _ _ _ _ _ _ _ _ _ _ _ Z w _ D0 V T _ _ _ _ _ _
   (ArithmeticDevelopedClassifierStageInduction.later _ _ _ _ _ _ _ _ _ _ _ more env) fields into1 model1
   depth index ctx classifier ambient operand source).
Qed.

Definition heads_with finish G R P v pass n D z A C c i cb y:=forall J f X,
 mv G J f -> derives J(ArithmeticSelectedStampLeaves.ready X) -> derives J(inc (rm f P)(obs X)) ->
 derives J(ArithmeticDevelopedDeclarationLink.declared (obs X) (rn f n) Zero (xt (rn f D)(rn f A)) (rn f A)) ->
 requests_with finish J R X (rn f v) (act f pass) (rn f n)
   (loc true Zero (xt (rn f D)(rn f A)) (rn f A) (rn f D) (rn f z) (rn f C) (unary TSort (rn f cb)))
   (rn f y) (rn f i) (rn f c) (rn f i).

Definition heads G R:=heads_with (history R) G R.

Theorem clock G e mid rem v extra K pass table R n D z A C c i cb y
 (env:account G e mid rem v extra K pass table) (input:derives G(subject (at_model mid) n D z A C c i cb))
 (use:heads G R (at_model mid) v pass n D z A C c i cb y):
 ArithmeticDevelopedClassifierLaunch.source_clock true G (at_model mid) R v pass n D z A C cb y i.
Proof.
 intros J f X r0 n0 t0 h0 more ready into decl model stored.
 pose proof (more _ input) as fields;rewrite ArithmeticDevelopedClassifierRow.subject_ren,at_model_rename in fields.
 pose (later:=ArithmeticDevelopedClassifierStageInduction.later _ _ _ _ _ _ _ _ _ _ _ more env).
 pose (handle:=use J f X more ready into decl).
 pose proof into as into0;rewrite at_model_rename in into0,model.
 exact (preceding J _ (moved f mid) _ _ _ _ _ _ R X _ _ _ _ _ _ _ _ _ _ _ _ _ later fields into0 model handle).
Qed.


Definition obligations_with finish R:=forall G e mid rem v extra K pass table n D z A C c i cb y L body,
 account G e mid rem v extra K pass table -> derives G(Le i (Succ rem)) ->
 derives G(subject (at_model mid) n D z A C c i cb) ->
 derives G(ArithmeticDevelopedClassifierRow.source K (ArithmeticProjectedSweepWindow.source mid) table n z C y) ->
 derives G(Eq z (binary TLam L body)) -> heads_with finish G R (at_model mid) v pass n D z A C c i cb y.

Definition obligations R:=obligations_with (history R) R.

Lemma constructors R (build:obligations R):ArithmeticDevelopedClassifierStageInduction.heads_for true R.
Proof.
 intros G e mid rem v extra K pass table n D z A C c i cb y L body env time input source shape.
 exact (clock G e mid rem v extra K pass table R n D z A C c i cb y env input
   (build G e mid rem v extra K pass table n D z A C c i cb y L body env time input source shape)).
Qed.

Definition beta R (inside:ArithmeticDevelopedQueryInclusion.included ArithmeticFusedSelectedOperandLookup.motive R) (work:obligations R):=
 ArithmeticDevelopedOriginalClassifier.beta_with_clock true R inside (constructors R work).
Definition at_application R (inside:ArithmeticDevelopedQueryInclusion.included ArithmeticFusedSelectedOperandLookup.motive R) (work:obligations R):=
 ArithmeticDevelopedOriginalClassifier.application_with_clock true R inside (constructors R work).

End ArithmeticDevelopedBookedOperand.
Print Assumptions ArithmeticDevelopedBookedOperand.at_booking.
Print Assumptions ArithmeticDevelopedBookedOperand.application.
Print Assumptions ArithmeticDevelopedBookedOperand.preceding.
Print Assumptions ArithmeticDevelopedBookedOperand.clock.
Print Assumptions ArithmeticDevelopedBookedOperand.beta.
Print Assumptions ArithmeticDevelopedBookedOperand.at_application.
