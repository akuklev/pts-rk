(** The immediately enclosing application has its own stored constructor.
    Match its function child with the recorded inner edge, including its
    returned mark, before inspecting either the kept or the beta branch. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassFunctionality
 ArithmeticLiftedPassAgreementNodes ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassStorage
 ArithmeticLiftedPassEdges ArithmeticLiftedPassBeta ArithmeticLiftedPassInvariant ArithmeticDevelopedRegisteredBeta
 ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticUniformContractumSupply
 ArithmeticDevelopedSignedOperandReturn ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticTypedSourceParallelContractum ArithmeticProjectedSweepWindow
 ArithmeticWorkerBodyParallelProgram ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderOffsets ArithmeticCapturedLowerEntry ArithmeticTypedEnvironmentSyntax
 ArithmeticDevelopedPhysicalOperandTransport ArithmeticFusedFixedStandardRead ArithmeticTermTowerBounds ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticFusedHigherCalleeHistory ArithmeticSourceLambdaGrades ArithmeticDevelopedSweptClassifier
 ArithmeticNormalizedProgram ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticCapturedBinderRead ArithmeticDevelopedParentCallee
 ArithmeticDevelopedKeptFiring ArithmeticDevelopedFirstFiring ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopyHead
 ArithmeticDevelopedOffsetInduction ArithmeticLiftedPassRows ArithmeticFusedOccurrenceCopySpineDemand ArithmeticTypedModelSyntax ArithmeticDiscreteOrder ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticCapturedLiteralEntry ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedSymbolicResidualProduct ArithmeticDevelopedPhysicalOperandWorker ArithmeticSelectedStampWitness ArithmeticParallelPassBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedQueryInclusion ArithmeticDevelopedIndexedRead ArithmeticFusedSelectedIndexedEndpoint
 ArithmeticDevelopedComponentChecker ArithmeticUniformStampObservers ArithmeticDevelopedCallerFormation ArithmeticDevelopedRestoredRead
 ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepProvenance ArithmeticTypedSourceFunctionHeads ArithmeticRigidReadback ArithmeticArgumentPruning ArithmeticCapturedApplicationRead ArithmeticCallBounds ArithmeticDevelopedPrefixSweep ArithmeticParallelPassObservation.
Module ArithmeticDevelopedSignedEnclosingReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation qual:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation kind:=ArithmeticLiftedPassAgreementNodes.app. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation fn:=ArithmeticLiftedPassProgram.function. Local Abbreviation fm:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation out:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation observed:=ArithmeticLiftedPassCases.observations. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields. Local Abbreviation callterm:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation callmark:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation ctrl:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation fire:=ArithmeticDevelopedSignedOperandReturn.firing.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
 (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Local Definition comparison (p q:nat->term) i:=match i with
 |0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S j)))))=>q j end.

Lemma registered_edge G R P peak pass p d old s r F C mark flag (scene:fire G R P peak pass p d old s r F)
 (copy:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C mark flag))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag)):
 derives G(And(qual(box p))(seen(box p)(s 1)(callterm s)(callmark s)(r 9)mark)).
Proof.
 destruct scene as [call links sons frame];pose(q:=ctrl(dst peak)pass).
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R P)p q(ArithmeticUniformSweepSite.enabled call)).
 pose(kids:=ArithmeticLiftedPassEdges.children G(core R P)p d(ArithmeticRankedRedexProgram.Application old)s _ _ _ _ _ _ sons).
 apply and_intro;[apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))|apply and_intro]|].
 - exact(ArithmeticDevelopedRegisteredBeta.raw_table G p q store(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 call)))).
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 - exact(ArithmeticLiftedPassBeta.install_beta G p q old s d r F C mark flag store links frame copy post
  (ArithmeticUniformSweepSite.parent call)(and_left _ _ _ kids)(and_right _ _ _ kids)).
Qed.

Record placement G q bit v n t l x b physical mark y a:=Placed {
 depth:derives G(Eq(v 0)n);
 function_row:derives G(seen q n t l(fn(kind bit)v)(fm(kind bit)v));
 sibling_row:derives G(seen q n x b(v 8)(v 10));
 same_function:derives G(Eq physical(fn(kind bit)v));
 same_mark:derives G(Eq mark(fm(kind bit)v));
 parent_value:derives G(Eq(out(kind bit)v)y);
 parent_mark:derives G(Eq(label(kind bit)v)a);
 constructor:derives G(observed q(kind bit)v)
}.
Theorem first_parent G p q n t l x b k physical mark y a Z (ip:derives G(qual p))(qp:derives G(qual q))
 (inner:derives G(seen p n t l physical mark))(parent:derives G(seen q n(app t x)(tag k l b)y a))
 (go:forall J f bit v,mv G J f->placement J(rr f q)bit v(rn f n)(rn f t)(rn f l)(rn f x)(rn f b)(rn f physical)(rn f mark)(rn f y)(rn f a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticLiftedPassCases.invert G q n(app t x)(tag k l b)y a Z(and_left _ _ _ qp)parent).
 intros J f more shape v en et el eu ea frame;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct shape as [[]|[]|h|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 1:pose(bit:=Some h). 2:pose(bit:=@None ArithmeticWorkerBodyParallelProgram.rigid_shape).
 all:unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el;
 pose(ff:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);
 pose(xx:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et);
 pose(labels:=ArithmeticPairDeductions.second _ _ _ _ _ el);
 pose(fl:=ArithmeticPairDeductions.first _ _ _ _ _ labels);pose(xb:=ArithmeticPairDeductions.second _ _ _ _ _ labels);
 pose(kids:=ArithmeticLiftedPassAgreementNodes.appchildren J(rr f q)bit v frame);
 assert(left:derives J(seen(rr f q)(rn f n)(rn f t)(rn f l)(fn(kind bit)v)(fm(kind bit)v)))by
 (eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ kids)];eqs);
 assert(right:derives J(seen(rr f q)(rn f n)(rn f x)(rn f b)(v 8)(v 10)))by
 (eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs);
 pose(pair0:=comparison(rr f p)(rr f q));
 pose(eq0:=ArithmeticLiftedPassFunctionality.agree J pair0(rn f n)(rn f t)(rn f l)(rn f physical)(rn f mark)(fn(kind bit)v)(fm(kind bit)v)
   (and_intro _ _ _ ltac:(lift more ip ArithmeticLiftedPassAgreementEffects.valid_ren) ltac:(lift more qp ArithmeticLiftedPassAgreementEffects.valid_ren))
   ltac:(lift more inner ArithmeticLiftedPassFunctionality.seen_ren)left);
 exact(go J f bit v more(Placed J(rr f q)bit v _ _ _ _ _ _ _ _ _ en left right(and_left _ _ _ eq0)(and_right _ _ _ eq0)eu ea frame)).
Qed.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation relation:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation paid:=ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation fixed:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation product_data:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation evidence:=ArithmeticSourceLambdaGrades.evidence.
Local Abbreviation booked:=ArithmeticDevelopedSweptClassifier.booked.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma input_up G P M n D y V c j (incl:derives G(inc P M))(old:derives G(input P n D y V c j)):
 derives G(input M n D y V c j).
Proof.
 pose(a:=and_left _ _ _ old);pose(b:=and_left _ _ _ (and_right _ _ _ old)).
 apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]].
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Typing _ incl(and_left _ _ _ a)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Normal _ incl(and_right _ _ _ a)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Typing _ incl(and_left _ _ _ b)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Normal _ incl(and_right _ _ _ b)).
 - exact(ArithmeticTypedSourceTransfer.numeric G P M Natural _ incl(and_right _ _ _ (and_right _ _ _ old))).
Qed.
Definition enlarged G P n D V c j A t Z:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(rename_parameters f P)M)->
 evidence J M(rn f n)(rn f D)(rn f V)(rn f c)(rn f j)(rn f A)(rn f t)(rename_formula f Z).
Lemma signed_endpoint G P Q n D y V c j A t Z (mp:derives G(models P))(mq:derives G(conditions Q))
 (packet:derives G(input P n D y V c j))(shape:derives G(Eq y(lam A t)))(finish:enlarged G P n D V c j A t Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedSweptClassifier.together G P Q Z mp mq);intros J f M m cfg incl _.
 eapply(ArithmeticSourceLambdaGrades.supply J M(rn f n)(rn f D)(rn f y)(rn f V)(rn f c)(rn f j)(rn f A)(rn f t)_ cfg).
 - eapply input_up;[exact incl|lift m packet ArithmeticSourceBinderOffsets.input_ren].
 - pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh;exact sh.
 - exact(finish J f M m cfg incl).
Qed.

(** Open the charged subject read in its own checker. The normalized
    annotation and body can both differ from the stored physical fields. *)
Lemma open_charge G Q budget n physical y Z (charge:derives G(fixed Q budget n physical y))
 (use:forall J f script,mv G J f->derives J(Le script(rn f budget))->derives J(read(rename_parameters f Q)(rn f n)(rn f physical)script(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1 budget);[|exact charge].
 unfold ArithmeticQuantifierBlocks.raise;pose(f:=fun i:nat=>1+i).
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G budget F);eapply(use (F::J) f(Var 0)m);[apply under,here|exact(here J F)]end.
Qed.

Definition lambda_return G P Q n D y V c j A t limit Z:=
 forall J f script,mv G J f->derives J(Le script(rn f limit))->
 forall K g da db annotation body,mv J K g->
 derives K(Eq(rn g(rn f y))(lam annotation body))->derives K(Eq(rn g script)(ArithmeticCapturedBinderRead.script true da db))->
 derives K(read(rename_parameters g(rename_parameters f Q))(rn g(rn f n))(rn g(rn f A))da annotation)->
 derives K(read(rename_parameters g(rename_parameters f Q))(Succ(rn g(rn f n)))(rn g(rn f t))db body)->
 enlarged K(rename_parameters g(rename_parameters f P))(rn g(rn f n))(rn g(rn f D))(rn g(rn f V))(rn g(rn f c))(rn g(rn f j))annotation body(rename_formula g(rename_formula f Z)).

Theorem at_beta G P Q n D y V c j physical A t limit Z (mp:derives G(models P))(mq:derives G(conditions Q))
 (packet:derives G(input P n D y V c j))(actual:derives G(Eq physical(lam A t)))
 (charge:derives G(fixed Q limit n physical y))(go:lambda_return G P Q n D y V c j A t limit Z):derives G Z.
Proof.
 eapply(open_charge G Q limit n physical y Z charge);intros J f script m fee observed0.
 pose proof(m _ actual)as head;cbn[rename_formula]in head;rewrite ArithmeticBinaryConstructors.binary_rename in head.
 assert(rd:derives J(read(rename_parameters f Q)(rn f n)(lam(rn f A)(rn f t))script(rn f y))).
 {eapply ArithmeticFactTransport.transport;[|exact observed0];eqs. }
 pose proof(m _ mq)as cfg;rewrite conditions_rename in cfg.
 pose proof(m _ mp)as bank;rewrite ArithmeticTypedSourceTransfer.models_rename in bank.
 pose proof(m _ packet)as pk;rewrite ArithmeticSourceBinderOffsets.input_ren in pk.
 eapply(ArithmeticCapturedBinderRead.observe J(rename_parameters f Q)true(rn f n)(rn f A)(rn f t)script(rn f y)(rename_formula f Z)cfg rd).
 intros K g da db annotation body more shape script0 left right.
 eapply(signed_endpoint K(rename_parameters g(rename_parameters f P))(rename_parameters g(rename_parameters f Q))
 (rn g(rn f n))(rn g(rn f D))(rn g(rn f y))(rn g(rn f V))(rn g(rn f c))(rn g(rn f j))annotation body _).
 - lift more bank ArithmeticTypedSourceTransfer.models_rename.
 - lift more cfg conditions_rename.
 - lift more pk ArithmeticSourceBinderOffsets.input_ren.
 - exact shape.
 - exact(go J f script m fee K g da db annotation body more shape script0 left right).
Qed.

Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation capacity:=ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation graph:=ArithmeticLiftedPassRows.edge.
Local Abbreviation recorded:=ArithmeticDevelopedFirstFiring.recorded.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.

(** The suffix starts at the parent output, including its actual mark.
    A variable-headed operator would leave the whole kept application
    inert along this suffix and contradict its final lambda. *)
Lemma suffix_guard G p q cap n t l y a m u b z c
 (ready:derives G(ArithmeticLiftedPassStorage.ready p q))(wide:derives G(Le(capacity p)cap))
 (end_bounds:bounds G p m u b)(tail0:recorded G p n t l y a m u b z c)
 (last:derives G(graph p m u b z c))(head:derives G(shape true z))
 (edge:derives G(graph p n t l y a)):derives G(And(Le y cap)(Not(inert cap y))).
Proof.
 apply and_intro;[eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _
 (ArithmeticCheckerFacts.field_bound _ _ _ Shift[_;_;_;y;a]3 edge))|exact wide]|].
 exact(ArithmeticDevelopedKeptFiring.after_first G p q cap n t l y a m u b z c ready wide end_bounds tail0 last head).
Qed.
Lemma kept_guard G cap f x y (bounds0:derives G(And(Le y cap)(Not(inert cap y))))(same:derives G(Eq(app f x)y)):
 derives G(Not(inert cap f)).
Proof.
 apply imp_intro;eapply imp_elim;[apply under;exact(and_right _ _ _ bounds0)|].
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply under;exact same|].
 apply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;eapply left_equality;[apply symmetry;exact same|exact(and_left _ _ _ bounds0)]|apply here].
Qed.
Local Abbreviation srt:=(unary TSort).
Definition excluded_head is_product a b:=if is_product:bool then pi a b else srt a.
Lemma excluded_ren bit a b f:rn f(excluded_head bit a b)=excluded_head bit(rn f a)(rn f b).
Proof. destruct bit;[apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticArgumentPruning.unary_rename]. Qed.
Lemma wrong_type G P Q n D y U B bit a b (mp:derives G(models P))(mq:derives G(conditions Q))
 (typed:derives G(ty P n D y(pi U B)))(same:derives G(Eq y(excluded_head bit a b))):derives G Bot.
Proof.
 eapply(ArithmeticDevelopedSweptClassifier.together G P Q Bot mp mq);intros J f M m cfg incl _.
 pose proof(m _ same)as ee;cbn[rename_formula]in ee;rewrite excluded_ren in ee.
 pose proof(m _ typed)as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tt0.
 assert(head:derives J(ty M(rn f n)(rn f D)(excluded_head bit(rn f a)(rn f b))(pi(rn f U)(rn f B)))).
 {eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f P)M ArithmeticNormalizedProgram.Typing _ incl tt0)];eqs. }
 destruct bit;[exact(ArithmeticTypedSourceFunctionHeads.impossible_product J M _ _ _ _ _ _ cfg head)|exact(ArithmeticTypedSourceFunctionHeads.impossible_sort J M _ _ _ _ _ cfg head)].
Qed.
Lemma impossible_read G P Q n D y U B bit a b phys limit (mp:derives G(models P))(mq:derives G(conditions Q))
 (typed:derives G(ty P n D y(pi U B)))(same:derives G(Eq phys(excluded_head bit a b)))
 (charge:derives G(fixed Q limit n phys y)):derives G Bot.
Proof.
 eapply(open_charge G Q limit n phys y Bot charge);intros J f script m fee rd.
 pose proof(m _ same)as sh;cbn[rename_formula]in sh;rewrite excluded_ren in sh.
 assert(exact_read:derives J(read(rename_parameters f Q)(rn f n)(excluded_head bit(rn f a)(rn f b))script(rn f y))).
 {eapply ArithmeticFactTransport.transport;[|exact rd];eqs. }
 pose proof(m _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in ty0.
 pose proof(m _ mp)as pm;rewrite ArithmeticTypedSourceTransfer.models_rename in pm.
 pose proof(m _ mq)as qm;rewrite conditions_rename in qm.
 destruct bit.
 - eapply(ArithmeticCapturedBinderRead.observe J(rename_parameters f Q)false(rn f n)(rn f a)(rn f b)script(rn f y)Bot qm exact_read).
   intros K g da db left right more shape0 _ _ _.
   pose proof(more _ ty0)as t1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in t1.
   exact(wrong_type K(rename_parameters g(rename_parameters f P))(rename_parameters g(rename_parameters f Q))_ _ _ _ _ true left right
   ltac:(lift more pm ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more qm conditions_rename)t1 shape0).
 - pose(eq0:=ArithmeticRigidReadback.leaf J false _ _ _ _ _ (rn f n)(rn f a)script(rn f y)(normal_model _ _ qm)exact_read).
   exact(wrong_type J(rename_parameters f P)(rename_parameters f Q)_ _ _ _ _ false(rn f a)Zero pm qm ty0(symmetry _ _ _ eq0)).
Qed.
(** A stored application head may itself take a weak step. Keep the
    head's own ReadA/ReadN subrows or the actual weak target and its read. *)
Definition app_return G Q n f x y limit Z:=forall J g script,mv G J g->derives J(Le script(rn g limit))->
 (ArithmeticCapturedApplicationRead.neutral J(rename_parameters g Q)(rn g n)(rn g f)(rn g x)script(rn g y)(rename_formula g Z)ArithmeticCapturedApplicationRead.wrap *
 ArithmeticCapturedApplicationRead.conversion J(rename_parameters g Q)(rn g n)(rn g f)(rn g x)script(rn g y)(rename_formula g Z))%type.
Lemma kept_application G Q n f x physical y limit Z (cfg:derives G(conditions Q))(source:derives G(Eq physical(app f x)))
 (pay:derives G(fixed Q limit n physical y))(go:app_return G Q n f x y limit Z):derives G Z.
Proof.
 eapply(open_charge G Q limit n physical y Z pay);intros J g script m fee rd.
 pose proof(m _ source)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 destruct(go J g script m fee)as [neutral conversion].
 eapply(ArithmeticCapturedApplicationRead.observe J(rename_parameters g Q)(rn g n)(rn g f)(rn g x)script(rn g y)(rename_formula g Z)ltac:(lift m cfg conditions_rename));[|exact neutral|exact conversion].
 eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
Qed.
Definition next G P Q p n t l x b physical mark y a cap subject T D c j limit Z :=
 forall J f bit v,mv G J f->placement J(rr f p)bit v(rn f n)(rn f t)(rn f l)(rn f x)(rn f b)
 (rn f physical)(rn f mark)(rn f y)(rn f a)->
 match bit with
 |None=>lambda_return J(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f subject)(rn f T)(rn f c)(rn f j)(v 7)(v 11)(rn f limit)(rename_formula f Z)
 |Some ArithmeticWorkerBodyParallelProgram.ApplicationHead=>derives J(Not(inert(rn f cap)(app(v 7)(v 11))))->
    app_return J(rename_parameters f Q)(rn f n)(v 7)(v 11)(rn f subject)(rn f limit)(rename_formula f Z)
 |Some _=>unit
 end.
Theorem enter G p q n t l x b k physical mark y a cap P Q D subject T c j limit U B Z
 (ip:derives G(qual p))(qp:derives G(qual q))(inner:derives G(seen p n t l physical mark))
 (parent:derives G(seen q n(app t x)(tag k l b)y a))(guard:derives G(And(Le y cap)(Not(inert cap y))))
 (mp:derives G(models P))(mq:derives G(conditions Q))(packet:derives G(input P n D subject T c j))
 (paid0:derives G(fixed Q limit n physical subject))(product:derives G(Eq T(pi U B)))(go:next G P Q q n t l x b physical mark y a cap subject T D c j limit Z):derives G Z.
Proof.
 eapply(first_parent G p q n t l x b k physical mark y a Z ip qp inner parent).
 intros J f bit v more place;pose(cont:=go J f bit v more place).
 destruct place as [level left right same stamp result tag0 frame];destruct bit as [h|].
 - pose proof(more _ guard)as g0;unfold Not in g0;cbn[rename_formula]in g0;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in g0.
   pose(inert0:=kept_guard J(rn f cap)(ArithmeticWorkerBodyParallelProgram.rigid h(v 7)(v 11))(v 8)(rn f y)g0 result).
   assert(ty0:derives G(ty P n D subject(pi U B)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ packet))];eqs).
   pose proof(more _ ty0)as tp;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tp.
   destruct h.
   + apply false_elim;exact(impossible_read J(rename_parameters f P)(rename_parameters f Q)_ _ _ _ _ false(v 7)(v 11) _ _
     ltac:(lift more mp ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more mq conditions_rename)tp same ltac:(lift more paid0 ArithmeticFusedFixedStandardRead.receipt_ren)).
   + apply false_elim;eapply imp_elim;[exact inert0|apply ArithmeticFusedOccurrenceCopySpineClosed.variable].
     eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(ArithmeticBinaryConstructors.first_bound J TApp(unary TVar(v 7))(v 8))|].
     eapply left_equality;[exact(symmetry _ _ _ result)|exact(and_left _ _ _ g0)].
   + apply false_elim;exact(impossible_read J(rename_parameters f P)(rename_parameters f Q)_ _ _ _ _ true(v 7)(v 11) _ _
     ltac:(lift more mp ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more mq conditions_rename)tp same ltac:(lift more paid0 ArithmeticFusedFixedStandardRead.receipt_ren)).
   + exact(kept_application J(rename_parameters f Q)(rn f n)(v 7)(v 11)(rn f physical)(rn f subject)(rn f limit)(rename_formula f Z)
     ltac:(lift more mq conditions_rename)same ltac:(lift more paid0 ArithmeticFusedFixedStandardRead.receipt_ren)(cont inert0)).
 - eapply(at_beta J(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f subject)(rn f T)(rn f c)(rn f j)(rn f physical)(v 7)(v 11)(rn f limit)(rename_formula f Z)).
   + lift more mp ArithmeticTypedSourceTransfer.models_rename.
   + lift more mq conditions_rename.
   + lift more packet ArithmeticSourceBinderOffsets.input_ren.
   + exact same.
   + lift more paid0 ArithmeticFusedFixedStandardRead.receipt_ren.
   + exact cont.
Qed.

(** Keep the index of the enclosing edge while purchasing the lower row
    in successively extended arithmetic contexts. *)
Record enclosure G n physical:=Enclosure {
 inner_table:nat->term; parent_table:nat->term;
 child:term; child_mark:term; sibling:term; sibling_mark:term; grade:term;
 inner_mark:term; whole:term; whole_mark:term; bound:term;
 inner_valid:derives G(qual inner_table); parent_valid:derives G(qual parent_table);
 inner_edge:derives G(seen inner_table n child child_mark physical inner_mark);
 parent_edge:derives G(seen parent_table n(app child sibling)(tag grade child_mark sibling_mark)whole whole_mark);
 suffix_result:derives G(And(Le whole bound)(Not(inert bound whole)))
}.
Definition move G n phys (w:enclosure G n phys) J f (m:mv G J f):enclosure J(rn f n)(rn f phys).
Proof.
 destruct w as [p q t l x b k mark y a cap ip qp child0 parent0 guard].
 refine(Enclosure J(rn f n)(rn f phys)(rr f p)(rr f q)(rn f t)(rn f l)(rn f x)(rn f b)(rn f k)(rn f mark)(rn f y)(rn f a)(rn f cap) _ _ _ _ _).
 - lift m ip ArithmeticLiftedPassAgreementEffects.valid_ren.
 - lift m qp ArithmeticLiftedPassAgreementEffects.valid_ren.
 - lift m child0 ArithmeticLiftedPassFunctionality.seen_ren.
 - pose proof(m _ parent0)as op;rewrite ArithmeticLiftedPassFunctionality.seen_ren,ArithmeticBinaryConstructors.binary_rename in op;
   unfold tag in op|-*;rewrite !ArithmeticCallSyntax.pair_rename in op;exact op.
 - pose proof(m _ guard)as g;unfold Not in g;cbn[rename_formula]in g;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in g;exact g.
Defined.
Definition response G n phys (w:enclosure G n phys) P Q D y T c j limit Z:=
 next G P Q(parent_table _ _ _ w)n(child _ _ _ w)(child_mark _ _ _ w)(sibling _ _ _ w)(sibling_mark _ _ _ w)
 phys(inner_mark _ _ _ w)(whole _ _ _ w)(whole_mark _ _ _ w)(bound _ _ _ w)y T D c j limit Z.
Lemma proceed G n phys (w:enclosure G n phys) P Q D y T c j limit U B Z (mp:derives G(models P))(mq:derives G(conditions Q))
 (packet:derives G(input P n D y T c j))(pay:derives G(fixed Q limit n phys y))(product:derives G(Eq T(pi U B)))(go:response G n phys w P Q D y T c j limit Z):derives G Z.
Proof.
 destruct w as [p q t l x b k mark out0 a cap ip qp child0 parent0 guard].
 exact(enter G p q n t l x b k phys mark out0 a cap P Q D y T c j limit U B Z ip qp child0 parent0 guard mp mq packet pay product go).
Qed.

(** The remaining consumer sees the endpoint at its actual product type,
    the two charged physical substitutions, and the actual classifier
    component reads/grades. Only the constructor returned by the stored
    outer edge decides which continuation it must discharge. *)
Definition finish G n phys (w:enclosure G n phys) Z:=forall P Q Y D y V c j a t C value cost count script k L H da db U B ca i cb g,
 derives G(models P)->derives G(conditions Q)->derives G(conditions Y)->
 derives G(input P n D y V c j)->derives G(paid Q cost n a t phys y)->derives G(paid Q cost n a C value V)->
 derives G(Le script(it 2202 cost))->derives G(Le(Add count k)script)->derives G(Eq k(ArithmeticCapturedBinderRead.script false da db))->
 derives G(Eq V(pi U B))->derives G(product_data Y n D j L H U B da db ca i cb g)->
 response G n phys w P Q D y V c j(it 2202 cost)Z.
Definition interface:=forall G n phys,enclosure G n phys->formula->Type.
Definition future (I:interface):interface:=fun G n phys w Z=>forall J f (m:mv G J f),
 I J(rn f n)(rn f phys)(move G n phys w J f m)(rename_formula f Z).
Local Abbreviation later2 I:=(future(future I)).
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.

Theorem at_receipts G n phys(w:enclosure G n phys) P Q D arg ann C y V ca i cb j t rawBody h rawType d a value cost count L H Z
 (mp:derives G(models P))(mq:derives G(conditions Q))
 (lower:derives G(relation P(slots n D arg ann C y V ca i cb j)t rawBody h rawType d))(typing:derives G(ty P n D y V))
 (subj:derives G(paid Q cost n a t phys y))(cls:derives G(paid Q cost n a C value V))
 (go:later2 finish G n phys w Z):
 booked G(slots n D arg ann C y V ca i cb j)count L H(it 2202 cost)Z.
Proof.
 pose(packet:=ArithmeticDevelopedParentCallee.endpoint G P(slots n D arg ann C y V ca i cb j)t rawBody h rawType d lower typing).
 intros J f script m fee K g Y k da db U B ca1 i1 cb1 j1 more cfg clock split0 product parts.
 pose(w1:=move G n phys w J f m);pose(w2:=move J(rn f n)(rn f phys)w1 K g more).
 assert(pk:derives G(input P n D y V cb j))by exact packet.
 pose proof(m _ pk)as p0;rewrite ArithmeticSourceBinderOffsets.input_ren in p0.
 pose proof(m _ subj)as sr;rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren in sr.
 pose proof(m _ cls)as cr;rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren in cr.
 pose proof(m _ mp)as pm;rewrite ArithmeticTypedSourceTransfer.models_rename in pm.
 pose proof(m _ mq)as qm;rewrite conditions_rename in qm.
 pose proof(more _ fee)as budget;cbn[rename_formula]in budget;rewrite !ArithmeticTermTowerBounds.iterate_rename in budget.
 pose proof(more _ p0)as p1;rewrite ArithmeticSourceBinderOffsets.input_ren in p1.
 pose proof(more _ sr)as sr1;rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren in sr1.
 pose proof(more _ cr)as cr1;rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren in cr1.
 pose proof(more _ pm)as pm1;rewrite ArithmeticTypedSourceTransfer.models_rename in pm1.
 pose proof(more _ qm)as qm1;rewrite conditions_rename in qm1.
 eapply(proceed K(rn g(rn f n))(rn g(rn f phys))w2 _ _ _ _ _ _ _ _ U B _ pm1 qm1 p1(and_right _ _ _ sr1)product).
 eapply(go J f m K g more);[exact pm1|exact qm1|exact cfg|exact p1|exact sr1|exact cr1|exact budget|exact clock|exact split0|exact product|exact parts].
Qed.
Local Abbreviation purchase:=ArithmeticDevelopedSignedOperandReturn.payment.
Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation packet_prices:=ArithmeticDevelopedPhysicalOperandWorker.prices.
Local Abbreviation stampcount:=ArithmeticFusedSymbolicResidualProduct.actual_count.
Local Abbreviation head_left:=ArithmeticFusedSymbolicResidualProduct.left_after.
Local Abbreviation head_right:=ArithmeticFusedSymbolicResidualProduct.right_after.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Definition at_payment G X peak pass s r d D C ca i cb j total value L H fee (head:exposed G(s 1)total value L H fee)
 placeholder Z (w:enclosure G(s 1)(r 9))
 (bill:purchase G X peak pass s r d D C ca i cb j total value L H fee head placeholder)
 (go:future(later2 finish)G(s 1)(r 9)w Z):purchase G X peak pass s r d D C ca i cb j total value L H fee head Z.
Proof.
 destruct bill as [K B e mid len v b result z h la body rawBody rawType W T Q F0 T0 R0 budget w0 path tick N Dst cost E
 window tables0 deadline nn physical cod model0 copy mb body_fund cod_fund room small limit nb tb operand endpoint literal scope res prev selected fit original larger mn prior0 price cbound _].
 refine(ArithmeticDevelopedSignedOperandReturn.Pay G X peak pass s r d D C ca i cb j total value L H fee head Z
 K B e mid len v b result z h la body rawBody rawType W T Q F0 T0 R0 budget w0 path tick N Dst cost E
 window tables0 deadline nn physical cod model0 copy mb body_fund cod_fund room small limit nb tb operand endpoint literal scope res prev selected fit original larger mn prior0 price cbound _).
 intros J f h1 y d1 V m lr typed subject classifier.
 pose proof(m _ mn)as incl;rewrite ArithmeticTypedSourceTransfer.includes_rename in incl.
 assert(cfg:derives G(conditions Dst))by(field price).
 exact(at_receipts J(rn f(s 1))(rn f(r 9))(move G(s 1)(r 9)w J f m)(rename_parameters f N)(rename_parameters f Dst)(rn f D)
 (rn f z)(rn f(r 2))(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f(r 3))(rn f rawBody)h1(rn f rawType)d1(rn f(r 6))(rn f value)(rn f cost)
 (rn f(stampcount _ _ _ _ _ _ _ head))(rn f(head_left _ _ _ _ _ _ _ head))(rn f(head_right _ _ _ _ _ _ _ head))(rename_formula f Z)
 (and_left _ _ _ (and_right _ _ _ incl))ltac:(lift m cfg conditions_rename)lr typed subject classifier(go J f m)).
Defined.

Definition outer G R P peak pass p d old s r F Copy mark flag x b k y a cap m u l z c
 (scene:fire G R P peak pass p d old s r F)
 (copy:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (edge:derives G(graph p(s 1)(app(callterm s)x)(tag k(callmark s)b)y a))
 (wide:derives G(Le(capacity p)cap))(end_bounds:bounds G p m u l)
 (tail0:recorded G p(s 1)(app(callterm s)x)(tag k(callmark s)b)y a m u l z c)
 (last:derives G(graph p m u l z c))(head:derives G(shape true z)):enclosure G(s 1)(r 9).
Proof.
 pose(inner:=registered_edge G R P peak pass p d old s r F Copy mark flag scene copy post).
 destruct scene as [call links sons frame].
 pose(ready:=ArithmeticLiftedPassInvariant.graphs G(core R P)p(ctrl(dst peak)pass)(ArithmeticUniformSweepSite.enabled call)).
 refine(Enclosure G(s 1)(r 9)(box p)(box p)(callterm s)(callmark s)x b k mark y a cap
 (and_left _ _ _ inner)(and_left _ _ _ inner)(and_right _ _ _ inner)edge _).
 exact(suffix_guard G p(ctrl(dst peak)pass)cap(s 1)(app(callterm s)x)(tag k(callmark s)b)y a m u l z c ready wide end_bounds tail0 last head edge).
Defined.

Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation box0:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation included:=ArithmeticDevelopedQueryInclusion.included.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation rules R:=(ArithmeticDevelopedIndexedRead.rules_at true(ArithmeticFusedSelectedIndexedEndpoint.located Zero Zero Zero)R).
Local Abbreviation at_prices:=ArithmeticDevelopedSignedOperandReturn.at_prices.
Theorem at_source G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o
 R P R1 (inside:included seed R1) peak pass d old s r F Copy mark flag goal
 (gr:derives G(grant X Z P0 w Q U D V T oh th))(loc:derives G(anchor X P0 w N E k c depth uf))
 (caller:derives G(original X N E fn x Ty o))(chosen:derives G(pick(box0 w)c fn))
 (start:bounds G p depth uf l)(stop:bounds G p(s 1)(s 2)(s 4))
 (path:derives G(hist p(key depth uf l)(key(s 1)(s 2)(s 4))))
 (root:derives G(Eq(s 1)(w 3)))(initial:derives G(Eq l(w 6)))
 (alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)(scene:fire G R P peak pass p d old s r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag))
 (type_nf:derives G(nf(obs X)(w 3)V))
 (budget:derives G(ArithmeticDevelopedComponentChecker.price(obs X)(ArithmeticUniformStampObservers.rank_size p)))
 (level:derives G(ArithmeticDevelopedSourcePolicy.depth w))(cut:derives G(Le(Succ c)N))
 (formation:derives G(ArithmeticDevelopedCallerFormation.result(obs X)N E x(o 1)(o 6)(o 7)Ty(o 5)))
 (restore:ArithmeticDevelopedRestoredRead.recovery G(w 3)(w 5)(w 4)V(o 0)(o 1))
 (ux br:term)(copied:derives G(ArithmeticOccurrenceCopyDescent.move(box0 w)c uf(w 6)x(o 12)ux br))
 (arg_start:bounds G p depth ux br)(arg_stop:bounds G p(s 1)(s 3)(s 5))
 (arg_path:derives G(hist p(key depth ux br)(key(s 1)(s 3)(s 5))))
 (rates:at_prices G X Z N E x Ty o s r D V peak pass d(Eq Zero Zero))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (sibling siblingMark outerGrade parent parentMark cap m u lbl z a:term)
 (edge:derives G(graph p(s 1)(app(callterm s)sibling)(tag outerGrade(callmark s)siblingMark)parent parentMark))
 (wide:derives G(Le(capacity p)cap))(end_bounds:bounds G p m u lbl)
 (tail0:recorded G p(s 1)(app(callterm s)sibling)(tag outerGrade(callmark s)siblingMark)parent parentMark m u lbl z a)
 (last:derives G(graph p m u lbl z a))(head:derives G(shape true z))
 (w0:=outer G R P peak pass p d old s r F Copy mark flag sibling siblingMark outerGrade parent parentMark cap m u lbl z a scene cp post edge wide end_bounds tail0 last head)
 (go:later2(later2(later2 finish))G(s 1)(r 9)w0 goal):derives G goal.
Proof.
 eapply(ArithmeticDevelopedSignedOperandReturn.at_source G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o R P R1 inside peak pass d old s r F Copy mark flag goal
 gr loc caller chosen start stop path root initial alg algorithm scene cp type_nf budget level cut formation restore ux br copied arg_start arg_stop arg_path).
 intros J f C ca cb m1 classifier signed formed H g dom cod m2 components K h total value L H0 fee m3 adv exposed0.
 pose(bill:=rates J f C ca cb m1 classifier signed formed H g dom cod m2 components K h total value L H0 fee m3 adv exposed0).
 pose(w1:=move G(s 1)(r 9)w0 J f m1);pose(w2:=move J(rn f(s 1))(rn f(r 9))w1 H g m2).
 pose(w3:=move H(rn g(rn f(s 1)))(rn g(rn f(r 9)))w2 K h m3).
 eapply at_payment with (w:=w3);[exact bill|exact(go J f m1 H g m2 K h m3)].
Qed.

(** Open a registered parent after its offset prefix. The returned left
    and right prefixes have their own source terms and marks. Installing
    an independently checked inner edge on that left endpoint constructs
    exactly the enclosure expected by the receipt consumer. *)
Record prefixed G q n (s:nat->term) y a cap:=Prefixed {
  grid:derives G(qual q);
  pass_at:derives G(seen q n(app(s 0)(s 1))(tag(s 2)(s 3)(s 4))y a);
  later_head:derives G(And(Le y cap)(Not(inert cap y)))
}.
Definition attach G q n s y a cap (parent:prefixed G q n s y a cap) p phys mark
 (ip:derives G(qual p))(left:derives G(seen p n(s 0)(s 3)phys mark)):enclosure G n phys.
Proof.
 destruct parent as [qp swept tail0].
 exact(Enclosure G n phys p q(s 0)(s 3)(s 1)(s 4)(s 2)mark y a cap ip qp left swept tail0).
Defined.
Theorem at_prefix G p q n f x g l b m t a y h cap last_n u lbl z c Z
 (bank:derives G(ArithmeticUniformStampObservers.models p))(ready:derives G(ArithmeticLiftedPassStorage.ready p q))
 (observer:derives G(ArithmeticParallelPassObservation.frame q))
 (src:bounds G p n(app f x)(tag g l b))(dst0:bounds G p m t a)
 (pre:derives G(hist p(key n(app f x)(tag g l b))(key m t a)))(edge:derives G(graph p m t a y h))
 (wide:derives G(Le(capacity p)cap))(last_bounds:bounds G p last_n u lbl)
 (trail:recorded G p m t a y h last_n u lbl z c)(last:derives G(graph p last_n u lbl z c))(head:derives G(shape true z))
 (go:forall J j s,mv G J j->derives J(Eq(rn j t)(app(s 0)(s 1)))->derives J(Eq(rn j a)(tag(s 2)(s 3)(s 4)))->
 bounds J(rr j p)(rn j n)(rn j f)(rn j l)->bounds J(rr j p)(rn j m)(s 0)(s 3)->
 bounds J(rr j p)(rn j n)(rn j x)(rn j b)->bounds J(rr j p)(rn j m)(s 1)(s 4)->
 derives J(hist(rr j p)(key(rn j n)(rn j f)(rn j l))(key(rn j m)(s 0)(s 3)))->
 derives J(hist(rr j p)(key(rn j n)(rn j x)(rn j b))(key(rn j m)(s 1)(s 4)))->
 prefixed J(rr j(box p))(rn j m)s(rn j y)(rn j h)(rn j cap)->derives J(rename_formula j Z)):derives G Z.
Proof.
 pose(after:=suffix_guard G p q cap m t a y h last_n u lbl z c ready wide last_bounds trail last head edge).
 assert(qp:derives G(qual(box p))).
 {apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))|apply and_intro;
 [exact(ArithmeticDevelopedRegisteredBeta.raw_table G p q ready observer)|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))]]. }
 eapply(ArithmeticDevelopedPrefixSweep.located G p(box p)n f x g l b m t a m y h Z bank src dst0 pre edge).
 intros J j s m1 ts ls fl ft xl xt fp xp outer0.
 eapply(go J j s m1 ts ls fl ft xl xt fp xp);constructor;[lift m1 qp ArithmeticLiftedPassAgreementEffects.valid_ren|exact outer0|].
 pose proof(m1 _ after)as guard;unfold Not in guard;cbn[rename_formula]in guard;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in guard;exact guard.
Qed.
End ArithmeticDevelopedSignedEnclosingReturn.
Print Assumptions ArithmeticDevelopedSignedEnclosingReturn.first_parent.
Print Assumptions ArithmeticDevelopedSignedEnclosingReturn.at_beta.
Print Assumptions ArithmeticDevelopedSignedEnclosingReturn.at_receipts.
Print Assumptions ArithmeticDevelopedSignedEnclosingReturn.at_source.
Print Assumptions ArithmeticDevelopedSignedEnclosingReturn.at_prefix.
