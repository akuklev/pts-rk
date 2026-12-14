(** Follow the stored operator's counted path under the enclosing application.
    The whole application's subject script then books the substitution of the
    read sibling into the read body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticHeadApplicationModels ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds ArithmeticHeadApplicationSetup ArithmeticHeadApplicationSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticHeadPathProgram ArithmeticHeadPathReadbackSyntax ArithmeticFusedFixedHeadRead
 ArithmeticFusedCopiedFactorRead ArithmeticDevelopedPhysicalOperandJoint ArithmeticFusedCalleeReceipt ArithmeticFusedDirectSortRead ArithmeticNeutralClassifierReadback
 ArithmeticTypedSourcePackets ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedFixedStandardRead
 ArithmeticDevelopedEnclosingSuffix ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedSignedEnclosingReturn ArithmeticLiftedPassAgreementEffects
 ArithmeticWorkerBodyParallelProgram ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticCapturedBinderRead
 ArithmeticNormalizedApplicationOrigin ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticCapturedBinderRows ArithmeticCapturedLiteralEntry ArithmeticTypedSourceTransfer ArithmeticFusedReturnGradeInduction
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedHigherCalleeHistory ArithmeticSourceBinderOffsets ArithmeticFusedZeroHead ArithmeticHereditaryNormalSyntax
 ArithmeticCapturedBetaEndpoint ArithmeticDevelopedRootProductSquare ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds
 ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCountedModelCarrier ArithmeticPositiveMonotonicity ArithmeticSuccessorDeductions
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCapturedApplicationRead
 ArithmeticFusedPaidReadReturn ArithmeticTypedEnvironmentSyntax ArithmeticPrefixRules ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticCallBounds ArithmeticWeakBetaView ArithmeticNormalizedInversion ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCapturedBinderRead.
Module ArithmeticDevelopedEnclosingSubject.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation path:=ArithmeticHeadPathProgram.fact. Local Abbreviation head:=ArithmeticHeadPathProgram.model.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation norm:=ArithmeticNormalizedFacts.model.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation room:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation residual Q:=(ArithmeticHeadPathReadbackSyntax.result(normal_bound Q)(normal_table Q)).
Local Abbreviation tag:=ArithmeticHeadApplicationParameters.HeadApplicationParameters.
Local Abbreviation lim:=ArithmeticHeadApplicationBounds.limit. Local Abbreviation models0:=ArithmeticHeadApplicationModels.package.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement.
Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Local Opaque ArithmeticTermTowerBounds.iterate.

(** Keep the original count and the whole read's own normal table. *)
Lemma under_argument G Q W R N T P H n fn a j u d end0
 (mq:derives G(conditions Q))(mr:derives G(model W R(Succ W)))(mn:derives G(norm N R(Succ W)T(Succ N)))
 (mh:derives G(head P T(Succ N)H))(scope:derives G(fact R(Succ W)Scope[n;a]))
 (edge:derives G(path P H n fn j u))(whole:derives G(read Q n(app fn a)d end0)):
 derives G(residual Q n(app u a)j d end0).
Proof.
 pose(p:=tag N T R W P H Zero Zero).
 pose(result:=ArithmeticHeadApplicationModels.construct G p n fn j u a mn mh edge scope).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact result];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(f:=fun i:nat=>2+i);
 pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(ArithmeticHeadApplicationModels.storage p)F);pose(e:=here K F)end.
 rewrite ArithmeticHeadPathReadbackSyntax.result_rename,ArithmeticBinaryConstructors.binary_rename.
 pose(p1:=ArithmeticHeadApplicationParameters.rename_parameters f p).
 pose proof(m _ whole)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rd.
 eapply(ArithmeticFusedFixedHeadRead.forward J(rename_parameters f Q)(rn f W)(rn f R)(lim p1)(Var 1)(lim p1)(Var 0)
   (rn f n)(app(rn f fn)(rn f a))(rn f j)(app(rn f u)(rn f a))(rn f d)(rn f end0)).
 - lift m mq conditions_rename.
 - lift m mr model_rename.
 - exact(and_left _ _ _ e).
 - exact(and_left _ _ _ (and_right _ _ _ e)).
 - exact(and_right _ _ _ (and_right _ _ _ e)).
 - exact rd.
Qed.

(** Allocate one observer large enough for the actual operator path and
    the sibling read. The path observer need not cover the whole read. *)
Theorem along G Q P H V K n fn a j u d end0 h z
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (mh:derives G(head V(normal_table P)(Succ(normal_bound P))H))(edge:derives G(path V H n fn j u))
 (sibling:derives G(read K n a h z))(whole:derives G(read Q n(app fn a)d end0)):
 derives G(residual Q n(app u a)j d end0).
Proof.
 pose(b:=ArithmeticFusedZeroSelection.sum[syntax_bound P;normal_bound P;ArithmeticReadbackScopeBounds.limit(syntax_bound K)(normal_bound K)]).
 eapply(ArithmeticSourceModelWitnesses.with_model G b _);intros J f R N T A more _ _ _ _ my.
 pose(Y:=ArithmeticTypedModelSyntax.instance(rn f b)R N T A).
 pose(P1:=rename_parameters f P);pose(K1:=rename_parameters f K).
 assert(bp:derives J(Le(syntax_bound P1)(syntax_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];apply(more(Le(syntax_bound P)b));unfold b;ArithmeticFusedZeroSelection.pick. }
 assert(bn:derives J(Le(normal_bound P1)(normal_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];apply(more(Le(normal_bound P)b));unfold b;ArithmeticFusedZeroSelection.pick. }
 assert(cap:derives J(Le(ArithmeticReadbackScopeBounds.limit(syntax_bound K1)(normal_bound K1))(syntax_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover].
   change(derives J(Le(ArithmeticReadbackScopeBounds.limit(rn f(syntax_bound K))(rn f(normal_bound K)))(rn f b))).
   rewrite <-ArithmeticReadbackScopeBounds.limit_rename;apply(more(Le(ArithmeticReadbackScopeBounds.limit(syntax_bound K)(normal_bound K))b)).
   unfold b;ArithmeticFusedZeroSelection.pick. }
 pose(k1:=ltac:(lift more mk conditions_rename):derives J(conditions K1)).
 assert(sc:derives J(fact(syntax_table Y)(Succ(syntax_bound Y))Scope[rn f n;rn f a])).
 { exact(ArithmeticReadbackScopes.scoped J ArithmeticReadbackScopeSyntax.NormalRead false _ _ _ _ _ _ (rn f n)(rn f a)(rn f h)(rn f z)
    cap(original_model _ _ k1)(original_model _ _ my)(normal_model _ _ k1)ltac:(lift more sibling ArithmeticTypedSourcePackets.read_rename)). }
 pose(p1:=ltac:(lift more mp conditions_rename):derives J(conditions P1)).
 pose(old:=ArithmeticModelCarrier.original_included _ _ _ _ _ bp(original_model _ _ p1)(original_model _ _ my)).
 pose(incl:=ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalizedProgram.program _ _ _ _ _ _ _ _ bn
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ bp)old(normal_model _ _ p1)(normal_model _ _ my)).
 eapply ex_elim;[exact(ArithmeticHeadPathProgram.exists_model J(rn f V)(normal_table Y)(Succ(normal_bound Y)))|].
 match goal with |-derives (?F::?B) _=>pose(J1:=F::B);pose(m:=ArithmeticSourceModelWitnesses.under_binder J F);
 pose(head1:=and_right _ _ _ (here B F))end.
 pose(fg:=fun i=>S(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more m).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticHeadPathReadbackSyntax.result_rename,
 ArithmeticBinaryConstructors.binary_rename.
 pose(P2:=rename_parameters S Y).
 assert(hh:derives J1(head(rn S(rn f V))(normal_table P2)(Succ(normal_bound P2))(Var 0)))by exact head1.
 rewrite rename_term_comp in hh.
 pose(path1:=ArithmeticCountedModelCarrier.head J1(rn fg V)(rn fg H)(rn fg(normal_bound P))(rn fg(normal_table P))
  (rn fg V)(Var 0)(normal_bound P2)(normal_table P2)(rn fg n)(rn fg fn)(rn fg j)(rn fg u)(reflexive _ _)
  ltac:(pose proof(m _ bn)as z1;change(derives J1(Le(rn S(rn f(normal_bound P)))(normal_bound P2)))in z1;rewrite rename_term_comp in z1;exact z1)
  ltac:(pose proof(m _ incl)as z1;rewrite ArithmeticPositiveMonotonicity.included_rename in z1;
    change(derives J1(ArithmeticPositiveMonotonicity.included(rn S(rn f(normal_table P)))(normal_table P2)(Succ(rn S(rn f(normal_bound P))))))in z1;
    rewrite !rename_term_comp in z1;exact z1)
  ltac:(lift both mh ArithmeticHeadPathProgram.model_rename)hh ltac:(lift both edge ArithmeticHeadPathProgram.fact_rename)).
 pose proof(m _ sc)as sc1;rewrite fact_rename in sc1;cbn[map]in sc1;rewrite !rename_term_comp in sc1.
 pose proof(both _ whole)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rd.
 exact(under_argument J1(rename_parameters fg Q)(syntax_bound P2)(syntax_table P2)(normal_bound P2)(normal_table P2)(rn fg V)(Var 0)
  (rn fg n)(rn fg fn)(rn fg a)(rn fg j)(rn fg u)(rn fg d)(rn fg end0)ltac:(lift both mq conditions_rename)
  (original_model _ _ ltac:(lift m my conditions_rename))(normal_model _ _ ltac:(lift m my conditions_rename))hh sc1 path1 rd).
Qed.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation exb:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition beta_fields Q n a b j d y raw h:=And(Le(Add j(Succ h))d)(row Q n Zero a b raw h y).
Definition beta Q n a b j d y:=exb 2(normal_bound Q)
 (beta_fields(up_parameters 2 Q)(up 2 n)(up 2 a)(up 2 b)(up 2 j)(up 2 d)(up 2 y)(Var 1)(Var 0)).
Lemma beta_fields_ren Q n a b j d y x h f:rename_formula f(beta_fields Q n a b j d y x h)=
 beta_fields(rename_parameters f Q)(rn f n)(rn f a)(rn f b)(rn f j)(rn f d)(rn f y)(rn f x)(rn f h).
Proof. unfold beta_fields;cbn[rename_formula rename_term];rewrite ArithmeticCapturedBinderRows.row_ren;reflexivity. Qed.
Lemma beta_fields_sub Q n a b j d y x h f:subst_formula f(beta_fields Q n a b j d y x h)=
 beta_fields(subst_parameters f Q)(subst_term f n)(subst_term f a)(subst_term f b)(subst_term f j)(subst_term f d)(subst_term f y)(subst_term f x)(subst_term f h).
Proof. unfold beta_fields;cbn[subst_formula subst_term];rewrite ArithmeticDevelopedPhysicalOperandPredecessor.row_sub;reflexivity. Qed.
Lemma beta_ren Q n a b j d y f:rename_formula f(beta Q n a b j d y)=beta(rename_parameters f Q)(rn f n)(rn f a)(rn f b)(rn f j)(rn f d)(rn f y).
Proof. unfold beta;rewrite ArithmeticBoundedClauseSyntax.block_rename,beta_fields_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G Q n a b j d y x h (fee0:derives G(Le(Add j(Succ h))d))(r:derives G(row Q n Zero a b x h y)):
 derives G(beta Q n a b j d y).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>h|_=>x end)).
 - intros [|[|i]] size;try lia;first[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1(and_right _ _ _ r))|
   exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2(and_right _ _ _ r))].
 - rewrite beta_fields_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Lemma open_beta G Q n a b j d y Z (bet:derives G(beta Q n a b j d y))(go:forall J f x h,mv G J f->
 derives J(Le(Add(rn f j)(Succ h))(rn f d))->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f a)(rn f b)x h(rn f y))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact bet];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?K) _=>eapply(go _ (fun i:nat=>2+i)(Var 1)(Var 0));
 [apply ArithmeticSourceModelWitnesses.under_block|exact(and_left _ _ _ (here K A))|exact(and_right _ _ _ (here K A))]end.
Qed.

Lemma at_redex G Q n A b a j k d y (mq:derives G(conditions Q))(cost:derives G(Le(Add j k)d))
 (rd:derives G(read Q n(app(lam A b)a)k y)):derives G(beta Q n a b j d y).
Proof.
 eapply(ArithmeticCapturedApplicationRead.observe G Q n(lam A b)a k y _ mq rd).
 - intros J f dh dk U V more _ _ operator _;rewrite ArithmeticBinaryConstructors.binary_rename in operator.
   apply false_elim;eapply ArithmeticNormalizedInversion.atomic_no_lambda;[apply normal_model;lift more mq conditions_rename|exact operator].
 - intros J f w h raw more layout weak rr;rewrite ArithmeticBinaryConstructors.binary_rename in weak.
   rewrite beta_ren;apply(pack J(rename_parameters f Q)(rn f n)(rn f a)(rn f b)(rn f j)(rn f d)(rn f y)raw h).
   + eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact(and_right _ _ _ (ArithmeticCapturedApplicationRead.smaller J(rn f k)w h layout))|exact(more _ cost)].
   + apply and_intro;[eapply ArithmeticWeakBetaView.beta_view;[apply normal_model;lift more mq conditions_rename|exact weak]|exact rr].
Qed.

Theorem at_path G Q P H V K n fn a j A b d y h z
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (mh:derives G(head V(normal_table P)(Succ(normal_bound P))H))(edge:derives G(path V H n fn j(lam A b)))
 (sibling:derives G(read K n a h z))(whole:derives G(read Q n(app fn a)d y)):derives G(beta Q n a b j d y).
Proof.
 pose(rem:=along G Q P H V K n fn a j(lam A b)d y h z mq mp mk mh edge sibling whole).
 eapply ex_elim;[exact rem|];unfold shift_formula;rewrite beta_ren.
 match goal with |-derives (?F::?K0) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(J:=F::K0);pose(r:=and_right _ _ _ (here K0 F))end.
 eapply(at_redex J(rename_parameters S Q)(rn S n)(rn S A)(rn S b)(rn S a)(rn S j)(Var 0)(rn S d)(rn S y));
 [lift m mq conditions_rename|exact(and_left _ _ _ r)|].
 assert(last:derives J(read(rename_parameters S Q)(rn S n)(rn S(app(lam A b)a))(Var 0)(rn S y)))by exact(and_right _ _ _ r).
 rewrite !ArithmeticBinaryConstructors.binary_rename in last;exact last.
Qed.

Lemma widen G Q n a b j d bound y (r:derives G(beta Q n a b j d y))(le:derives G(Le d bound)):
 derives G(beta Q n a b j bound y).
Proof.
 eapply(open_beta G Q n a b j d y _ r);intros J f x h more cost row0;rewrite beta_ren.
 eapply pack;[exact(transitive _ _ _ _ cost(more _ le))|exact row0].
Qed.

Theorem at_charge G Q P H V K n fn a j A b bound y h z whole
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (mh:derives G(head V(normal_table P)(Succ(normal_bound P))H))(edge:derives G(path V H n fn j(lam A b)))
 (sibling:derives G(read K n a h z))(same:derives G(Eq(app fn a)whole))(charge:derives G(fee Q bound n whole y)):
 derives G(beta Q n a b j bound y).
Proof.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G Q bound n whole y _ charge).
 intros J f d more limit rd;rewrite beta_ren.
 pose proof(more _ same)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(eq1:=symmetry _ _ _ eq0).
 assert(whole_read:derives J(read(rename_parameters f Q)(rn f n)(app(rn f fn)(rn f a))d(rn f y)))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 pose proof(more _ edge)as p1;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in p1.
 eapply widen;[|exact limit].
 exact(at_path J(rename_parameters f Q)(rename_parameters f P)(rn f H)(rn f V)(rename_parameters f K)
  (rn f n)(rn f fn)(rn f a)(rn f j)(rn f A)(rn f b)d(rn f y)(rn f h)(rn f z)
  ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more mk conditions_rename)
  ltac:(lift more mh ArithmeticHeadPathProgram.model_rename)p1 ltac:(lift more sibling ArithmeticTypedSourcePackets.read_rename)whole_read).
Qed.

(** The raw redex body may reduce. Forward substitution interchange uses
    its actual read and the sibling's read, together with the residual
    subject read obtained after the counted enclosing beta. *)
Theorem at_components G R P K v n a z da rawB b db j d y
 (mr:derives G(conditions R))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (size:derives G(bounds P(it 1150 v)))(fund:derives G(room v K))(limit:derives G(Le d(it 2352 v)))(end_bound:derives G(Le y(it 2352 v)))
 (sibling:derives G(read P n a da z))(body:derives G(read P(Succ n)rawB db b))
 (actual:derives G(beta R n a rawB j d y)):derives G(paid K(it 3054 v)n z b y).
Proof.
 eapply(open_beta G R n a rawB j d y _ actual);intros J f x h more remaining rows.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose(P1:=rename_parameters f P);pose(R1:=rename_parameters f R);pose(K1:=rename_parameters f K).
 pose(mr1:=ltac:(lift more mr conditions_rename):derives J(conditions R1)).
 pose proof(more _ size)as fit;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in fit.
 pose proof(more _ limit)as lim1;cbn[rename_formula]in lim1;rewrite ArithmeticTermTowerBounds.iterate_rename in lim1.
 pose proof(more _ end_bound)as eb;cbn[rename_formula]in eb;rewrite ArithmeticTermTowerBounds.iterate_rename in eb.
 pose(rd:=and_right _ _ _ rows).
 eapply(ArithmeticFusedCopiedFactorRead.at_reads J P1 K1(syntax_bound R1)(syntax_table R1)(rn f v)(rn f n)
  (rn f a)(rn f z)(rn f da)(rn f rawB)(rn f b)(rn f db)x(rn f y)_ h
  ltac:(lift more mp conditions_rename)ltac:(lift more mk conditions_rename)ltac:(lift more fund ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
  fit ltac:(lift more sibling ArithmeticTypedSourcePackets.read_rename)ltac:(lift more body ArithmeticTypedSourcePackets.read_rename)
  (original_model _ _ mr1)(and_left _ _ _ rows)(ArithmeticDevelopedPhysicalOperandJoint.counted J R1(rn f n)x h(rn f y)mr1 rd)).
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor;eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact remaining]|exact lim1].
 - exact eb.
Qed.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation packet:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation parts:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation against:=ArithmeticDevelopedEnclosingPayment.comparison.
Local Abbreviation returned:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation rule M n D fn z T o:=(ArithmeticNormalizedApplicationOrigin.parts M n D fn z T
  (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 6)(o 7)(o 8)).
Local Abbreviation walk:=ArithmeticDevelopedEnclosingSuffix.walk.
Local Abbreviation carrier:=ArithmeticDevelopedEnclosingSuffix.carrier.

Definition finish G M N n D z T o ann body i j grade y bound Z:=forall J f raw h,mv G J f->
 derives J(Le raw(rn f bound))->derives J(Le h(rn f bound))->
 derives J(returned(rename_parameters f M)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
  (rn f ann)(rn f body)(rn f i)(rn f j)(rn f grade)raw h(rn f y))->derives J(rename_formula f Z).

(** The one outstanding body row in EnclosingPayment comes from the
    physical subject. Its endpoint and the enclosing result agree literally. *)
Theorem at_booked G M N P Y K n D fn z T o endpoint V c grade ann body L H U B da db ca i cb j y bound Z
 (mm:derives G(conditions M))(my:derives G(conditions Y))(mk:derives G(conditions K))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))(room0:derives G(price K M))
 (typed:derives G(packet P n D endpoint V c grade))(shape:derives G(Eq endpoint(lam ann body)))(prod:derives G(Eq V(pi U B)))
 (signed:derives G(parts Y n D grade L H U B da db ca i cb j))(parent:derives G(rule M n D fn z T o))
 (aligned:derives G(And(Eq U(o 0))(Eq B(o 1))))(nz:derives G(ArithmeticHereditaryNormalSyntax.normal M n z))
 (ih:derives G(prior M N grade))(subj:derives G(paid K bound n z body y))
 (go:finish G M N n D z T o ann body i j grade y bound Z):derives G Z.
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G K bound n z body y Z subj).
 intros J f raw h more br bh booked.
 pose proof(more _ shape)as shape1;cbn[rename_formula]in shape1;rewrite ArithmeticBinaryConstructors.binary_rename in shape1.
 pose proof(more _ prod)as prod1;cbn[rename_formula]in prod1;rewrite ArithmeticBinaryConstructors.binary_rename in prod1.
 eapply(go J f raw h more br bh).
 exact(ArithmeticDevelopedEnclosingPayment.at_application J(rename_parameters f M)(rename_parameters f P)(rename_parameters f Y)
 (rename_parameters f K)(rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f z)(rn f T)(rr f o)(rn f endpoint)(rn f V)(rn f c)(rn f grade)(rn f ann)(rn f body)
 (rn f L)(rn f H)(rn f U)(rn f B)(rn f da)(rn f db)(rn f ca)(rn f i)(rn f cb)(rn f j)raw h(rn f y)
 ltac:(lift more mm conditions_rename)ltac:(lift more my conditions_rename)ltac:(lift more mk conditions_rename)
 ltac:(lift more pm ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more ym ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift more km ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more room0 ArithmeticFusedSymbolicLambdaReturn.price_ren)
 ltac:(lift more typed ArithmeticSourceBinderOffsets.input_ren)shape1 prod1 ltac:(lift more signed ArithmeticDevelopedEnclosingPayment.parts_ren)
 ltac:(lift more parent ArithmeticNormalizedApplicationOrigin.parts_ren)(more _ aligned)ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename)
 booked ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.

Definition fields n a h z:=ArithmeticFusedZeroSelection.sum[n;a;h;z].
Definition response G M N n D z T o y endpoint count limit i j grade bound Z:=forall J f dl dr ann body,mv G J f->
 derives J(Eq(rn f endpoint)(lam ann body))->derives J(And(Le(Add(rn f count)(Succ dl))(rn f limit))(Le(Add(rn f count)(Succ dr))(rn f limit)))->
 finish J(rename_parameters f M)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
   ann body(rn f i)(rn f j)(rn f grade)(rn f y)(rn f bound)(rename_formula f Z).

(** Apply the enclosing return induction to the actual kept parent. The whole
    parent's charged read is taken at its actual output. *)
Theorem at_parent G X N P Y K S0 R q v n D fn child mark z phys mark1 whole mark2 T o
 H0 d start rem endpoint cnt rawA rawB last atom V c grade L H U B da db ca i cb j script y cap Z
 (M:=obs X)(b:=fields n(v 8)(o 8)z)
 (mm:derives G(conditions M))(my:derives G(conditions Y))(mk:derives G(conditions K))(ms:derives G(conditions S0))(mr:derives G(conditions R))
 (pm:derives G(inc P M))(ym:derives G(inc Y M))(km:derives G(inc K M))(room0:derives G(price K M))
 (bs:derives G(Le(it 164 b)(syntax_bound S0)))(bn:derives G(Le(it 164 b)(normal_bound S0)))
 (small:derives G(bounds S0(it 1150 cap)))(cash:derives G(room cap K))(limit:derives G(Le script(it 2352 cap)))(end_bound:derives G(Le y(it 2352 cap)))
 (ok:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(actual:place G q kept v n child mark z(o 12)phys mark1 whole mark2)
 (table:derives G(head(carrier S0)(normal_table S0)(Succ(normal_bound S0))H0))
 (route:walk G S0 H0 n phys d start rem endpoint cnt(lam rawA rawB)last atom)(whole_read:derives G(fee R script n whole y))
 (typed:derives G(packet P n D endpoint V c grade))(prod:derives G(Eq V(pi U B)))(signed:derives G(parts Y n D grade L H U B da db ca i cb j))
 (source:derives G(orig X n D fn z T o))(compare:against G M n V L H(o 0)(o 1))(old:derives G(prior M N(o 9)))
 (go:response G M N n D z T o y endpoint(Succ cnt)d i j grade(it 3054 cap)Z):derives G Z.
Proof.
 pose(rule0:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ source).
 pose(sr:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z T o(v 8)(v 10)mm source ok
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 assert(arg:derives G(read S0 n(v 8)(o 8)z))by exact(ArithmeticFusedPaidReadReturn.recover G M S0 b n(v 8)(o 8)z mm ms bs bn
  ltac:(unfold b,fields;ArithmeticFusedZeroSelection.pick)ltac:(unfold b,fields;ArithmeticFusedZeroSelection.pick)
  ltac:(unfold b,fields;ArithmeticFusedZeroSelection.pick)ltac:(unfold b,fields;ArithmeticFusedZeroSelection.pick)sr).
 pose(nz:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode n fn z mm(and_left _ _ _ (and_left _ _ _ source))).
 pose(matched:=ArithmeticDevelopedEnclosingPayment.align G Y M n D V grade L H U B da db ca i cb j(o 0)(o 1)my mm prod signed compare).
 pose(ih:=and_right _ _ _ (ArithmeticDevelopedEnclosingPayment.at_registered G X Y N n D fn z T o V grade L H U B da db ca i cb j
  mm my ym source prod signed compare old)).
 pose(term_eq:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ actual).
 pose(parent_eq:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ actual).
 assert(eq0:derives G(Eq(app phys(v 8))whole)).
 { eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact term_eq|apply eq_reflexivity]|exact parent_eq]. }
 destruct route as [actual_path operator_cost tail].
 pose(receipt:=at_charge G R S0 H0(carrier S0)S0 n phys(v 8)(Succ cnt)rawA rawB script y(o 8)z whole mr ms ms table actual_path arg eq0 whole_read).
 pose(terminal:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tail))).
 eapply(ArithmeticCapturedBinderRead.observe G S0 true n rawA rawB last endpoint Z ms terminal).
 intros J f dl dr ann body more sh layout left right.
 pose proof(more _ small)as size;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in size.
 pose proof(more _ limit)as sizeR;cbn[rename_formula]in sizeR;rewrite ArithmeticTermTowerBounds.iterate_rename in sizeR.
 pose proof(more _ end_bound)as sizeY;cbn[rename_formula]in sizeY;rewrite ArithmeticTermTowerBounds.iterate_rename in sizeY.
 pose(book:=at_components J(rename_parameters f R)(rename_parameters f S0)(rename_parameters f K)(rn f cap)(rn f n)(rn f(v 8))(rn f z)(rn f(o 8))
  (rn f rawB)body dr(Succ(rn f cnt))(rn f script)(rn f y)ltac:(lift more mr conditions_rename)ltac:(lift more ms conditions_rename)
  ltac:(lift more mk conditions_rename)size ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren)sizeR sizeY
  ltac:(lift more arg ArithmeticTypedSourcePackets.read_rename)right ltac:(lift more receipt beta_ren)).
 pose proof(more _ prod)as pr;cbn[rename_formula]in pr;rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 pose proof(more _ operator_cost)as oc;cbn[rename_formula rename_term]in oc.
 pose(sm:=ArithmeticCapturedBinderRows.scripts J true(rn f last)dl dr layout).
 assert(bound0:derives J(And(Le(Add(Succ(rn f cnt))(Succ dl))(rn f d))(Le(Add(Succ(rn f cnt))(Succ dr))(rn f d)))).
 { apply and_intro;eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact(and_left _ _ _ sm)|exact oc|
   apply ArithmeticAdditionOrder.right_monotone;exact(and_right _ _ _ sm)|exact oc]. }
 pose(done0:=go J f dl dr ann body more sh bound0);rewrite ArithmeticTermTowerBounds.iterate_rename in done0.
 exact(at_booked J(rename_parameters f M)(rename_parameters f N)(rename_parameters f P)(rename_parameters f Y)(rename_parameters f K)
  (rn f n)(rn f D)(rn f fn)(rn f z)(rn f T)(rr f o)(rn f endpoint)(rn f V)(rn f c)(rn f grade)ann body(rn f L)(rn f H)(rn f U)(rn f B)
  (rn f da)(rn f db)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f y)(it 3054(rn f cap))(rename_formula f Z)
 ltac:(lift more mm conditions_rename)ltac:(lift more my conditions_rename)ltac:(lift more mk conditions_rename)
 ltac:(lift more pm ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more ym ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift more km ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more room0 ArithmeticFusedSymbolicLambdaReturn.price_ren)
 ltac:(lift more typed ArithmeticSourceBinderOffsets.input_ren)sh pr ltac:(lift more signed ArithmeticDevelopedEnclosingPayment.parts_ren)
 ltac:(lift more rule0 ArithmeticNormalizedApplicationOrigin.parts_ren)(more _ matched)ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)book done0).
Qed.
End ArithmeticDevelopedEnclosingSubject.
Print Assumptions ArithmeticDevelopedEnclosingSubject.under_argument.
Print Assumptions ArithmeticDevelopedEnclosingSubject.along.
Print Assumptions ArithmeticDevelopedEnclosingSubject.at_redex.
Print Assumptions ArithmeticDevelopedEnclosingSubject.at_path.
Print Assumptions ArithmeticDevelopedEnclosingSubject.at_charge.
Print Assumptions ArithmeticDevelopedEnclosingSubject.at_components.
Print Assumptions ArithmeticDevelopedEnclosingSubject.at_booked.
Print Assumptions ArithmeticDevelopedEnclosingSubject.at_parent.
