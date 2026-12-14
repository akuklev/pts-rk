(** Pay the next application inside the actual selected sibling. Its source
    typing rules out a simultaneous hit on both variables. The enclosing
    child read and the sibling's own declaration supply all term evidence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticFusedCalleeReceipt ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingArgumentOrigin
 ArithmeticBinderSkeletonCertified ArithmeticFusedLambdaComponents ArithmeticFusedZeroHead ArithmeticFusedZeroSelection ArithmeticFusedCalleeReadNormal
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticTypedLiftFresh
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFactTransport ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticCapturedBetaEndpoint ArithmeticFusedCompactVariableOrigin ArithmeticAdditionOrder ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEnclosingSiblingCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation vt:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.
Local Abbreviation reserve:=ArithmeticDevelopedEnclosingVariablePayment.reserve. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition funding Q R P n V i u:=let v:=base n V i u in let w:=reserve Q V in
 And(And(Le(it 306 v)(syntax_bound Q))(Le(it 306 v)(normal_bound Q)))
 (And(And(Le(it 306 w)(syntax_bound R))(Le(it 306 w)(normal_bound R)))(price P(cap Q(normal_bound R)))).
Lemma funding_ren Q R P n V i u f:rename_formula f(funding Q R P n V i u)=
 funding(rename_parameters f Q)(rename_parameters f R)(rename_parameters f P)(rn f n)(rn f V)(rn f i)(rn f u).
Proof. unfold funding,price;cbn[rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename,ArithmeticDevelopedEnclosingVariablePayment.base_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren;reflexivity. Qed.

Theorem at_radius G P k n V b y (p:derives G(paid P k n V b y)):derives G(paid P(normal_bound P)n V b y).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G P k n V b y _ p);intros J f raw0 d more _ _ pair.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren.
 pose(r:=and_right _ _ _ pair).
 exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ raw0 d(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 r)
 (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 r)pair).
Qed.

Theorem at_application G M Q0 Q R P n D A i u T V raw0 d (b:=app(vt i)u)(v:=base n V i u)
 (mm:derives G(conditions M))(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mp:derives G(conditions P))
 (seen:derives G(rd Q0 n raw0 d V))(typed:derives G(ty M(Succ n)(xt D A)b T))(nb:derives G(nf M(Succ n)b))
 (tree:derives G(pure(normal_bound M)u))(nl:derives G(Not(lambda u)))(cash:derives G(funding Q R P n V i u)):purchase G P n V b.
Proof.
 pose(c:=and_left _ _ _ cash);pose(w:=and_left _ _ _ (and_right _ _ _ cash));pose(k:=and_right _ _ _ (and_right _ _ _ cash)).
 assert(h:derives G(Le(it 128 v)(it 306 v)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 pose(nv:=ArithmeticFusedCalleeReadNormal.from_read G Q0 Q v n raw0 d V mq0 mq
 (transitive _ _ _ _ h(and_left _ _ _ c))(transitive _ _ _ _ h(and_right _ _ _ c))
 ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)seen).
 pose(nu:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode(Succ n)(vt i)u mm nb).
 pose(hard:=ArithmeticDevelopedEnclosingArgumentOrigin.at_nonlambda G Q M Q R(Succ n)(xt D A)n V i u T mm mq typed nu nl).
 intros Z use;eapply(ArithmeticDevelopedEnclosingVariablePayment.at_call G Q M Q R P n V i u Z mq mm mq mr mp nv nb tree
 (and_left _ _ _ c)(and_right _ _ _ c)(and_left _ _ _ w)(and_right _ _ _ w)k hard).
 intros J f y more sub;apply(use J f y more);apply(at_radius _ _ _ _ _ _ _ sub).
Qed.

Theorem at_literal G M Q0 Q R P n D z A i u T V raw0 d (b:=app(vt i)u)
 (mm:derives G(conditions M))(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mp:derives G(conditions P))
 (seen:derives G(rd Q0 n raw0 d V))(typed:derives G(ty M n D z T))(nz:derives G(nf M n z))(shape:derives G(Eq z(lam A b)))
 (tree:derives G(pure(normal_bound M)u))(nl:derives G(Not(lambda u)))(cash:derives G(funding Q R P n V i u)):purchase G P n V b.
Proof.
 assert(zt:derives G(ty M n D(lam A b)T))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 assert(zn:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 intros Z use;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5(normal_bound M));[|exact(ArithmeticFusedLambdaComponents.expose G M n D A b T mm zt zn)].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(f:=fun i=>5+i);pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G(normal_bound M)F);pose(decl:=here C F)end.
 assert(st:derives J(ty(rename_parameters f M)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f b)(Var 4)))by(field decl).
 assert(sn:derives J(nf(rename_parameters f M)(Succ(rn f n))(rn f b)))by(field decl).
 unfold b in st,sn;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in st,sn.
 eapply(at_application J(rename_parameters f M)(rename_parameters f Q0)(rename_parameters f Q)(rename_parameters f R)(rename_parameters f P)
  (rn f n)(rn f D)(rn f A)(rn f i)(rn f u)(Var 4)(rn f V)(rn f raw0)(rn f d)
 ltac:(lift m mm conditions_rename)ltac:(lift m mq0 conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m mr conditions_rename)ltac:(lift m mp conditions_rename)
 ltac:(lift m seen ArithmeticTypedSourcePackets.read_rename)st sn ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)
 ltac:(pose proof(m _ nl)as h;cbn[rename_formula Not]in h;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in h;exact h)ltac:(lift m cash funding_ren)).
 intros L g y more pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use L _ y(join _ _ _ _ _ m more)).
 unfold b;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;replace (normal_bound(rename_parameters f P))with(rn f(normal_bound P))in pair by reflexivity.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in pair;repeat rewrite rename_term_comp in pair;exact pair.
Qed.

Theorem at_source G X Q0 Q R P n D fn x z C T r o a V d A i u (M:=obs X)(b:=app(vt i)u)
 (mm:derives G(conditions M))(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mp:derives G(conditions P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))(kid:derives G(row Q0 n Zero z a V d V))
 (shape:derives G(Eq z(lam A b)))(tree:derives G(pure(normal_bound M)u))(nl:derives G(Not(lambda u)))
 (cash:derives G(funding Q R P n V i u)):purchase G P n V b.
Proof.
 pose(src:=and_left _ _ _ (ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer)).
 exact(at_literal G M Q0 Q R P n D z A i u(o 0)V V d mm mq0 mq mr mp(and_right _ _ _ kid)(and_left _ _ _ src)(and_right _ _ _ src)shape tree nl cash).
Qed.

Theorem at_variables G X Q0 Q R P n D fn x z C T r o a V d A i j (M:=obs X)(b:=app(vt i)(vt j))
 (mm:derives G(conditions M))(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mp:derives G(conditions P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))(kid:derives G(row Q0 n Zero z a V d V))
 (shape:derives G(Eq z(lam A b)))(cash:derives G(funding Q R P n V i(vt j))):purchase G P n V b.
Proof.
 pose(src:=and_left _ _ _ (ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer)).
 assert(zn:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ src)];eqs).
 pose(bn:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A b mm zn).
 pose(an:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode(Succ n)(vt i)(vt j)mm bn).
 pose(bd:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[Succ n;vt j]1 an).
 eapply(at_source G X Q0 Q R P n D fn x z C T r o a V d A i(vt j)mm mq0 mq mr mp inner outer kid shape);
 [eapply(ArithmeticBinderSkeletonCertified.leaf G(normal_bound M)true j);eapply transitive;[exact bd|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]|
 exact(ArithmeticTypedLiftFresh.variable_not_lambda G j)|exact cash].
Qed.

(** Use the preceding child checker as the bound before its endpoint is
    known. All nested application capacity tests then have a fixed payer. *)
Theorem at_bound G Q R P n x X i u (bound:derives G(Le x X))(cash:derives G(funding Q R P n X i u)):derives G(funding Q R P n x i u).
Proof.
 assert(b:derives G(Le(it 306(base n x i u))(it 306(base n X i u)))).
 {apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone;exact bound. }
 assert(r:derives G(Le(it 306(reserve Q x))(it 306(reserve Q X)))).
 {apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.right_monotone;exact bound. }
 pose(bs:=and_left _ _ _ cash);pose(rs:=and_left _ _ _ (and_right _ _ _ cash)).
 apply and_intro;[apply and_intro;[exact(transitive _ _ _ _ b(and_left _ _ _ bs))|exact(transitive _ _ _ _ b(and_right _ _ _ bs))]|].
 apply and_intro;[apply and_intro;[exact(transitive _ _ _ _ r(and_left _ _ _ rs))|exact(transitive _ _ _ _ r(and_right _ _ _ rs))]|exact(and_right _ _ _ (and_right _ _ _ cash))].
Qed.

Lemma at_equal G P n x b t (same:derives G(Eq b t))(old:purchase G P n x b):purchase G P n x t.
Proof.
 intros Z go;eapply(old Z);intros J f y m p.
 eapply(ArithmeticFusedCalleeReceipt.open_pair J(rename_parameters f P)(rn f(normal_bound P))(rn f n)(rn f x)(rn f b)y _ p).
 intros L g z d more bz bd pair;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair;rewrite rename_term_comp in bz,bd.
 pose(both:=join _ _ _ _ _ m more).
 eapply(go L _ (rn g y)both);eapply ArithmeticFusedCalleeReceipt.pack;[exact bz|exact bd|].
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pair)];pose proof(both _ same)as s;cbn[rename_formula]in s;eqs|exact(and_right _ _ _ pair)].
Qed.

(** Discharge the actual residual callback of the enclosing variable
    application. The only size supplied for its argument is the preceding
    read checker's capacity; the computed operand is recovered from it. *)
Theorem at_demand G X Q0 Q R P n D fn x z C T r o a c A i j (M:=obs X)(b:=app(vt i)(vt j))
 (mm:derives G(conditions M))(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mp:derives G(conditions P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (shape:derives G(Eq z(lam A b)))(cash:derives G(funding Q R P n(normal_bound Q0)i(vt j))):
 ArithmeticDevelopedEnclosingVariablePayment.demand G M Q0 P n z c a.
Proof.
 intros J f V e A1 b1 more kid _ z1 _ _.
 pose proof(more _ shape)as z0;cbn[rename_formula]in z0;unfold b in z0;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in z0.
 pose(same:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ z0)z1)).
 pose proof(more _ cash)as cf;rewrite funding_ren,ArithmeticArgumentPruning.unary_rename in cf.
 pose(small:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ kid)).
 pose proof(more _ outer)as outer0;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in outer0.
 apply(at_equal J(rename_parameters f P)(rn f n)V _ b1 same).
 eapply(at_variables J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f Q0)(rename_parameters f Q)(rename_parameters f R)(rename_parameters f P)
 (rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)(ArithmeticSuperdevelopmentSubstitutionInduction.ren f r)(ArithmeticSuperdevelopmentSubstitutionInduction.ren f o)
 (rn f a)V e(rn f A)(rn f i)(rn f j)ltac:(lift more mm conditions_rename)ltac:(lift more mq0 conditions_rename)ltac:(lift more mq conditions_rename)
 ltac:(lift more mr conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)outer0 kid z0).
 eapply at_bound;[exact small|exact cf].
Qed.
End ArithmeticDevelopedEnclosingSiblingCall.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_radius.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_application.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_literal.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_source.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_variables.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_bound.
Print Assumptions ArithmeticDevelopedEnclosingSiblingCall.at_demand.
