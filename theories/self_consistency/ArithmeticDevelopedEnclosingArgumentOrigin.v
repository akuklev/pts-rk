(** In a variable-headed enclosing body, the two arguments of a typed
    application cannot both be the variable at the selected cutoff.  A
    lambda produced by the diagonal argument row therefore retains its own
    original binder, including the real shift and both raw substitutions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNaturalInjectivity ArithmeticTypingFunctionality ArithmeticFactTransport
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticNormalizedApplicationOrigin ArithmeticRankedSelectionOrigin ArithmeticFusedRetainedLambda ArithmeticSubstitutionVariableGuards
 ArithmeticCallCongruence ArithmeticDiscreteOrder ArithmeticFusedZeroHead ArithmeticTypedShiftLambda ArithmeticTypedEnvironment
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticCapturedBetaEndpoint
 ArithmeticCapturedBinderRows ArithmeticBinderSkeletonCertified ArithmeticTermTowerBounds ArithmeticFusedSymbolicLambdaReturn
 ArithmeticTypedSourceTransfer ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticLiftedPassAgreementEffects ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedFixedStandardRead ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingPayment
 ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingVariablePayment ArithmeticWorkerBodyParallelProgram.
Module ArithmeticDevelopedEnclosingArgumentOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation vt:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw Q p xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))p xs).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation kept Q k z a U B:=(ArithmeticFusedRetainedLambda.retained(syntax_bound Q)(syntax_table Q)k z a U B).
Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Local Abbreviation demand:=ArithmeticDevelopedEnclosingVariablePayment.demand.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Lemma apart G P n D f a T (mp:derives G(conditions P))(ty0:derives G(ty P n D(app f a)T))(na:derives G(nf P n a)):
 derives G(Not(Eq f a)).
Proof.
 eapply(ArithmeticNormalizedApplicationOrigin.observe G P n D f a T _ mp ty0 na).
 intros J g U B ca i cb j s h d m src;cbn[Not rename_formula];apply imp_intro.
 pose(S:=Eq(rn g f)(rn g a));pose(K:=S::J);pose(cfg:=ltac:(lift m mp conditions_rename):derives J(conditions(rename_parameters g P))).
 assert(op:derives K(ty(rename_parameters g P)(rn g n)(rn g D)(rn g a)(pi U B))).
 { eapply ArithmeticFactTransport.transport;[|apply under;exact(and_left _ _ _ src)];repeat first[split|apply eq_reflexivity|apply here|exact tt]. }
 pose(arg:=and_left _ _ _ (and_right _ _ _ src)).
 pose(e:=ArithmeticTypingFunctionality.type_unique K _ _ _ _ _ _ _ _ _ (under _ _ _ (original_model _ _ cfg))(under _ _ _ (normal_model _ _ cfg))(under _ S _ arg)op).
 exact(ArithmeticSubstitutionVariableGuards.strict_equal K _ _ (ArithmeticBinaryConstructors.first_bound K TPi U B)e).
Qed.

(** The payer of the argument substitution can differ from the checker
    which types the enclosing body.  Only the two index witnesses need to
    belong to the same substitution table. *)
Theorem at_lambda G Q k z c a U B (mq:derives G(conditions Q))(distinct:derives G(Not(Eq(vt c)a)))
 (hit:derives G(raw Q Natural[c;k]))(sub:derives G(raw Q Substitute[k;z;a;lam U B])):
 derives G(And(lambda a)(kept Q k z a U B)).
Proof.
 eapply(ArithmeticRankedSelectionOrigin.classify G _ _ k z a U B _ (original_model _ _ mq)sub).
 - intros J f j m name index _;apply false_elim.
   pose proof(m _ distinct)as neq;cbn[Not rename_formula]in neq;rewrite ArithmeticArgumentPruning.unary_rename in neq.
   eapply imp_elim;[exact neq|];eapply transitivity;[|apply symmetry;exact name].
   unfold vt,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   eapply ArithmeticNaturalInjectivity.natural_injective;[lift m (original_model _ _ mq) model_rename|lift m hit fact_rename|exact index].
 - intros J f A b w m r;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticFusedRetainedLambda.retained_ren.
   pose(na:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
   pose(nb:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
   apply and_intro.
   + exact(ArithmeticTypedShiftLambda.shape_equal _ _ _ (symmetry _ _ _ (and_left _ _ _ r))(ArithmeticTypedEnvironment.lambda_intro J A b)).
   + eapply ArithmeticFusedRetainedLambda.pack;[| | |exact r];apply ArithmeticDiscreteOrder.reflects;
     [exact(field_bound _ _ _ _ _ 2 na)|exact(field_bound _ _ _ _ _ 2 nb)|exact(field_bound _ _ _ _ _ 1 nb)].
Qed.

Local Lemma open_lambda G t Z (seen:derives G(lambda t))
 (go:forall J f U B,mv G J f->derives J(Eq(rn f t)(lam U B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 t);[|exact seen].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?C) _=>exact(go (H::C)(fun i=>2+i)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 2 G t H)(here C H))end.
Qed.

(** Open a computed lambda and return its true original binder together with
    its three table entries, for the very same read endpoint. *)
Theorem at_child G Q k z c a V Z (mq:derives G(conditions Q))(distinct:derives G(Not(Eq(vt c)a)))
 (hit:derives G(raw Q Natural[c;k]))(sub:derives G(raw Q Substitute[k;z;a;V]))(nv:derives G(lambda V))
 (go:forall J f U B,mv G J f->derives J(Eq(rn f V)(lam U B))->derives J(lambda(rn f a))->
  derives J(kept(rename_parameters f Q)(rn f k)(rn f z)(rn f a)U B)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_lambda G V Z nv);intros J f U B m shape.
 assert(s:derives J(raw(rename_parameters f Q)Substitute[rn f k;rn f z;rn f a;lam U B])).
 { pose proof(m _ sub)as rr;rewrite fact_rename in rr;eapply ArithmeticFactTransport.transport;[|exact rr];eqs. }
 pose proof(m _ distinct)as no;cbn[Not rename_formula]in no;rewrite ArithmeticArgumentPruning.unary_rename in no.
 pose(certs:=at_lambda J(rename_parameters f Q)(rn f k)(rn f z)(rn f c)(rn f a)U B ltac:(lift m mq conditions_rename)no ltac:(lift m hit fact_rename)s).
 exact(go J f U B m shape(and_left _ _ _ certs)(and_right _ _ _ certs)).
Qed.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.

(** The product, domain, original application scripts and both original
    typings all come from the enclosing binder's own body judgment. *)
Definition origin G P Q i D c a T k z V:=forall Z,
 (forall J f U B ca av cb bv s h d A b,mv G J f->
  derives J(parts(rename_parameters f P)(rn f i)(rn f D)(vt(rn f c))(rn f a)(rn f T)U B ca av cb bv s h d)->
  derives J(Eq(rn f V)(lam A b))->derives J(lambda(rn f a))->
  derives J(kept(rename_parameters f Q)(rn f k)(rn f z)(rn f a)A b)->derives J(rename_formula f Z))->derives G Z.

Theorem at_body G P Q i D c a T k z V (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (src:derives G(ty P i D(app(vt c)a)T))(na:derives G(nf P i a))(hit:derives G(raw Q Natural[c;k]))
 (sub:derives G(raw Q Substitute[k;z;a;V]))(nv:derives G(lambda V)):origin G P Q i D c a T k z V.
Proof.
 intros Z go;eapply(at_child G Q k z c a V Z mq(apart G P i D(vt c)a T mp src na)hit sub nv).
 intros J f A b more head original previous.
 pose proof(more _ src)as src1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in src1.
 eapply(ArithmeticNormalizedApplicationOrigin.observe J(rename_parameters f P)(rn f i)(rn f D)(vt(rn f c))(rn f a)(rn f T)(rename_formula f Z)
  ltac:(lift more mp conditions_rename)src1 ltac:(lift more na ArithmeticHereditaryNormalSyntax.normal_rename)).
 intros L g U B ca av cb bv s h d later input;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in input;repeat rewrite rename_term_comp in input.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
 eapply(go L _ U B ca av cb bv s h d(rn g A)(rn g b)both input).
 - pose proof(later _ head)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in eq;exact eq.
 - pose proof(later _ original)as v;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,rename_term_comp in v;exact v.
 - pose proof(later _ previous)as v;rewrite ArithmeticFusedRetainedLambda.retained_ren in v;replace (syntax_bound(rename_parameters f Q))with(rn f(syntax_bound Q))in v by reflexivity;replace (syntax_table(rename_parameters f Q))with(rn f(syntax_table Q))in v by reflexivity;repeat rewrite rename_term_comp in v;exact v.
Qed.

Definition required G M P Q R i D n z c a T:=
 forall J f V e A b,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(rn f a)V e V)->
 derives J(raw(rename_parameters f Q) Natural[rn f c;Zero])->derives J(Eq(rn f z)(lam A b))->
 derives J(lambda V)->derives J(lambda(rn f a))->derives J(Not(pure(rn f(normal_bound M))b))->
 origin J(rename_parameters f P)(rename_parameters f Q)(rn f i)(rn f D)(rn f c)(rn f a)(rn f T)Zero(rn f z)V->
 purchase J(rename_parameters f R)(rn f n)V b.

Theorem at_source G M P Q R i D n z c a T (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (src:derives G(ty P i D(app(vt c)a)T))(na:derives G(nf P i a))(pay:required G M P Q R i D n z c a T):demand G M Q R n z c a.
Proof.
 intros J f V e A b more pair hit shape nv missing.
 pose proof(more _ src)as src1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in src1.
 pose(actual:=at_body J(rename_parameters f P)(rename_parameters f Q)(rn f i)(rn f D)(rn f c)(rn f a)(rn f T)Zero(rn f z)V
  ltac:(lift more mp conditions_rename)ltac:(lift more mq conditions_rename)src1 ltac:(lift more na ArithmeticHereditaryNormalSyntax.normal_rename)hit(and_left _ _ _ pair)nv).
 apply(pay J f V e A b more pair hit shape nv);[|exact missing|exact actual].
 apply(actual(lambda(rn f a)));intros L g U B ca av cb bv s h d A1 b1 later original head old recpt;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename;exact old.
Qed.

(** Every original nonlambda argument pays this residual request, including
    a variable.  Distinctness is established inside the typing checker. *)
Theorem at_nonlambda G M P Q R i D n z c a T (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (src:derives G(ty P i D(app(vt c)a)T))(na:derives G(nf P i a))(no:derives G(Not(lambda a))):demand G M Q R n z c a.
Proof.
 eapply(at_source G M P Q R i D n z c a T mp mq src na).
 intros J f V e A b m row0 hit shape nv old missing original Z go;apply false_elim;eapply imp_elim;[|exact old].
 pose proof(m _ no)as h;cbn[Not rename_formula]in h;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in h;exact h.
Qed.

Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation frame_kind:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation budget:=ArithmeticDevelopedEnclosingReplay.budget.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base. Local Abbreviation reserve:=ArithmeticDevelopedEnclosingVariablePayment.reserve.
Local Abbreviation extctx:=(binary GExtend).

(** Recover the residual argument history from the typing and normality already
    present at the actual enclosing binder. *)
Theorem at_kept G X A T0 P N Q R K F H q s n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a
 child mark phys mark1 whole mark2 l Z (body:=app(vt c)a)(M:=obs X)(v:=base n z c a)(w:=reserve Q z)(B:=cap Q(normal_bound R))
 (total:=budget n whole ann body z l(o 8)(normal_bound K)(normal_bound K))
 (mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))(mr:derives G(conditions R))
 (mk:derives G(conditions K))(mf:derives G(conditions F))(mh:derives G(conditions H))
 (ap:derives G(inc A P))(rp:derives G(inc T0 P))(sp:derives G(inc M P))(kp:derives G(inc K P))(cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price K P))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (sr:derives G(Le(it 306 w)(syntax_bound R)))(ar:derives G(Le(it 306 w)(normal_bound R)))
 (cash:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price K B))(fund:derives G(ArithmeticDevelopedEnclosingContinuation.price H total))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A T0 n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(frame:place G q frame_kind s n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(fee F l n phys endpoint))(tree:derives G(pure(normal_bound P)a))(pay:required G M P Q R(Succ n)(extctx D ann)n z c a(o 1))
 (ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (go:forall J f y raw0 h,mv G J f->derives J(fee(rename_parameters f H)(it 2202(rn f total))(rn f n)(rn f whole)y)->
  derives J(ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f body)
  (rn f(o 3))(rn f(o 5))(rn f(o 9))raw0 h y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X A T0 P n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
 mm mp ap rp sp inner outer prev head).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(typed:=and_right _ _ _ (and_right _ _ _ form)).
 pose(na:=ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mp(and_right _ _ _ typed)).
 pose(hard:=at_source G M P Q R(Succ n)(extctx D ann)n z c a(o 1)mp mq(and_left _ _ _ typed)na pay).
 exact(ArithmeticDevelopedEnclosingVariablePayment.at_kept G X A T0 P N Q R K F H q s n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a
 child mark phys mark1 whole mark2 l Z mm mp mq mr mk mf mh ap rp sp kp cost sy au sr ar cash fund inner outer prev head valid frame left tree hard ih go).
Qed.
End ArithmeticDevelopedEnclosingArgumentOrigin.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.apart.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.at_lambda.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.at_child.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.at_body.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.at_source.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.at_nonlambda.
Print Assumptions ArithmeticDevelopedEnclosingArgumentOrigin.at_kept.
