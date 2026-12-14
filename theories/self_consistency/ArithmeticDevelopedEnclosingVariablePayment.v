(** Locate the actual lambda which re-enters an enclosing variable call.
    Compute both child reads in the designated payer and keep the original
    sibling as the source of a selected variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticRankedSubstitutionVariable
 ArithmeticCapturedBinderRows ArithmeticSourceBinderOffsets ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedEnclosingApplicationPayment
 ArithmeticFusedZeroHead ArithmeticFactTransport ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified ArithmeticBinderSkeletonGrammar
 ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticFusedFixedStandardRead ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds ArithmeticFusedZeroSelection
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedCalleeReceipt ArithmeticDevelopedNeutralRows ArithmeticTypedModelSyntax
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFusedRetainedCalleeFormation ArithmeticFusedReturnGradeInduction ArithmeticCapturedLowerEntry ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedSignedEnclosingReturn ArithmeticLiftedPassAgreementEffects ArithmeticWorkerBodyParallelProgram.
Module ArithmeticDevelopedEnclosingVariablePayment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation vt:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation nat0 Q c:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[c;Zero]).
Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation booking:=ArithmeticDevelopedEnclosingApplicationPayment.booking.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

(** A diagonal variable substitution whose endpoint is a lambda can only
    have taken the selected branch of the original Substitute relation. *)
Theorem selected G Q n z c F d ann b (mq:derives G(conditions Q))(op:derives G(row Q n Zero z(vt c)F d F))
 (head:derives G(Eq F(lam ann b))):derives G(And(nat0 Q c)(Eq z(lam ann b))).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.view G(syntax_bound Q)(syntax_table Q)Zero z c F _ (original_model _ _ mq)(and_left _ _ _ op)).
 - intros J f name more copy;apply false_elim.
   pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
   eapply(ArithmeticTreeDeductions.unary_distinct J TVar TLam _ _ ltac:(discriminate)).
   exact(transitivity _ _ _ _ (symmetry _ _ _ copy)sh).
 - intros J f more number same;cbn[rename_formula];rewrite fact_rename,ArithmeticBinaryConstructors.binary_rename.
   apply and_intro;[exact number|].
   pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
   exact(transitivity _ _ _ _ same sh).
Qed.

(** The two source applications already give the enclosing sibling and its
    classifier as normal, both original typings, and the actual sort value. *)
Theorem at_argument G X n D fn x z C T r o (M:=obs X)(mm:derives G(conditions M))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o)):
 derives G(input M n D z(o 0)(o 2)(o 3)).
Proof.
 pose(eq:=and_left _ _ _ (ArithmeticDevelopedEnclosingOperator.at_clock G X n D fn x z C T r o mm inner outer)).
 pose(ri:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 pose(ro:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ outer).
 pose(nz:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode n(app fn x)z mm(and_left _ _ _ (and_left _ _ _ outer))).
 assert(norm:derives G(nf M n C))by(field ri).
 assert(prod:derives G(nf M n(pi(o 0)(o 1))))by(eapply ArithmeticFactTransport.transport;[|exact norm];eqs).
 pose(domain:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm prod).
 apply and_intro;[apply and_intro;[field ro|exact nz]|apply and_intro;[apply and_intro;[field ro|exact domain]|field ro]].
Qed.


Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Definition answer G R n x b W:=forall J f y,mv G J f->derives J(paid(rename_parameters f R)(rn f(normal_bound R))(rn f n)(rn f x)(rn f b)y)->derives J(rename_formula f W).
Definition purchase G R n x b:=forall W,answer G R n x b W->derives G W.
Local Lemma context_up G J (m:forall U,derives G U->derives J U) R n x b W (go:answer G R n x b W):answer J R n x b W.
Proof. intros L f y next p;exact(go L f y(fun U h=>next U(m U h))p). Qed.
Local Lemma above G J f (m:mv G J f) R n x b W(go:answer G R n x b W):
 answer J(rename_parameters f R)(rn f n)(rn f x)(rn f b)(rename_formula f W).
Proof.
 intros L g y later p;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in p;replace (normal_bound(rename_parameters f R))with(rn f(normal_bound R))in p by reflexivity;repeat rewrite rename_term_comp in p.
 exact(go L _ y(ArithmeticSourceStageSelection.compose _ _ _ _ _ m later)p).
Qed.
Local Lemma diagonal G R n x b y d (r:derives G(row R n Zero x b y d y)):derives G(paid R(normal_bound R)n x b y).
Proof.
 pose(read0:=and_right _ _ _ r).
 exact(ArithmeticFusedCalleeReceipt.pack G R(normal_bound R)n x b y y d
  (ArithmeticSourceSubstitutionReadbackPrice.read_field G R n y d y 1 read0)(ArithmeticSourceSubstitutionReadbackPrice.read_field G R n y d y 2 read0)r).
Qed.
Local Lemma norm_bound G P n t (nt:derives G(nf P n t)):derives G(Le t(normal_bound P)).
Proof. exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[n;t]1 nt). Qed.

(** The residual beta is already paid if its normalized argument is
    nonlambda or its actual binder body is application-free. *)
Theorem at_residual G M H R n x b v (mm:derives G(conditions M))(mh:derives G(conditions H))(mr:derives G(conditions R))
 (nx:derives G(nf H n x))(nb:derives G(nf M(Succ n)b))
 (dn:derives G(Le n v))(dx:derives G(Le x v))(db:derives G(Le b v))
 (sy:derives G(Le(it 306 v)(syntax_bound R)))(au:derives G(Le(it 306 v)(normal_bound R)))
 (hard:purchase (Not(pure(normal_bound M)b)::lambda x::G) R n x b):purchase G R n x b.
Proof.
 intros W go;eapply or_elim;[exact(classical G(lambda x))| |].
 - eapply or_elim;[apply under;exact(classical G(pure(normal_bound M)b))| |].
   + pose(J:=pure(normal_bound M)b::lambda x::G);pose(m:=fun U (h:derives G U)=>under _ (pure(normal_bound M)b) _ (under G(lambda x)U h)).
     eapply(ArithmeticFusedBinderClassifierRows.fixed J R M H(normal_bound M)v n Zero x b W (m _ mr)(m _ mm)(m _ mh)
      (m _ nx)(m _ nb)(m _ (norm_bound _ _ _ _ nb))(here _ _)(zero _ _)(m _ dn)(m _ dx)(m _ db)(m _ sy)(m _ au)).
     intros L f y d ext r;eapply(go L f y (fun U h=>ext U(m U h)));exact(diagonal _ _ _ _ _ _ _ r).
   + apply(hard W);eapply context_up;[intros U h;do 2 apply under;exact h|exact go].
 - pose(J:=Not(lambda x)::G);pose(m:=fun U (h:derives G U)=>under _ (Not(lambda x)) _ h).
   eapply(ArithmeticDevelopedNeutralRows.fixed J R M H v n Zero x b W(m _ mr)(m _ mm)(m _ mh)(m _ nx)(m _ nb)(here G(Not(lambda x)))(zero _ _)
    (m _ dn)(m _ dx)(m _ db)(m _ sy)(m _ au)).
   intros L f y d ext r;eapply(go L f y(fun U h=>ext U(m U h)));exact(diagonal _ _ _ _ _ _ _ r).
Qed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Lemma with_normal G Q n t e y W(mq:derives G(conditions Q))(seen:derives G(read Q n t e y))
 (go:forall J f H,mv G J f->derives J(conditions H)->derives J(nf H(rn f n)(rn f y))->derives J(rename_formula f W)):derives G W.
Proof.
 pose(B:=sum[syntax_bound Q;normal_bound Q;it 256(it 128(normal_bound Q))]).
 eapply(ArithmeticSourceModelWitnesses.with_model G B);intros J f O T A C more _ _ _ _ mh.
 pose(H:=ArithmeticTypedModelSyntax.instance(rn f B)O T A C);pose(Q1:=rename_parameters f Q).
 pose(cfg:=ltac:(lift more mq conditions_rename):derives J(conditions Q1)).
 assert(bs:derives J(Le(rn f B)(syntax_bound H)))by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(bh:derives J(Le(rn f B)(normal_bound H)))by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(qh:derives J(inc Q1 H)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ cfg)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mh)|apply and_intro]];
   eapply transitive;[apply(more(Le(syntax_bound Q)B))|exact bs|apply(more(Le(normal_bound Q)B))|exact bh];unfold B;ArithmeticFusedZeroSelection.pick. }
 assert(bound:derives G(Le(it 256(it 128(normal_bound Q)))B))by(unfold B;ArithmeticFusedZeroSelection.pick).
 pose proof(more _ bound)as p;cbn[rename_formula]in p;rewrite !ArithmeticTermTowerBounds.iterate_rename in p.
 assert(room:derives J(ArithmeticFusedSymbolicLambdaReturn.price Q1 H))by(apply and_intro;[exact(transitive _ _ _ _ p bs)|exact(transitive _ _ _ _ p bh)]).
 apply(go J f H more mh).
 exact(ArithmeticDevelopedEnclosingPayment.normal_endpoint J Q1 H(rn f n)(rn f t)(rn f e)(rn f y)cfg mh qh room
 ltac:(lift more seen ArithmeticTypedSourcePackets.read_rename)).
Qed.

Definition reserve Q z:=Add(normal_bound Q)z.
Definition demand G M Q R n z c a:=
 forall J f V e A b,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(rn f a)V e V)->
 derives J(nat0(rename_parameters f Q)(rn f c))->derives J(Eq(rn f z)(lam A b))->
 derives J(lambda V)->derives J(Not(pure(rn f(normal_bound M))b))->purchase J(rename_parameters f R)(rn f n)V b.

Local Lemma demand_up G M Q R n z c a J f (m:mv G J f)(hard:demand G M Q R n z c a):
 demand J(rename_parameters f M)(rename_parameters f Q)(rename_parameters f R)(rn f n)(rn f z)(rn f c)(rn f a).
Proof.
 intros L g V e A b later q hit shape arg missing.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in q,hit|-*.
 repeat rewrite rename_term_comp in q;repeat rewrite rename_term_comp in hit;rewrite rename_term_comp in shape|-*. replace (normal_bound(rename_parameters f M))with(rn f(normal_bound M))in missing by reflexivity;rewrite rename_term_comp in missing.
 exact(hard L _ V e A b(ArithmeticSourceStageSelection.compose _ _ _ _ _ m later)q hit shape arg missing).
Qed.
Local Lemma from_hit G M Q R n z c a V e A b (mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))
 (nz:derives G(nf M n z))(arg:derives G(row Q n Zero z a V e V))(hit:derives G(nat0 Q c))(shape:derives G(Eq z(lam A b)))
 (sy:derives G(Le(it 306(reserve Q z))(syntax_bound R)))(au:derives G(Le(it 306(reserve Q z))(normal_bound R)))
 (hard:demand G M Q R n z c a):purchase G R n V b.
Proof.
 intros W go;pose(rd:=and_right _ _ _ arg).
 assert(fn:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(nb:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A b mm fn).
 pose(bn:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n V e V 0 rd).
 pose(bv:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n V e V 3 rd).
 assert(bb:derives G(Le b z))by(eapply right_equality;[apply symmetry;exact shape|apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.second_bound]).
 pose(v:=reserve Q z).
 assert(nn:derives G(Le n v))by(eapply transitive;[exact bn|apply ArithmeticAdditionCancellation.extend_right]).
 assert(xx:derives G(Le V v))by(eapply transitive;[exact bv|apply ArithmeticAdditionCancellation.extend_right]).
 assert(bt:derives G(Le b v))by(eapply transitive;[exact bb|apply ArithmeticDigitBounds.extend_left]).
 eapply(with_normal G Q n V e V W mq rd).
 intros J f H more mh nv.
 eapply(at_residual J(rename_parameters f M)H(rename_parameters f R)(rn f n)(rn f V)(rn f b)(rn f v)
  ltac:(lift more mm conditions_rename)mh ltac:(lift more mr conditions_rename)nv
  ltac:(lift more nb ArithmeticHereditaryNormalSyntax.normal_rename)(more _ nn)(more _ xx)(more _ bt)).
 - pose proof(more _ sy)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(more _ au)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose(N:=Not(pure(rn f(normal_bound M))(rn f b)));pose(B:=lambda(rn f V));pose(L:=N::B::J).
   pose(both:=fun U (h:derives G U)=>under (B::J) N _ (under J B _ (more U h))).
   eapply(hard L f(rn f V)(rn f e)(rn f A)(rn f b)both).
   + lift both arg ArithmeticCapturedBinderRows.row_ren.
   + lift both hit fact_rename.
   + pose proof(both _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh;exact sh.
   + apply under,here.
   + apply here.
 - exact(above _ _ _ more _ _ _ _ _ go).
Qed.

Theorem at_booking G M Q R n z c a F d V e (mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))
 (nz:derives G(nf M n z))(op:derives G(row Q n Zero z(vt c)F d F))(arg:derives G(row Q n Zero z a V e V))
 (sy:derives G(Le(it 306(reserve Q z))(syntax_bound R)))(au:derives G(Le(it 306(reserve Q z))(normal_bound R)))
 (hard:demand G M Q R n z c a):booking G R n V F.
Proof.
 intros J f A b W more head go.
 pose proof(more _ op)as op1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in op1.
 pose(mq1:=ltac:(lift more mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(hit:=selected J(rename_parameters f Q)(rn f n)(rn f z)(rn f c)(rn f F)(rn f d)A b mq1 op1 head).
 eapply(from_hit J(rename_parameters f M)(rename_parameters f Q)(rename_parameters f R)(rn f n)(rn f z)(rn f c)(rn f a)(rn f V)(rn f e)A b
  ltac:(lift more mm conditions_rename)mq1 ltac:(lift more mr conditions_rename)ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename)
  ltac:(lift more arg ArithmeticCapturedBinderRows.row_ren)(and_left _ _ _ hit)(and_right _ _ _ hit)).
 - pose proof(more _ sy)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(more _ au)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - exact(demand_up _ _ _ _ _ _ _ _ _ _ more hard).
 - exact go.
Qed.

Definition base n z c a:=sum[n;z;app(vt c)a].
Lemma base_ren n z c a f:rn f(base n z c a)=base(rn f n)(rn f z)(rn f c)(rn f a).
Proof. unfold base,sum;cbn[fold_right rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition pair G Q n z c a W:=forall J f F d V e,mv G J f->
 derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(vt(rn f c))F d F)->
 derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(rn f a)V e V)->derives J(rename_formula f W).

(** Compute the variable and argument substitutions and their diagonal reads.
    The argument tree can contain arbitrarily nested products and lambdas. *)
Theorem at_rows G M P Q n z c a W (v:=base n z c a)(L:=normal_bound P)
 (mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (nz:derives G(nf M n z))(src:derives G(nf P(Succ n)(app(vt c)a)))(tree:derives G(pure L a))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))(go:pair G Q n z c a W):derives G W.
Proof.
 pose(nf0:=ArithmeticFusedZeroHead.first G P ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mp src).
 pose(na:=ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mp src).
 pose(lf:=norm_bound _ _ _ _ nf0);pose(la:=norm_bound _ _ _ _ na).
 assert(lit:derives G(pure L(vt c))).
 { eapply(ArithmeticBinderSkeletonCertified.leaf G L true c);eapply transitive;[exact lf|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]. }
 assert(dn:derives G(Le n v))by(unfold v,base;ArithmeticFusedZeroSelection.pick).
 assert(dz:derives G(Le z v))by(unfold v,base;ArithmeticFusedZeroSelection.pick).
 assert(dw:derives G(Le(app(vt c)a)v))by(unfold v,base;ArithmeticFusedZeroSelection.pick).
 assert(df:derives G(Le(vt c)v))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact dw]).
 assert(da:derives G(Le a v))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact dw]).
 eapply(ArithmeticFusedBinderClassifierRows.fixed G Q P M L v n Zero z(vt c)W mq mp mm nz nf0 lf lit(zero _ _)dn dz df sy au).
 intros J f F d more first0.
 eapply(ArithmeticFusedBinderClassifierRows.fixed J(rename_parameters f Q)(rename_parameters f P)(rename_parameters f M)(rn f L)(rn f v)(rn f n)Zero(rn f z)(rn f a)(rename_formula f W)
  ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more mm conditions_rename)
  ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift more na ArithmeticHereditaryNormalSyntax.normal_rename)(more _ la)
  ltac:(lift more tree ArithmeticBinderSkeletonCertified.pure_rename)(zero _ _)(more _ dn)(more _ dz)(more _ da)).
 - pose proof(more _ sy)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(more _ au)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - intros H g V e later second0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
   pose proof(later _ first0)as fr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp in fr;repeat rewrite rename_term_comp in fr;rewrite ArithmeticArgumentPruning.unary_rename in fr.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in second0;repeat rewrite rename_term_comp in second0.
   exact(go H _ (rn g F)(rn g d)V e both fr second0).
Qed.

(** Replay the entire variable-headed application. The remaining request has
    both actual lambda heads, the selected zero lookup, the computed argument
    row and failure of the application-free test in the sibling's own body. *)
Theorem at_call G M P Q R K n z c a Z (v:=base n z c a)(w:=reserve Q z)(B:=ArithmeticDevelopedEnclosingApplicationPayment.cap Q(normal_bound R))
 (mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mk:derives G(conditions K))
 (nz:derives G(nf M n z))(src:derives G(nf P(Succ n)(app(vt c)a)))(tree:derives G(pure(normal_bound P)a))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (sr:derives G(Le(it 306 w)(syntax_bound R)))(ar:derives G(Le(it 306 w)(normal_bound R)))
 (cash:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price K B))(hard:demand G M Q R n z c a)
 (go:ArithmeticDevelopedEnclosingApplicationPayment.outcome G K B n z(app(vt c)a)Z):derives G Z.
Proof.
 eapply(at_rows G M P Q n z c a Z mm mp mq nz src tree sy au).
 intros J f F d V e more op arg.
 pose(mq1:=ltac:(lift more mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(mr1:=ltac:(lift more mr conditions_rename):derives J(conditions(rename_parameters f R))).
 pose(book:=at_booking J(rename_parameters f M)(rename_parameters f Q)(rename_parameters f R)(rn f n)(rn f z)(rn f c)(rn f a)F d V e
  ltac:(lift more mm conditions_rename)mq1 mr1 ltac:(lift more nz ArithmeticHereditaryNormalSyntax.normal_rename)op arg
  ltac:(pose proof(more _ sr)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h)
  ltac:(pose proof(more _ ar)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h)
  (demand_up _ _ _ _ _ _ _ _ _ _ more hard)).
 eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_children J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f K)
 (rn f n)(rn f z)(vt(rn f c))(rn f a)F d F V e V(rename_formula f Z)mq1 mr1 ltac:(lift more mk conditions_rename)).
 - pose proof(more _ cash)as h;unfold ArithmeticDevelopedEnclosingApplicationPayment.price in h|-*;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;unfold B in h;rewrite ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in h;exact h.
 - exact op.
 - exact arg.
 - exact book.
 - intros L g y later sub;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in sub;repeat rewrite rename_term_comp in sub.
   replace (normal_bound(rename_parameters f R))with(rn f(normal_bound R))in sub by reflexivity.
   rewrite <- (ArithmeticDevelopedEnclosingApplicationPayment.cap_ren Q(normal_bound R)f) in sub;rewrite rename_term_comp in sub.
   eapply(go L _ y(ArithmeticSourceStageSelection.compose _ _ _ _ _ more later)).
   unfold B;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sub;repeat rewrite rename_term_comp in sub;exact sub.
Qed.

Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation budget:=ArithmeticDevelopedEnclosingReplay.budget.
Local Lemma ret_ren P N n D z T o ann b i j g w h y f:rename_formula f(ret P N n D z T o ann b i j g w h y)=
 ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** Use the two computed child rows at the actual kept outer placement.
    Return the next enclosing application read and its typed endpoint together. *)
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
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(frame:place G q kept s n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(fee F l n phys endpoint))(tree:derives G(pure(normal_bound P)a))(hard:demand G M Q R n z c a)
 (ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (go:forall J f y raw0 h,mv G J f->derives J(fee(rename_parameters f H)(it 2202(rn f total))(rn f n)(rn f whole)y)->
  derives J(ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f body)
  (rn f(o 3))(rn f(o 5))(rn f(o 9))raw0 h y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(src:=at_argument G X n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X A T0 P n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
 mm mp ap rp sp inner outer prev head).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(nb:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 pose(right:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(s 8)(s 10)mm outer valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(s 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(at_call G M P Q R K n z c a Z mm mp mq mr mk nz nb tree sy au sr ar cash hard).
 intros J f y more bought.
 eapply(ArithmeticFusedCalleeReceipt.open_pair J(rename_parameters f K)(it 2202(rn f B))(rn f n)(rn f z)(rn f body)y(rename_formula f Z)bought).
 intros L g u h later bu bh pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(fg:=fun i=>g(f i)).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair.
 rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in bu,bh.
 pose(K1:=rename_parameters fg K);pose(found:=ArithmeticFusedCalleeReceipt.pack L K1(it 2202(rn fg B))(rn fg n)(rn fg z)(rn fg body)(rn g y)u h bu bh pair).
 pose proof(both _ outer)as src1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src1.
 pose proof(both _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(both _ stored)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply(go L fg(rn g y)u h both).
 - unfold total;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren.
   eapply(ArithmeticDevelopedEnclosingContinuation.at_booked L(rename_parameters fg F)(rename_parameters fg M)K1(rename_parameters fg H)
   (rn fg n)(rn fg phys)(rn fg(s 8))(rn fg whole)(rn fg endpoint)(rn fg ann)(rn fg body)(rn fg z)(rn fg l)(rn fg(o 8))(it 2202(rn fg B))(rn g y)(normal_bound K1)).
   + lift both mf conditions_rename.
   + lift both mm conditions_rename.
   + lift both mk conditions_rename.
   + lift both mh conditions_rename.
   + pose proof(both _ fund)as pay;rewrite ArithmeticDevelopedEnclosingContinuation.price_ren in pay;unfold total in pay;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren in pay;exact pay.
   + lift both left ArithmeticFusedFixedStandardRead.receipt_ren.
   + exact sh.
   + lift both right ArithmeticTypedSourcePackets.read_rename.
   + exact eq.
   + exact found.
   + pose proof(both _ (and_right _ _ _ cash))as le;cbn[rename_formula]in le;rewrite ArithmeticTermTowerBounds.iterate_rename in le;exact le.
   + exact(ArithmeticSourceSubstitutionReadbackPrice.read_field L K1(rn fg n)u h(rn g y)3(and_right _ _ _ pair)).
 - exact(ArithmeticDevelopedEnclosingOperator.at_application L(ArithmeticSelectedStampWitness.ren fg X)(rename_parameters fg A)(rename_parameters fg T0)
  (rename_parameters fg P)K1(rename_parameters fg N)(rn fg n)(rn fg D)(rn fg fn)(rn fg x)(rn fg z)(rn fg C)(rn fg T)(rr fg r)(rr fg o)
  (rn fg a0)(rn fg b0)(rn fg i0)(rn fg j0)(rn fg g0)(rn fg w0)(rn fg h0)(rn fg endpoint)(rn fg ann)(rn fg body)u h(rn g y)
  ltac:(lift both mm conditions_rename)ltac:(lift both mp conditions_rename)ltac:(lift both mk conditions_rename)
  ltac:(lift both ap ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both rp ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both sp ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both kp ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both cost ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift both inner ArithmeticOriginalApplicationOccurrences.origin_ren)src1
  ltac:(lift both prev ret_ren)sh pair ltac:(lift both ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingVariablePayment.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.selected.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.at_argument.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.at_residual.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.at_booking.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.at_rows.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.at_call.
Print Assumptions ArithmeticDevelopedEnclosingVariablePayment.at_kept.
