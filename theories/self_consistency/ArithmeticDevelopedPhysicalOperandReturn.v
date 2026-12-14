(** Return the lower typing row at the booked endpoint and the physical reads
    that reach its subject and classifier. The neutral endpoint branch has
    no bound on either formation grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticHereditaryNormalSyntax ArithmeticFusedCompactVariableOrigin
 ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds ArithmeticCapturedBinderRows ArithmeticCapturedLiteralEntry
 ArithmeticCapturedLowerEntry ArithmeticDevelopedPhysicalOperandTransport ArithmeticDevelopedPhysicalOperandWorker
 ArithmeticNeutralClassifierReadback ArithmeticFusedHigherReturnCost ArithmeticFusedRetainedCalleeFormation
 ArithmeticTypedSourceApplicationReadback ArithmeticDevelopedNeutralRows ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticFusedMarkedCalleeHistory ArithmeticParallelPassBounds ArithmeticFusedZeroHead ArithmeticBinaryConstructors
 ArithmeticTypedSourceTransfer ArithmeticLiftedPassConstructors ArithmeticProjectedRawInput ArithmeticDevelopedSelectedContractum
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticReadbackWitness ArithmeticNormalizedProgram ArithmeticFusedZeroSelection
 ArithmeticTypedModelSyntax ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticDevelopedPhysicalOperandReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join := ArithmeticSourceStageSelection.compose.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lam := ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation slots := ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation lower := ArithmeticCapturedLowerEntry.row.
Local Abbreviation paid_read := ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation booked := ArithmeticDevelopedPhysicalOperandWorker.source_row.
Local Abbreviation prices := ArithmeticDevelopedPhysicalOperandWorker.prices.
Local Abbreviation receipt Q := (ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation small := ArithmeticDevelopedPhysicalOperandWorker.size.
Local Abbreviation room := ArithmeticFusedHigherReturnCost.room.
Local Abbreviation reader := ArithmeticDevelopedPhysicalOperandWorker.reader.
Local Abbreviation formed := ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation readable := ArithmeticTypedSourceApplicationReadback.readable.
Local Ltac fee m h:=let r:=fresh in pose proof(m _ h)as r;cbn[rename_formula]in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
Local Ltac nonlam m h:=let r:=fresh in pose proof(m _ h)as r;unfold Not in r;cbn[rename_formula]in r;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in r;exact r.
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition offers G Q n z t C Z:=forall J f y V,mv G J f->
 derives J(receipt(rename_parameters f Q)(rn f n)(rn f z)(rn f t)y)->
 derives J(receipt(rename_parameters f Q)(rn f n)(rn f z)(rn f C)V)->derives J(rename_formula f Z).

Lemma neutral G O Q n z t C v Z (mo:derives G(conditions O))(mq:derives G(conditions Q))
 (nz:derives G(nf O n z))(nt:derives G(nf O(Succ n)t))(nc:derives G(nf O(Succ n)C))(nl:derives G(Not(lam z)))
 (bn:derives G(Le n v))(bz:derives G(Le z v))(bt:derives G(Le t v))(bc:derives G(Le C v))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))(go:offers G Q n z t C Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedNeutralRows.fixed G Q O O v n Zero z t Z mq mo mo nz nt nl(zero _ _)bn bz bt sy au).
 intros J f y h m body.
 eapply(ArithmeticDevelopedNeutralRows.fixed J(rename_parameters f Q)(rename_parameters f O)(rename_parameters f O)(rn f v)(rn f n)Zero(rn f z)(rn f C)_
  ltac:(lift m mq conditions_rename)ltac:(lift m mo conditions_rename)ltac:(lift m mo conditions_rename)
  ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m nc ArithmeticHereditaryNormalSyntax.normal_rename)
  ltac:(nonlam m nl)(zero _ _)(m _ bn)(m _ bz)(m _ bc)ltac:(fee m sy)ltac:(fee m au)).
 intros L g V k last cod;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(last _ body)as subj;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in subj.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in cod.
 eapply(go L _ (rn g y)V(join _ _ _ _ _ m last));eapply ArithmeticNeutralClassifierReadback.close;
 [exact(and_left _ _ _ subj)|exact(and_right _ _ _ subj)|exact(and_left _ _ _ cod)|exact(and_right _ _ _ cod)].
Qed.

Definition outcome G M v n D a A t C z out value ca i cb j Z:=
 forall J f H y V x d u e,mv G J f->derives J(conditions H)->
 derives J(lower H(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f t)x d u e)->
 derives J(ty H(rn f n)(rn f D)y V)->
 derives J(paid_read(rename_parameters f M)(rn f v)(rn f n)(rn f a)(rn f t)(rn f out)y)->
 derives J(paid_read(rename_parameters f M)(rn f v)(rn f n)(rn f a)(rn f C)(rn f value)V)->derives J(rename_formula f Z).

(** The lower row retains the exact values chosen by the two endpoint
    reads. Opening the receipts does not replace either value. *)
Lemma finish G O P Q M W R S T v b n D a A t C z out value ca i cb j y V Z
 (mo:derives G(conditions O))(cash:derives G(prices P Q M v b))(decl:derives G(ArithmeticFusedRetainedCalleeFormation.body_fields O n D A t C ca i cb j))
 (ep:derives G(typed O n D z A))(safe:derives G(Imp(lam z)(Le i(Succ Zero))))
 (body:derives G(booked P W R b n a t out z))(cod:derives G(booked P S T b n a C value z))
 (lb:derives G(receipt Q n z t y))(lc:derives G(receipt Q n z C V))(go:outcome G M v n D a A t C z out value ca i cb j Z):derives G Z.
Proof.
 pose(p1:=ArithmeticDevelopedPhysicalOperandWorker.pull G P Q M W R v b n a t out z y cash body lb).
 pose(p2:=ArithmeticDevelopedPhysicalOperandWorker.pull G P Q M S T v b n a C value z V cash cod lc).
 eapply(ArithmeticNeutralClassifierReadback.open_receipt G _ _ _ _ n z t y _ lb);intros J f x h m sub rd.
 eapply(ArithmeticNeutralClassifierReadback.open_receipt J _ _ _ _(rn f n)(rn f z)(rn f C)(rn f V)_ ltac:(lift m lc ArithmeticNeutralClassifierReadback.receipt_ren)).
 intros L g u e last csub crd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun k=>g(f k));pose(both:=join _ _ _ _ _ m last).
 pose(O1:=rename_parameters fg O);pose(Q1:=rename_parameters fg Q).
 pose(s:=slots(rn fg n)(rn fg D)(rn fg z)(rn fg A)(rn fg C)(rn fg y)(rn fg V)(rn fg ca)(rn fg i)(rn fg cb)(rn fg j)).
 pose(level:=ltac:(lift both mo conditions_rename):derives L(conditions O1)).
 assert(mq:derives G(conditions Q))by(field cash). pose(reader0:=ltac:(lift both mq conditions_rename):derives L(conditions Q1)).
 assert(r1:derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(rn f t)x h(rn f y)))by(apply and_intro;assumption).
 pose proof(last _ r1)as subj;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in subj.
 assert(r2:derives L(row Q1(rn fg n)Zero(rn fg z)(rn fg C)u e(rn fg V))).
 { rewrite !rename_term_comp in csub,crd;apply and_intro;[exact csub|exact crd]. }
 eapply(ArithmeticFusedMarkedCalleeHistory.from_reads L O1 O1 Q1 Q1 s(rn fg t)(rn g x)(rn g h)u e _ level level reader0 reader0
   ltac:(lift both decl ArithmeticFusedRetainedCalleeFormation.body_ren)ltac:(lift both ep ArithmeticFusedCompactVariableOrigin.typed_ren)subj r2).
 apply ArithmeticFusedMarkedCalleeHistory.consume.
 - pose proof(both _ safe)as sf;cbn[rename_formula]in sf;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in sf;exact sf.
 - intros K l H x0 d0 u0 e0 ext cfg r typing;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(all0:=join _ _ _ _ _ both ext);pose(final:=fun k=>l(fg k)).
   eapply(go K final H(rn final y)(rn final V)x0 d0 u0 e0 all0 cfg).
   + unfold final;unfold lower,ArithmeticParallelPassBounds.acted,s,slots in r|-*;cbn[nth]in r|-*;rewrite !rename_term_comp in r;exact r.
   + cbn[s slots nth]in typing;rewrite !rename_term_comp in typing;exact typing.
   + lift all0 p1 ArithmeticDevelopedPhysicalOperandTransport.receipt_ren.
   + lift all0 p2 ArithmeticDevelopedPhysicalOperandTransport.receipt_ren.
Qed.

(** Each route needs only its own numerical budget. The neutral test is
    made on the common read endpoint, after the remaining physical steps. *)
Inductive purchase G O Q n z t C i : Type :=
| neutral_endpoint v (nl:derives G(Not(lam z)))(bn:derives G(Le n v))(bz:derives G(Le z v))
  (bt:derives G(Le t v))(bc:derives G(Le C v))(sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
| low_domain N v (bank:derives G(room N v))(fund:derives G(reader N Q))
  (bs:derives G(Le(syntax_bound O)v))(bn:derives G(Le(normal_bound O)v))
  (bt:derives G(Le(small n z t)v))(bc:derives G(Le(small n z C)v))(grade:derives G(Le i(Succ Zero))).

Lemma callable G O Q n z t C i (route:purchase G O Q n z t C i):derives G(Imp(lam z)(Le i(Succ Zero))).
Proof. destruct route as [v nl bn bz bt bc sy au|N v bank fund bs bn bt bc low];apply imp_intro.
 - apply false_elim;eapply imp_elim;[apply under;exact nl|apply here].
 - apply under;exact low.
Qed.

Lemma provide G O Q n D A t C z ca i cb j Z (mo:derives G(conditions O))(mq:derives G(conditions Q))
 (formation:derives G(formed O n D A t C ca i cb j))(endpoint:derives G(typed O n D z A))
 (route:purchase G O Q n z t C i)(go:offers G Q n z t C Z):derives G Z.
Proof.
 destruct route as [v nl bn bz bt bc sy au|N v bank fund bs bn bt bc low].
 - pose(norms:=ArithmeticFusedZeroHead.children G O ArithmeticBinaryConstructors.PiNode n A C mo(and_left _ _ _ formation)).
   pose(body:=and_right _ _ _ (and_right _ _ _ formation)).
   exact(neutral G O Q n z t C v Z mo mq(and_right _ _ _ endpoint)(and_right _ _ _ body)(and_right _ _ _ norms)nl bn bz bt bc sy au go).
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.rank_one G O N Q v n D A t C z ca i cb j Z mo bank mq fund bs bn bt bc formation endpoint low).
   intros J f y V m worker lb lc;exact(go J f y V m lb lc).
Qed.

Lemma outcome_up G M v n D a A t C z out value ca i cb j Z J f (m:mv G J f)(go:outcome G M v n D a A t C z out value ca i cb j Z):
 outcome J(rename_parameters f M)(rn f v)(rn f n)(rn f D)(rn f a)(rn f A)(rn f t)(rn f C)(rn f z)(rn f out)(rn f value)
 (rn f ca)(rn f i)(rn f cb)(rn f j)(rename_formula f Z).
Proof.
 intros L g H y V x d u e last cfg low typ p1 p2;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in low. repeat rewrite rename_term_comp in typ.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in p1,p2;repeat rewrite rename_term_comp in p1;repeat rewrite rename_term_comp in p2.
 exact(go L _ H y V x d u e(join _ _ _ _ _ m last)cfg low typ p1 p2).
Qed.
Theorem at_booked G K O P Q M q v b X n D a tag idx F l out label s k u x h z A C total value ca i cb j Z
 (mk:derives G(conditions K))(mo:derives G(conditions O))
 (formed0:derives G(formed O n D A(s 3)C ca i cb j))
 (route:purchase G O Q n z(s 3)C i)(inc:derives G(ArithmeticTypedSourceTransfer.includes O P))
 (tab:derives G(ArithmeticLiftedPassConstructors.tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:ArithmeticProjectedRawInput.scoped G n a)
 (actual:derives G(ArithmeticDevelopedSelectedContractum.run(ArithmeticDevelopedSelectedContractum.fields q a tag idx)F l n out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row K n k u x a h z))(endpoint:derives G(typed O n D z A))
 (source_size:derives G(Le(normal_bound K)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (cash:derives G(prices P Q M v b))(nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cbound:derives G(Le C b))
 (go:outcome G M v n D(s 0)A(s 3)C z out value ca i cb j Z):derives G Z.
Proof.
 assert(residual:derives G(readable P n(s 0)z)).
 { eapply(ArithmeticDevelopedPhysicalOperandTransport.swept_endpoint G K P O q n a tag idx F l out label s k u x h z D A X _
     mk ltac:(field cash) tab mr scope actual book endpoint source_size run_size bs bn).
   intros J f e m small tz rd;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename;eapply ArithmeticReadbackWitness.introduce;exact rd. }
 pose(norms:=ArithmeticFusedZeroHead.children G O ArithmeticBinaryConstructors.PiNode n A C mo(and_left _ _ _ formed0)).
 pose(body:=and_right _ _ _ (and_right _ _ _ formed0)).
 pose(transfer:=fun k t(d:derives G(nf O k t))=>ArithmeticTypedSourceTransfer.auxiliary G O P ArithmeticNormalizedProgram.Normal [k;t] inc d).
 assert(left:derives G(booked P(q 3)(q 2)b n(s 0)(s 3)out z)).
 { unfold booked;apply and_intro;[exact nb|apply and_intro;[exact tb|apply and_intro;[exact(transfer _ _ (and_right _ _ _ body))|
   apply and_intro;[exact mr|apply and_intro;[field actual|exact residual]]]]]. }
 destruct advanced as [W R model0 sub0 region entries relation checked modelled edge sc0 sc1].
 assert(right:derives G(booked P W R b n(s 0)C value z)).
 { unfold booked;apply and_intro;[exact nb|apply and_intro;[exact cbound|apply and_intro;[exact(transfer _ _ (and_right _ _ _ norms))|
   apply and_intro;[exact model0|apply and_intro;[exact sub0|exact residual]]]]]. }

 pose(safe:=callable _ _ _ _ _ _ _ _ route).
 eapply(provide G O Q n D A(s 3)C z ca i cb j Z mo ltac:(field cash) formed0 endpoint route).
 intros J f y V m lb lc.
 eapply(finish J(rename_parameters f O)(rename_parameters f P)(rename_parameters f Q)(rename_parameters f M)(rn f(q 3))(rn f(q 2))(rn f W)(rn f R)
 (rn f v)(rn f b)(rn f n)(rn f D)(rn f(s 0))(rn f A)(rn f(s 3))(rn f C)(rn f z)(rn f out)(rn f value)
 (rn f ca)(rn f i)(rn f cb)(rn f j)y V _
 ltac:(lift m mo conditions_rename)ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
 ltac:(lift m (and_right _ _ _ formed0) ArithmeticFusedRetainedCalleeFormation.body_ren)
 ltac:(lift m endpoint ArithmeticFusedCompactVariableOrigin.typed_ren)
 ltac:(pose proof(m _ safe)as sf;cbn[rename_formula]in sf;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in sf;exact sf)
 ltac:(lift m left ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)ltac:(lift m right ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)lb lc).
 eapply outcome_up;[exact m|exact go].
Qed.

Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation instance:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation reserve:=ArithmeticDevelopedPhysicalOperandWorker.reserve.
Local Abbreviation limits:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Definition neutral_seed n z t C:=it 306(sum[n;z;t;C]).
Definition worker_size O n z t C:=sum[syntax_bound O;normal_bound O;small n z t;small n z C].
Definition worker_seed O n z t C:=it 10000(worker_size O n z t C).
Definition reader_seed O n z t C:=reserve(instance(worker_seed O n z t C)Zero Zero Zero Zero).
Definition allocated G O n z t C i price Z:=forall J f Q,mv G J f->derives J(conditions Q)->
 derives J(limits Q(it 256(rn f price)))->purchase J(rename_parameters f O)Q(rn f n)(rn f z)(rn f t)(rn f C)(rn f i)->derives J(rename_formula f Z).

(** Construct the reader from the actual depth, endpoint and two binder
    expressions. Its cap can be used to fund the physical suffix. *)
Theorem buy_neutral G O n z t C i Z (nl:derives G(Not(lam z)))
 (go:allocated G O n z t C i(neutral_seed n z t C)Z):derives G Z.
Proof.
 pose(v:=sum[n;z;t;C]).
 eapply(ArithmeticSourceModelWitnesses.with_model G(neutral_seed n z t C));intros J f R B T A m _ _ _ _ mq.
 pose(seed:=rn f(neutral_seed n z t C)). pose(Q:=instance seed R B T A).
 eapply(go J f Q m mq).
 - exact(ArithmeticSourceModelWitnesses.carriers J seed seed(reflexive _ _)).
 - eapply(neutral_endpoint _ _ _ _ _ _ _ _ (rn f v));[nonlam m nl| | | | | |].
   + apply(m(Le n v));unfold v;ArithmeticFusedZeroSelection.pick.
   + apply(m(Le z v));unfold v;ArithmeticFusedZeroSelection.pick.
   + apply(m(Le t v));unfold v;ArithmeticFusedZeroSelection.pick.
   + apply(m(Le C v));unfold v;ArithmeticFusedZeroSelection.pick.
   + change(derives J(Le(it 306(rn f v))(ArithmeticTypedModelSyntax.syntax_limit seed))).
     unfold seed,neutral_seed;rewrite ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTypedModelSyntax.syntax_cover.
   + change(derives J(Le(it 306(rn f v))(ArithmeticTypedModelSyntax.normal_limit seed))).
     unfold seed,neutral_seed;rewrite ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTypedModelSyntax.normal_cover.
Qed.

(** The general endpoint at small domain grade uses two purchased models.
    Their prices are functions of the input bounds and term codes alone. *)
Theorem buy_low G O n z t C i Z (grade:derives G(Le i(Succ Zero)))
 (go:allocated G O n z t C i(reader_seed O n z t C)Z):derives G Z.
Proof.
 pose(v:=worker_size O n z t C). pose(seed:=worker_seed O n z t C).
 eapply(ArithmeticSourceModelWitnesses.with_model G seed);intros J f R B T A m _ _ _ _ mn.
 pose(N:=instance(rn f seed)R B T A).
 assert(bank:derives J(room N(rn f v))).
 { unfold room;apply and_intro;[exact mn|]. change(derives J(And(Le(it 10000(rn f v))(ArithmeticTypedModelSyntax.syntax_limit(rn f seed)))
    (And(Le(it 10000(rn f v))(rn f seed))(Le(it 10000(rn f v))(ArithmeticTypedModelSyntax.normal_limit(rn f seed)))))).
   unfold seed,worker_seed;rewrite ArithmeticTermTowerBounds.iterate_rename;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|
     apply and_intro;[apply reflexive|apply ArithmeticTypedModelSyntax.normal_cover]]. }
 assert(price:reserve N=rn f(reader_seed O n z t C)).
 { unfold reader_seed;rewrite ArithmeticDevelopedPhysicalOperandWorker.reserve_ren;unfold N,seed.
   rewrite ArithmeticTypedModelSyntax.instance_rename;reflexivity. }
 eapply(ArithmeticSourceModelWitnesses.with_model J(reserve N));intros L g R1 B1 T1 A1 last _ _ _ _ mq.
 pose(h:=rn g(reserve N));pose(Q:=instance h R1 B1 T1 A1);pose(N1:=rename_parameters g N).
 pose(fg:=fun k=>g(f k));pose(both:=join _ _ _ _ _ m last).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply(go L fg Q both mq).
 - unfold fg;rewrite <-rename_term_comp,<-price;exact(ArithmeticSourceModelWitnesses.carriers L h h(reflexive _ _)).
 - eapply(low_domain _ _ _ _ _ _ _ _ N1(rn fg v)).
   + pose proof(last _ bank)as b0;rewrite ArithmeticFusedHigherReturnCost.room_ren,rename_term_comp in b0;exact b0.
   + unfold reader,N1;rewrite <-ArithmeticDevelopedPhysicalOperandWorker.reserve_ren;apply and_intro;
     [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover].
   + apply(both(Le(syntax_bound O)v));unfold v,worker_size;ArithmeticFusedZeroSelection.pick.
   + apply(both(Le(normal_bound O)v));unfold v,worker_size;ArithmeticFusedZeroSelection.pick.
   + rewrite <-ArithmeticDevelopedPhysicalOperandWorker.size_ren;apply(both(Le(small n z t)v));unfold v,worker_size;ArithmeticFusedZeroSelection.pick.
   + rewrite <-ArithmeticDevelopedPhysicalOperandWorker.size_ren;apply(both(Le(small n z C)v));unfold v,worker_size;ArithmeticFusedZeroSelection.pick.
   + exact(both _ grade).
Qed.
End ArithmeticDevelopedPhysicalOperandReturn.
Print Assumptions ArithmeticDevelopedPhysicalOperandReturn.at_booked.
Print Assumptions ArithmeticDevelopedPhysicalOperandReturn.buy_neutral.
Print Assumptions ArithmeticDevelopedPhysicalOperandReturn.buy_low.
