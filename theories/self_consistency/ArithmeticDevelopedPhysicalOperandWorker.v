(** Buy the ordinary substitution and ReadN receipts at the typed operand
    endpoint from the lower worker's two accepting SubstituteForm calls. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFusedPathDeclarationSquarePrice ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticProjectedRawInput ArithmeticTypedSourcePackets
 ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceLambda ArithmeticTypedSourceApplicationReadback
 ArithmeticTypedSourceReadbackBudget ArithmeticFusedOuterCompareRows ArithmeticFusedOuterComparison ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticVariableListBounds ArithmeticNeutralClassifierReadback ArithmeticModelCarrier ArithmeticFusedZeroSelection ArithmeticQuoteOutputSyntax
 ArithmeticFusedHigherReturnCost ArithmeticFusedHigherReturnValue ArithmeticFusedHigherRankTwoReturn ArithmeticFusedHigherRankTwoHistory
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets
 ArithmeticFusedZeroHead ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticRankedLookupInterfaces ArithmeticBoundedQuantifierBlocks
 ArithmeticLiftedPassConstructors ArithmeticDevelopedSelectedContractum ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticQuantifierBlocks ArithmeticReadbackWitness ArithmeticDomainSyntax ArithmeticTypedModelSyntax ArithmeticDevelopedPhysicalOperandTransport.
Module ArithmeticDevelopedPhysicalOperandWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation sum := ArithmeticFusedZeroSelection.sum.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work N rank n a t u := (ArithmeticHereditaryFacts.fact(worker_table N)(Succ(worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [rank;Zero;n;t;a;u]).
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation raw W R a t x := (fact R(Succ W)Substitute[Zero;a;t;x]).
Local Abbreviation receipt Q := (ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation readable := ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation lim := ArithmeticVariableListBounds.limit.
Local Abbreviation sh := ArithmeticTypedSourceSubstituteReadback.scope_heads.
Local Abbreviation wh := ArithmeticTypedSourceSingletonReadback.heads.
Local Abbreviation fits := ArithmeticTypedSourceLeafPackets.fits.
Local Abbreviation cover := ArithmeticTypedSourceSingletonReadback.covers.
Local Abbreviation extent := ArithmeticFusedOuterComparison.extent.
Local Abbreviation room := ArithmeticFusedHigherReturnCost.room.
Local Abbreviation quote N n t := (ArithmeticQuoteOutputSyntax.certificate true(normal_bound N)(normal_table N)n t).
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition inputs N Q W R rank n a t x u :=
 And(conditions N)(And(cover N Q)(And(model W R(Succ W))(And(Le W(syntax_bound N))
 (And(raw W R a t x)(And(fits(syntax_bound N)(sh n a a t))(And(fits(worker_bound N)(wh n(lim n)a a))
 (And(work N rank n a t u)(And(Le(lim n)(syntax_bound N))(And(Le(lim n)(worker_bound N))(raw(syntax_bound Q)(syntax_table Q)a t x)))))))))).
Lemma inputs_ren N Q W R rank n a t x u f:rename_formula f(inputs N Q W R rank n a t x u)=
 inputs(rename_parameters f N)(rename_parameters f Q)(rn f W)(rn f R)(rn f rank)(rn f n)(rn f a)(rn f t)(rn f x)(rn f u).
Proof. unfold inputs;cbn[rename_formula];rewrite conditions_rename,ArithmeticTypedSourceSingletonReadback.covers_rename,model_rename,
 !fact_rename,!ArithmeticTypedSourceLambda.fits_rename,ArithmeticTypedSourceSubstituteReadback.scope_heads_rename,ArithmeticTypedSourceSubstituteReadback.heads_rename,
 !ArithmeticVariableListBounds.limit_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.

Lemma at_scripts G N Q W R rank n a t x u ha ht (r:derives G(inputs N Q W R rank n a t x u))
 (ra:derives G(read N n a ha a))(rt:derives G(read N(Succ n)t ht t)):derives G(receipt Q n a t u).
Proof.
 assert(rd:derives G(readable Q n x u)).
 { eapply(ArithmeticTypedSourceSubstituteReadback.classifier G N Q W R rank n a t x a ha ht t u).
   - unfold ArithmeticTypedSourceSubstituteReadback.input;repeat first[solve[field r|exact ra|exact rt]|apply and_intro].
   - field r. - field r. }
 assert(copy:derives G(raw(syntax_bound Q)(syntax_table Q)a t x))by(field r).
 eapply ex_elim;[exact rd|].
 match goal with |-derives (?A::?D) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=here D A) end.
 unfold shift_formula;rewrite ArithmeticNeutralClassifierReadback.receipt_ren;eapply ArithmeticNeutralClassifierReadback.close;
 [lift m copy fact_rename|exact(and_right _ _ _ h)].
Qed.

Lemma quoted G N Q W R rank n a t x u (r:derives G(inputs N Q W R rank n a t x u))
 (qa:derives G(quote N n a))(qt:derives G(quote N(Succ n)t)):derives G(receipt Q n a t u).
Proof.
 eapply(ArithmeticFusedOuterCompareRows.open_quote G N n a _ qa);intros J f more ha ra.
 eapply(ArithmeticFusedOuterCompareRows.open_quote J(rename_parameters f N)(Succ(rn f n))(rn f t)_ ltac:(lift more qt ArithmeticQuoteOutputSyntax.certificate_rename)).
 intros L g last ht rt;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticNeutralClassifierReadback.receipt_ren.
 pose(fg:=fun j=>g(f j));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more last).
 pose proof(last _ ra)as readA;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in readA.
 cbn[rename_term]in rt;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rt.
 exact(at_scripts L(rename_parameters fg N)(rename_parameters fg Q)(rn fg W)(rn fg R)(rn fg rank)(rn fg n)(rn fg a)(rn fg t)(rn fg x)(rn fg u)(rn g ha)ht
  ltac:(lift both r inputs_ren)readA rt).
Qed.

Definition size n a t := sum[Succ n;a;t;lim n;sum(sh n a a t);sum(wh n(lim n)a a);
 ArithmeticPolynomialWorkerScope.capacity(extent n a t);ArithmeticFusedDomainQuotation.capacity(extent n a t)].
Lemma size_ren n a t f:rn f(size n a t)=size(rn f n)(rn f a)(rn f t).
Proof. unfold size;rewrite ArithmeticFusedOuterComparison.sum_ren;cbn[map];rewrite !ArithmeticFusedOuterComparison.sum_ren,
 ArithmeticTypedSourceSubstituteReadback.scope_heads_rename,ArithmeticTypedSourceSubstituteReadback.heads_rename,!ArithmeticVariableListBounds.limit_rename,
 ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;unfold extent,sum;cbn[fold_right rename_term];reflexivity. Qed.
Definition reserve N := Add(syntax_bound N)(ArithmeticFusedOuterCompareRows.charge N).
Lemma reserve_ren N f:rn f(reserve N)=reserve(rename_parameters f N).
Proof. unfold reserve;cbn[rename_term];rewrite ArithmeticFusedOuterCompareRows.charge_ren;reflexivity. Qed.
Definition reader N Q := And(Le(reserve N)(syntax_bound Q))(Le(reserve N)(normal_bound Q)).
Lemma reader_ren N Q f:rename_formula f(reader N Q)=reader(rename_parameters f N)(rename_parameters f Q).
Proof. unfold reader;cbn[rename_formula];rewrite reserve_ren;reflexivity. Qed.

Local Ltac bought fit top:=eapply transitive;[|exact top];eapply transitive;[|exact fit];unfold size;ArithmeticFusedZeroSelection.pick.
Lemma at_raw G N Q W R rank n a t x u v (bank:derives G(room N v))(mq:derives G(conditions Q))(fund:derives G(reader N Q))
 (fit:derives G(Le(size n a t)v))(nw:derives G(Le W(syntax_bound N)))(copy:derives G(raw W R a t x))(mr:derives G(model W R(Succ W)))
 (na:derives G(nf N n a))(nt:derives G(nf N(Succ n)t))(accepted:derives G(work N rank n a t u)):derives G(receipt Q n a t u).
Proof.
 pose(mn:=and_left _ _ _ bank).
 assert(syn:derives G(Le v(syntax_bound N)))by(eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 10000)|field bank]).
 assert(normal:derives G(Le v(normal_bound N)))by(eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 10000)|field bank]).
 assert(wo:derives G(Le v(worker_bound N)))by(eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 10000)|field bank]).
 pose(cover0:=and_right _ _ _ (ArithmeticTypedSourceReadbackBudget.from_bound G N Q Zero Zero(reserve N)(ArithmeticTypedSourceTransfer.joint _ _ mq)
   (ArithmeticDigitBounds.extend_left _ _ _)(and_left _ _ _ fund)(and_right _ _ _ fund))).
 pose(d:=extent n a t).
 assert(quote0:forall n0 t0,derives G(Le n0 d)->derives G(Le t0 d)->derives G(nf N n0 t0)->derives G(quote N n0 t0)).
 { intros n0 t0 nn tt norm;eapply(ArithmeticFusedDomainQuotation.quote G N d n0 t0 mn);[unfold d;bought fit syn|unfold d;bought fit normal|exact nn|exact tt|exact norm]. }
 eapply(quoted G N Q W R rank n a t x u).
 - unfold inputs;do 10 (apply and_intro;[shelve|]);shelve. Unshelve.
   + exact mn. + exact cover0. + exact mr. + exact nw. + exact copy.
   + unfold sh;cbn[ArithmeticTypedSourceLeafPackets.fits];repeat apply and_intro;try apply eq_reflexivity.
     all:eapply transitive with(t:=sum(sh n a a t));[unfold sh;ArithmeticFusedZeroSelection.pick|bought fit syn].
   + unfold wh;cbn[ArithmeticTypedSourceLeafPackets.fits];repeat apply and_intro;try apply eq_reflexivity.
     all:eapply transitive with(t:=sum(wh n(lim n)a a));[unfold wh;ArithmeticFusedZeroSelection.pick|bought fit wo].
   + exact accepted. + bought fit syn. + bought fit wo.
   + eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact nw|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(and_left _ _ _ fund)]]|exact mr|exact(original_model _ _ mq)|exact copy].
 - eapply quote0;[eapply transitive;[apply successor_right,reflexive|unfold d,extent;ArithmeticFusedZeroSelection.pick]|unfold d,extent;ArithmeticFusedZeroSelection.pick|exact na].
 - eapply quote0;[unfold d,extent;ArithmeticFusedZeroSelection.pick|unfold d,extent;ArithmeticFusedZeroSelection.pick|exact nt].
Qed.

Theorem at_worker G N Q rank n a t u v (bank:derives G(room N v))(mq:derives G(conditions Q))(fund:derives G(reader N Q))
 (fit:derives G(Le(size n a t)v))(na:derives G(nf N n a))(nt:derives G(nf N(Succ n)t))
 (accepted:derives G(work N rank n a t u)):derives G(receipt Q n a t u).
Proof.
 assert(small:forall x,ArithmeticFusedZeroSelection.position x [Succ n;a;t;lim n;sum(sh n a a t);sum(wh n(lim n)a a);
     ArithmeticPolynomialWorkerScope.capacity(extent n a t);ArithmeticFusedDomainQuotation.capacity(extent n a t)]->derives G(Le x v))
   by(intros x at0;eapply transitive;[eapply ArithmeticFusedZeroSelection.component;exact at0|exact fit]).
 assert(nn:derives G(Le(Succ n)v))by(apply small;apply ArithmeticFusedZeroSelection.first).
 assert(aa:derives G(Le a v))by(apply small;apply ArithmeticFusedZeroSelection.further,ArithmeticFusedZeroSelection.first).
 assert(tt0:derives G(Le t v))by(apply small;do 2 apply ArithmeticFusedZeroSelection.further;apply ArithmeticFusedZeroSelection.first).
 pose(n0:=transitive _ _ _ _ (successor_right G n n(reflexive _ _))nn).
 pose(mn:=and_left _ _ _ bank).
 assert(credit:derives G(Le(it 3413 v)(syntax_bound N)))by(eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 3413 10000);apply PeanoNat.Nat.leb_le;reflexivity|field bank]).
 pose(top:=ArithmeticTermTowerBounds.increasing 652 G v).
 pose(sc:=ArithmeticFusedRetainedPaidReturn.scope G N v).
 eapply(ArithmeticProjectedRawInput.observe G v n Zero a t _ (sc n a mn credit(transitive _ _ _ _ n0 top)(transitive _ _ _ _ aa top)na)
   (sc(Succ n)t mn credit(transitive _ _ _ _ nn top)(transitive _ _ _ _ tt0 top)nt)(zero _ _)n0 aa tt0).
 intros J f x more [R mr sub0 scope0 bx];rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 pose proof(more _ fit)as fit0;cbn[rename_formula]in fit0;rewrite size_ren in fit0.
 eapply(at_raw J(rename_parameters f N)(rename_parameters f Q)_ R(rn f rank)(rn f n)(rn f a)(rn f t)x(rn f u)(rn f v)
   ltac:(lift more bank ArithmeticFusedHigherReturnCost.room_ren)ltac:(lift more mq conditions_rename)ltac:(lift more fund reader_ren)fit0).
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 153 3413);lia|pose proof(more _ credit)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h].
 - exact sub0. - exact mr.
 - lift more na ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift more nt ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift more accepted ArithmeticHereditaryFacts.fact_rename.
Qed.

(** Run the lower calls at the typed read endpoint. The two returned values
    are related by the worker's dependent typing judgment. Each has an
    ordinary syntactic substitution and a ReadN script in the same reader. *)
Theorem rank_one G P N Q v n D A t C z ca i cb j Z
 (mp:derives G(conditions P))(bank:derives G(room N v))(mq:derives G(conditions Q))(fund:derives G(reader N Q))
 (bs:derives G(Le(syntax_bound P)v))(bn:derives G(Le(normal_bound P)v))
 (bt:derives G(Le(size n z t)v))(bc:derives G(Le(size n z C)v))
 (formed:derives G(ArithmeticFusedRetainedCalleeFormation.certified P n D A t C ca i cb j))
 (endpoint:derives G(ArithmeticFusedCompactVariableOrigin.typed P n D z A))(grade:derives G(Le i(Succ Zero)))
 (use:forall J f y V,mv G J f->
  derives J(ArithmeticFusedHigherReturnValue.point(rename_parameters f N)(Succ Zero)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f z)(rn f cb)y V)->
  derives J(receipt(rename_parameters f Q)(rn f n)(rn f z)(rn f t)y)->
  derives J(receipt(rename_parameters f Q)(rn f n)(rn f z)(rn f C)V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(norms:=ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.PiNode n A C mp(and_left _ _ _ formed)).
 pose(details:=and_right _ _ _ formed). pose(grades:=and_left _ _ _ details). pose(body:=and_right _ _ _ details).
 pose(dom:=and_left _ _ _ grades). pose(cod:=and_right _ _ _ grades).
 assert(arg:derives G(ArithmeticSourceBinderOffsets.input P n D z A ca i)).
 { apply and_intro;[exact endpoint|apply and_intro;[apply and_intro;[exact(and_left _ _ _ dom)|exact(and_left _ _ _ norms)]|exact(and_right _ _ _ dom)]]. }
 assert(rows:derives G(ArithmeticFusedOuterSourceSelect.work true P n D A t C cb)).
 { apply and_intro;[apply and_intro;[exact(and_left _ _ _ cod)|exact(and_right _ _ _ norms)]|apply and_intro;[exact(and_right _ _ _ body)|exact(and_left _ _ _ body)]]. }
 pose(out:=ArithmeticFusedHigherRankTwoReturn.run G P N n D A z ca i t C cb v mp bank bs bn arg grade rows).
 pose(inc:=ArithmeticFusedHigherRankTwoHistory.covers G P N v mp bank bs bn).
 pose(transfer:=fun k x(h:derives G(nf P k x))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [k;x] inc h).
 assert(nz:derives G(nf N n z))by(exact(transfer n z(and_right _ _ _ endpoint))).
 assert(nt:derives G(nf N(Succ n)t))by(exact(transfer (Succ n)t(and_right _ _ _ body))).
 assert(nc:derives G(nf N(Succ n)C))by(exact(transfer (Succ n)C(and_right _ _ _ norms))).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact out];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(ArithmeticFusedHigherReturnCost.output v)F);pose(pair:=here L F) end.
 pose(f:=fun k=>2+k). pose(N1:=rename_parameters f N). pose(Q1:=rename_parameters f Q).
 pose(w:=and_left _ _ _ pair).
 pose(rb:=ltac:(lift m bank ArithmeticFusedHigherReturnCost.room_ren):derives _ (room N1(rn f v))).
 pose(rq:=ltac:(lift m mq conditions_rename):derives _ (conditions Q1)).
 pose(rf:=ltac:(lift m fund reader_ren):derives _ (reader N1 Q1)).
 pose(nz1:=ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename):derives _ (nf N1(rn f n)(rn f z))).
 apply(use _ f (Var 1)(Var 0)m pair).
 - eapply(at_worker _ N1 Q1(Succ Zero)(rn f n)(rn f z)(rn f t)(Var 1)(rn f v)rb rq rf).
   + pose proof(m _ bt)as fit;cbn[rename_formula]in fit;rewrite size_ren in fit;exact fit.
   + exact nz1. + lift m nt ArithmeticHereditaryNormalSyntax.normal_rename. + exact(and_left _ _ _ w).
 - eapply(at_worker _ N1 Q1(Succ Zero)(rn f n)(rn f z)(rn f C)(Var 0)(rn f v)rb rq rf).
   + pose proof(m _ bc)as fit;cbn[rename_formula]in fit;rewrite size_ren in fit;exact fit.
   + exact nz1. + lift m nc ArithmeticHereditaryNormalSyntax.normal_rename. + exact(and_left _ _ _ (and_right _ _ _ w)).
Qed.

Local Abbreviation limit := ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation radius := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation paid_read := ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.

Definition prices P Q M v b := And(conditions P)(And(conditions Q)(And(conditions M)
 (And(limit P(it 1150 v))(And(Le(normal_bound Q)(it 1451 v))(And(radius v M)
 (And(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound P))
     (Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound P)))))))).
Lemma prices_ren P Q M v b f:rename_formula f(prices P Q M v b)=
 prices(rename_parameters f P)(rename_parameters f Q)(rename_parameters f M)(rn f v)(rn f b).
Proof. unfold prices;cbn[rename_formula];rewrite !conditions_rename,ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,
 !ArithmeticTermTowerBounds.iterate_rename,ArithmeticFusedPathDeclarationSquarePrice.radius_ren,
 ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;reflexivity. Qed.

Definition source_row P W R b n a t y z := And(Le(Succ n)b)(And(Le t b)(And(nf P(Succ n)t)
 (And(model W R(Succ W))(And(raw W R a t y)(readable P n a z))))).
Lemma source_row_ren P W R b n a t y z f:rename_formula f(source_row P W R b n a t y z)=
 source_row(rename_parameters f P)(rn f W)(rn f R)(rn f b)(rn f n)(rn f a)(rn f t)(rn f y)(rn f z).
Proof. unfold source_row;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,model_rename,fact_rename,
 ArithmeticTypedSourceApplicationReadback.readable_rename;reflexivity. Qed.

Lemma pull_script G P Q M W R v b n a t y z h u
 (fund:derives G(prices P Q M v b))(src:derives G(source_row P W R b n a t y z))
 (residual:derives G(read P n a h z))(lower:derives G(receipt Q n z t u)):derives G(paid_read M v n a t y u).
Proof.
 eapply(ArithmeticNeutralClassifierReadback.open_receipt G _ _ _ _ n z t u _ lower);intros J f x e m sub rd.
 rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren.
 pose proof(m _ fund)as cash;rewrite prices_ren in cash. pose proof(m _ src)as input;rewrite source_row_ren in input.
 eapply(ArithmeticDevelopedPhysicalOperandTransport.normal_component J(rename_parameters f P)(rename_parameters f Q)(rename_parameters f M)
 (rn f W)(rn f R)(rn f v)(rn f b)(rn f n)(rn f a)(rn f z)(rn f h)(rn f t)(rn f y)x e(rn f u));
 first[field cash|field input|lift m residual ArithmeticTypedSourcePackets.read_rename|apply and_intro;[exact sub|exact rd]].
Qed.

Lemma pull G P Q M W R v b n a t y z u (fund:derives G(prices P Q M v b))
 (src:derives G(source_row P W R b n a t y z))(lower:derives G(receipt Q n z t u)):derives G(paid_read M v n a t y u).
Proof.
 assert(seen:derives G(readable P n a z))by(field src).
 eapply ex_elim;[exact seen|];unfold shift_formula;rewrite ArithmeticDevelopedPhysicalOperandTransport.receipt_ren.
 match goal with |-derives (?F::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(witness:=here L F) end.
 eapply(pull_script _ (rename_parameters S P)(rename_parameters S Q)(rename_parameters S M)(rn S W)(rn S R)(rn S v)(rn S b)
   (rn S n)(rn S a)(rn S t)(rn S y)(rn S z)(Var 0)(rn S u));
 [lift m fund prices_ren|lift m src source_row_ren|exact(and_right _ _ _ witness)|lift m lower ArithmeticNeutralClassifierReadback.receipt_ren].
Qed.

(** Apply both reconstructions at the actual physical run. The initial
    booked operand and its one-sweep value may both still reduce to z. *)
Theorem at_booked G K O N P Q M q v b X w n D a tag idx F l out label s k u x h z A C total value ca i cb j Z
 (mk:derives G(conditions K))(mo:derives G(conditions O))(bank:derives G(room N w))(fund:derives G(reader N Q))
 (ps:derives G(Le(syntax_bound O)w))(pn:derives G(Le(normal_bound O)w))
 (bt:derives G(Le(size n z(s 3))w))(bc:derives G(Le(size n z C)w))
 (formed:derives G(ArithmeticFusedRetainedCalleeFormation.certified O n D A(s 3)C ca i cb j))
 (grade:derives G(Le i(Succ Zero)))(inc:derives G(ArithmeticTypedSourceTransfer.includes O P))
 (tab:derives G(ArithmeticLiftedPassConstructors.tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:ArithmeticProjectedRawInput.scoped G n a)
 (actual:derives G(ArithmeticDevelopedSelectedContractum.run(ArithmeticDevelopedSelectedContractum.fields q a tag idx)F l n out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row K n k u x a h z))(endpoint:derives G(typed O n D z A))
 (source_size:derives G(Le(normal_bound K)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (cash:derives G(prices P Q M v b))(nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cbound:derives G(Le C b))
 (use:forall J f y V,mv G J f->
  derives J(ArithmeticFusedHigherReturnValue.point(rename_parameters f N)(Succ Zero)(rn f n)(rn f D)(rn f A)(rn f(s 3))(rn f C)(rn f z)(rn f cb)y V)->
  derives J(paid_read(rename_parameters f M)(rn f v)(rn f n)(rn f(s 0))(rn f(s 3))(rn f out)y)->
  derives J(paid_read(rename_parameters f M)(rn f v)(rn f n)(rn f(s 0))(rn f C)(rn f value)V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(residual:derives G(readable P n(s 0)z)).
 { eapply(ArithmeticDevelopedPhysicalOperandTransport.swept_endpoint G K P O q n a tag idx F l out label s k u x h z D A X _
     mk ltac:(field cash) tab mr scope actual book endpoint source_size run_size bs bn).
   intros J f e m small tz rd;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename;eapply ArithmeticReadbackWitness.introduce;exact rd. }
 pose(norms:=ArithmeticFusedZeroHead.children G O ArithmeticBinaryConstructors.PiNode n A C mo(and_left _ _ _ formed)).
 pose(body:=and_right _ _ _ (and_right _ _ _ formed)).
 pose(transfer:=fun k t(d:derives G(nf O k t))=>ArithmeticTypedSourceTransfer.auxiliary G O P ArithmeticNormalizedProgram.Normal [k;t] inc d).
 assert(left:derives G(source_row P(q 3)(q 2)b n(s 0)(s 3)out z)).
 { unfold source_row;apply and_intro;[exact nb|apply and_intro;[exact tb|apply and_intro;[exact(transfer _ _ (and_right _ _ _ body))|
   apply and_intro;[exact mr|apply and_intro;[field actual|exact residual]]]]]. }
 destruct advanced as [W R model0 sub0 region entries relation checked modelled edge sc0 sc1].
 assert(right:derives G(source_row P W R b n(s 0)C value z)).
 { unfold source_row;apply and_intro;[exact nb|apply and_intro;[exact cbound|apply and_intro;[exact(transfer _ _ (and_right _ _ _ norms))|
   apply and_intro;[exact model0|apply and_intro;[exact sub0|exact residual]]]]]. }
 eapply(rank_one G O N Q w n D A(s 3)C z ca i cb j Z mo bank ltac:(field cash) fund ps pn bt bc formed endpoint grade).
 intros J f y V m results lb lc;apply(use J f y V m results).
 - eapply(pull J(rename_parameters f P)(rename_parameters f Q)(rename_parameters f M)(rn f(q 3))(rn f(q 2))(rn f v)(rn f b)
    (rn f n)(rn f(s 0))(rn f(s 3))(rn f out)(rn f z)y ltac:(lift m cash prices_ren)ltac:(lift m left source_row_ren)lb).
 - eapply(pull J(rename_parameters f P)(rename_parameters f Q)(rename_parameters f M)(rn f W)(rn f R)(rn f v)(rn f b)
    (rn f n)(rn f(s 0))(rn f C)(rn f value)(rn f z)V ltac:(lift m cash prices_ren)ltac:(lift m right source_row_ren)lc).
Qed.
End ArithmeticDevelopedPhysicalOperandWorker.
Print Assumptions ArithmeticDevelopedPhysicalOperandWorker.at_worker.
Print Assumptions ArithmeticDevelopedPhysicalOperandWorker.rank_one.
Print Assumptions ArithmeticDevelopedPhysicalOperandWorker.at_booked.
