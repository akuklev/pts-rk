(** Pay for substitution in an enclosing application from the two actual
    child substitution/read rows. The normalized operator determines whether
    a further binder substitution is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticCapturedBinderRows 
 ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticStandardBetaBounds
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicTargetWindow
 ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedCalleeReceipt
 ArithmeticFusedFixedStandardRead ArithmeticFusedZeroApplication ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticDiscreteOrder ArithmeticNormalConstructors ArithmeticNormalizedProgram ArithmeticSubstitutionConstructors ArithmeticBetaPrefix
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFactTransport ArithmeticQuoteOutputSyntax
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingOperator ArithmeticCapturedLowerEntry
 ArithmeticFusedReturnGradeInduction ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEnclosingApplicationPayment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation nq:=ArithmeticNormalizedProgram.query. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation mark:=ArithmeticBetaPrefix.marker.
Local Abbreviation raw Q z t y:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;z;t;y]).
Local Ltac pick:=ArithmeticFusedZeroSelection.pick.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition value_bound U:=Add U(app U U).
Definition request Q:=let U:=normal_bound Q in let T:=app U U in let V:=value_bound U in sum
 [syntax_bound Q;U;it 256(it 128 U);nq ArithmeticNormalizedProgram.AtomicNormal[U;T];nq ArithmeticNormalizedProgram.Normal[U;T];
 ArithmeticPolynomialWorkerScope.capacity V;ArithmeticFusedDomainQuotation.capacity V].
Definition raw_bound Q:=let B:=syntax_bound Q in let U:=normal_bound Q in invoke Substitute[Zero;B;app B B;app U U].
Definition cap Q S:=let U:=normal_bound Q in sum[syntax_bound Q;U;app U U;Add U U;it 256(request Q);binary CConversion mark S;S;raw_bound Q].
Definition price K v:=And(Le(it 2202 v)(syntax_bound K))(Le(it 2202 v)(normal_bound K)).
Local Lemma value_ren u f:rn f(value_bound u)=value_bound(rn f u).
Proof. unfold value_bound;cbn[rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Lemma request_ren Q f:rn f(request Q)=request(rename_parameters f Q).
Proof. unfold request,sum,nq,ArithmeticNormalizedProgram.query;cbn[fold_right rename_term].
 rewrite !ArithmeticTermTowerBounds.iterate_rename,!ArithmeticCallSyntax.invoke_rename,!ArithmeticPolynomialWorkerScope.capacity_rename,
 !ArithmeticFusedDomainQuotation.capacity_rename,!value_ren;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma cap_ren Q S f:rn f(cap Q S)=cap(rename_parameters f Q)(rn f S).
Proof. unfold cap,raw_bound,sum;cbn[fold_right rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,
 ArithmeticTermTowerBounds.iterate_rename,request_ren,ArithmeticCallSyntax.invoke_rename;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Lemma pay_ren K v f:rename_formula f(price K v)=price(rename_parameters f K)(rn f v).
Proof. apply ArithmeticDevelopedEnclosingReplay.price_ren. Qed.
Local Ltac pair_le:=apply ArithmeticStructuralCallBounds.pair_monotone.
Local Lemma query_two G op n t U B (hn:derives G(Le n U))(ht:derives G(Le t B)):
 derives G(Le(nq op[n;t])(nq op[U;B])).
Proof. unfold nq,ArithmeticNormalizedProgram.query,invoke;cbn[tuple_term];pair_le;[apply reflexive|pair_le;[exact hn|pair_le;[exact ht|apply reflexive]]]. Qed.
Local Lemma within G Q K v S (mq:derives G(conditions Q))(mk:derives G(conditions K))(hv:derives G(Le(cap Q S)v))(cash:derives G(price K v)):
 derives G(inc Q K).
Proof.
 pose(grow:=transitive G _ _ _ hv(ArithmeticTermTowerBounds.increasing 2202 G v)).
 apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro]].
 - eapply transitive;[|eapply transitive;[exact grow|exact(and_left _ _ _ cash)]];unfold cap;pick.
 - eapply transitive;[|eapply transitive;[exact grow|exact(and_right _ _ _ cash)]];unfold cap;pick.
Qed.

(** Both raw child substitutions belong to the same original cutoff. *)
Lemma at_raw G Q K S n z f a l d F r e X (mq:derives G(conditions Q))(mk:derives G(conditions K))(cash:derives G(price K(cap Q S)))
 (left:derives G(row Q n Zero z f l d F))(right:derives G(row Q n Zero z a r e X)):
 derives G(raw K z(app f a)(app l r)).
Proof.
 pose(qk:=within G Q K(cap Q S)S mq mk(reflexive _ _)cash).
 pose(lraw:=and_left _ _ _ left);pose(rraw:=and_left _ _ _ right).
 pose(ll:=and_right _ _ _ left);pose(rr:=and_right _ _ _ right).
 pose(B:=syntax_bound Q);pose(U:=normal_bound Q).
 pose(field0:=fun t y i (x:derives G(raw Q z t y))=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[Zero;z;t;y]i x)).
 assert(big:derives G(Le(invoke Substitute[Zero;z;app f a;app l r])(raw_bound Q))).
 { unfold raw_bound,invoke;cbn[tuple_term];pair_le;[apply reflexive|pair_le;[apply reflexive|pair_le;[exact(field0 _ _ 1 lraw)|pair_le]]].
   - apply ArithmeticStandardBetaBounds.binary_monotone;[exact(field0 _ _ 2 lraw)|exact(field0 _ _ 2 rraw)].
   - pair_le;[apply ArithmeticStandardBetaBounds.binary_monotone;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 ll)|exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 rr)]|apply reflexive]. }
 eapply(ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.AppNode (syntax_bound K)(syntax_table K)Zero z z f a l r).
 - exact(original_model _ _ mk).
 - apply eq_reflexivity.
 - exact(ArithmeticTypedSourceTransfer.numeric G Q K Substitute _ qk lraw).
 - exact(ArithmeticTypedSourceTransfer.numeric G Q K Substitute _ qk rraw).
 - eapply transitive;[exact big|eapply transitive;[|exact(and_left _ _ _ cash)]].
   eapply transitive;[|apply ArithmeticTermTowerBounds.increasing];unfold cap;pick.
Qed.

Local Lemma close G K n z t raw0 y v (sub:derives G(raw K z t raw0))(br:derives G(Le raw0 v))(whole:derives G(fee K v n raw0 y)):
 derives G(paid K v n z t y).
Proof.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G K v n raw0 y _ whole);intros J f h more bh rd.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren.
 eapply(ArithmeticFusedCalleeReceipt.pack J(rename_parameters f K)(rn f v)(rn f n)(rn f z)(rn f t)(rn f y)(rn f raw0)h(more _ br)bh).
 apply and_intro;[lift more sub fact_rename|exact rd].
Qed.

Local Lemma quote_application G Q H n l d F r e X (U:=normal_bound Q)(T:=app F X)(V:=value_bound U)
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(qh:derives G(inc Q H))(enough:derives G(ArithmeticFusedSymbolicLambdaReturn.price Q H))
 (s0:derives G(Le(request Q)(syntax_bound H)))(h0:derives G(Le(request Q)(normal_bound H)))
 (left:derives G(read Q n l d F))(right:derives G(read Q n r e X))(nl:derives G(Not(lambda F))):
 derives G(ArithmeticQuoteOutputSyntax.certificate true(normal_bound H)(normal_table H)n T).
Proof.
 pose(bn:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 left).
 pose(bf:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 left).
 pose(bx:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 right).
 pose(bt:=ArithmeticStandardBetaBounds.binary_monotone G TApp _ _ _ _ bf bx).
 pose(nfF:=ArithmeticDevelopedEnclosingPayment.normal_endpoint G Q H n l d F mq mh qh enough left).
 pose(nfX:=ArithmeticDevelopedEnclosingPayment.normal_endpoint G Q H n r e X mq mh qh enough right).
 pose(aF:=ArithmeticFusedZeroApplication.normal_nonlambda G H n F mh nfF nl).
 assert(budget:forall op,derives G(Le(nq op[U;app U U])(request Q))->derives G(Le(nq op[n;T])(normal_bound H))).
 { intros op cost;eapply transitive;[exact(query_two _ _ _ _ _ _ bn bt)|exact(transitive _ _ _ _ cost h0)]. }
 pose(aT:=ArithmeticNormalConstructors.node G ArithmeticBinaryConstructors.AppNode(normal_bound H)(syntax_table H)(Succ(syntax_bound H))(normal_table H)n F X
  (normal_model _ _ mh)aF nfX(budget ArithmeticNormalizedProgram.AtomicNormal ltac:(unfold request;pick))).
 pose(nT:=ArithmeticNormalConstructors.atomic G(normal_bound H)(syntax_table H)(Succ(syntax_bound H))(normal_table H)n T
  (normal_model _ _ mh)aT(budget ArithmeticNormalizedProgram.Normal ltac:(unfold request;pick))).
 eapply(ArithmeticFusedDomainQuotation.quote G H V n T mh).
 - eapply transitive;[|exact s0];unfold request;pick.
 - eapply transitive;[|exact h0];unfold request;pick.
 - eapply transitive;[exact bn|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact bt|apply ArithmeticDigitBounds.extend_left].
 - exact nT.
Qed.

Local Lemma raw_size G Q S n l d F r e X (left:derives G(read Q n l d F))(right:derives G(read Q n r e X)):
 derives G(Le(app l r)(it 2202(cap Q S))).
Proof.
 eapply transitive;[|apply ArithmeticTermTowerBounds.increasing].
 eapply transitive;[apply ArithmeticStandardBetaBounds.binary_monotone;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 left)|
 exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 right)]|unfold cap;pick].
Qed.
Local Lemma from_diagonal G Q H K S n l d F r e X j (mq:derives G(conditions Q))(mh:derives G(conditions H))(mk:derives G(conditions K))
 (left:derives G(read Q n l d F))(right:derives G(read Q n r e X))(last:derives G(read H n(app F X)j(app F X)))
 (lim:derives G(Le(normal_bound H)(it 256(request Q))))(cash:derives G(price K(cap Q S))):derives G(fee K(it 2202(cap Q S))n(app l r)(app F X)).
Proof.
 pose(L:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n l d F).
 pose(R:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n r e X).
 pose(rawb:=ArithmeticStandardBetaBounds.binary_monotone G TApp _ _ _ _ (L 1 left)(R 1 right)).
 pose(valb:=ArithmeticStandardBetaBounds.binary_monotone G TApp _ _ _ _ (L 3 left)(R 3 right)).
 pose(cost:=ArithmeticAdditionOrder.monotone G _ _ _ _ (L 2 left)(R 2 right)).
 eapply(ArithmeticDevelopedEnclosingReplay.from_children G Q H K(cap Q S)n l d F r e X j(app F X)mq mh mk left right last);[|exact cash].
 unfold ArithmeticDevelopedEnclosingReplay.fits;do 5(apply and_intro;[shelve|]);shelve. Unshelve.
 - eapply transitive;[exact(L 0 left)|unfold cap;pick].
 - eapply transitive;[exact rawb|unfold cap;pick].
 - eapply transitive;[exact valb|unfold cap;pick].
 - eapply transitive;[exact cost|unfold cap;pick].
 - eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 last)|eapply transitive;[exact lim|unfold cap;pick]].
 - eapply transitive;[exact valb|unfold cap;pick].
Qed.
Local Lemma from_quote G Q H K S n l d F r e X (mq:derives G(conditions Q))(mh:derives G(conditions H))(mk:derives G(conditions K))
 (left:derives G(read Q n l d F))(right:derives G(read Q n r e X))(cert:derives G(ArithmeticQuoteOutputSyntax.certificate true(normal_bound H)(normal_table H)n(app F X)))
 (lim:derives G(Le(normal_bound H)(it 256(request Q))))(cash:derives G(price K(cap Q S))):derives G(fee K(it 2202(cap Q S))n(app l r)(app F X)).
Proof.
 eapply ex_elim;[exact cert|];unfold shift_formula;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename,cap_ren,!ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?A::?C) _=>pose(J:=A::C);pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
   pose(last:=and_right _ _ _ (and_right _ _ _ (here C A)))end.
 eapply(from_diagonal J(rename_parameters Datatypes.S Q)(rename_parameters Datatypes.S H)(rename_parameters Datatypes.S K)(rn Datatypes.S S)(rn Datatypes.S n)
 (rn Datatypes.S l)(rn Datatypes.S d)(rn Datatypes.S F)(rn Datatypes.S r)(rn Datatypes.S e)(rn Datatypes.S X)(Var 0));
 [lift m mq conditions_rename|lift m mh conditions_rename|lift m mk conditions_rename|lift m left ArithmeticTypedSourcePackets.read_rename|
 lift m right ArithmeticTypedSourcePackets.read_rename| | |].
 - unfold shift_term in last;rewrite ArithmeticBinaryConstructors.binary_rename in last;exact last.
 - pose proof(m _ lim)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename,request_ren in h;exact h.
 - pose proof(m _ cash)as h;rewrite pay_ren,cap_ren in h;exact h.
Qed.

(** The normalized nonlambda operator is atomic. Quoting the application
    of the two computed normal forms pays its entire read, including both
    original child scripts. No typing of either intermediate raw is needed. *)
Theorem at_neutral G Q K S n z f a l d F r e X (mq:derives G(conditions Q))(mk:derives G(conditions K))(cash:derives G(price K(cap Q S)))
 (left:derives G(row Q n Zero z f l d F))(right:derives G(row Q n Zero z a r e X))(nl:derives G(Not(lambda F))):
 derives G(paid K(it 2202(cap Q S))n z(app f a)(app F X)).
Proof.
 pose(df:=and_right _ _ _ left);pose(dx:=and_right _ _ _ right).
 eapply close;[exact(at_raw G Q K S n z f a l d F r e X mq mk cash left right)|exact(raw_size _ Q S _ _ _ _ _ _ _ df dx)|].
 eapply(ArithmeticSourceModelWitnesses.with_model G(request Q));intros J g R N T A more _ _ _ _ mh.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename,cap_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose(Q1:=rename_parameters g Q);pose(K1:=rename_parameters g K);pose(B:=rn g(request Q));pose(H:=ArithmeticTypedModelSyntax.instance B R N T A).
 assert(eq:B=request Q1)by apply request_ren.
 pose(mq1:=ltac:(lift more mq conditions_rename):derives J(conditions Q1)).
 pose(mk1:=ltac:(lift more mk conditions_rename):derives J(conditions K1)).
 assert(bs:derives J(Le(request Q1)(syntax_bound H)))by(rewrite <-eq;apply ArithmeticTypedModelSyntax.syntax_cover).
 assert(bh:derives J(Le(request Q1)(normal_bound H)))by(rewrite <-eq;apply ArithmeticTypedModelSyntax.normal_cover).
 assert(qh:derives J(inc Q1 H)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mq1)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mh)|apply and_intro]];
   eapply transitive;[|exact bs| |exact bh];unfold request;pick. }
 assert(room:derives J(ArithmeticFusedSymbolicLambdaReturn.price Q1 H)).
 { apply and_intro;eapply transitive;[|exact bs| |exact bh];unfold request;pick. }
 pose(d1:=ltac:(lift more df ArithmeticTypedSourcePackets.read_rename):derives J(read Q1(rn g n)(rn g l)(rn g d)(rn g F))).
 pose(e1:=ltac:(lift more dx ArithmeticTypedSourcePackets.read_rename):derives J(read Q1(rn g n)(rn g r)(rn g e)(rn g X))).
 pose proof(more _ nl)as non;change(derives J(Not(rename_formula g(lambda F))))in non;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in non.
 pose(cert:=quote_application J Q1 H(rn g n)(rn g l)(rn g d)(rn g F)(rn g r)(rn g e)(rn g X)mq1 mh qh room bs bh d1 e1 non).
 eapply(from_quote J Q1 H K1(rn g S)(rn g n)(rn g l)(rn g d)(rn g F)(rn g r)(rn g e)(rn g X)mq1 mh mk1 d1 e1 cert).
 - rewrite <-eq;exact(and_right _ _ _ (ArithmeticSourceModelWitnesses.carriers J B B(reflexive _ _))).
 - pose proof(more _ cash)as h;rewrite pay_ren,cap_ren in h;exact h.
Qed.

Local Lemma from_binder G Q R K n l d ann b r e X v h y (S:=normal_bound R)(mq:derives G(conditions Q))(mr:derives G(conditions R))(mk:derives G(conditions K))
 (left:derives G(read Q n l d(lam ann b)))(right:derives G(read Q n r e X))(sub:derives G(row R n Zero X b v h y))
 (cash:derives G(price K(cap Q S))):derives G(fee K(it 2202(cap Q S))n(app l r)y).
Proof.
 pose(L:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n l d(lam ann b)).
 pose(U:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n r e X).
 pose(V:=ArithmeticSourceSubstitutionReadbackPrice.read_field G R n v h y).
 pose(rd:=and_right _ _ _ sub).
 eapply(ArithmeticDevelopedEnclosingReplay.at_operands G Q Q R K(cap Q S)n l d ann b r e X v h y mq mq mr mk left right sub);[|exact cash].
 unfold ArithmeticDevelopedEnclosingReplay.fits;do 5(apply and_intro;[shelve|]);shelve. Unshelve.
 - eapply transitive;[exact(L 0 left)|unfold cap;pick].
 - eapply transitive;[apply ArithmeticStandardBetaBounds.binary_monotone;[exact(L 1 left)|exact(U 1 right)]|unfold cap;pick].
 - eapply transitive;[apply ArithmeticStandardBetaBounds.binary_monotone;[exact(L 3 left)|exact(U 3 right)]|unfold cap;pick].
 - eapply transitive;[exact(ArithmeticAdditionOrder.monotone _ _ _ _ _ (L 2 left)(U 2 right))|unfold cap;pick].
 - eapply transitive;[apply ArithmeticStandardBetaBounds.binary_monotone;[apply reflexive|exact(V 2 rd)]|unfold cap;pick].
 - eapply transitive;[exact(V 3 rd)|unfold cap;pick].
Qed.

(** If the normalized child operator is a lambda, only the newly exposed
    substitution of the normalized child argument into that body is charged. *)
Theorem at_lambda G Q R K n z f a l d F r e X ann b y (S:=normal_bound R)
 (mq:derives G(conditions Q))(mr:derives G(conditions R))(mk:derives G(conditions K))(cash:derives G(price K(cap Q S)))
 (left:derives G(row Q n Zero z f l d F))(right:derives G(row Q n Zero z a r e X))
 (shape:derives G(Eq F(lam ann b)))(sub:derives G(paid R S n X b y)):
 derives G(paid K(it 2202(cap Q S))n z(app f a)y).
Proof.
 pose(df:=and_right _ _ _ left);pose(dx:=and_right _ _ _ right).
 eapply close;[exact(at_raw G Q K S n z f a l d F r e X mq mk cash left right)|exact(raw_size _ Q S _ _ _ _ _ _ _ df dx)|].
 assert(op:derives G(read Q n l d(lam ann b)))by(eapply ArithmeticFactTransport.transport;[|exact df];eqs).
 eapply(ArithmeticFusedCalleeReceipt.open_pair G R S n X b y _ sub);intros J g raw0 h more _ _ actual.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename,cap_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ op)as read0;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in read0.
 eapply(from_binder J(rename_parameters g Q)(rename_parameters g R)(rename_parameters g K)(rn g n)(rn g l)(rn g d)(rn g ann)(rn g b)
 (rn g r)(rn g e)(rn g X)raw0 h(rn g y));[lift more mq conditions_rename|lift more mr conditions_rename|lift more mk conditions_rename|
 exact read0|lift more dx ArithmeticTypedSourcePackets.read_rename|exact actual|].
 pose proof(more _ cash)as lim;rewrite pay_ren,cap_ren in lim;exact lim.
Qed.

(** The only remaining purchase at these child endpoints is a substitution
    into the binder actually exposed by the normalized child operator. *)
Definition booking G R n X F:=forall J g ann b W,mv G J g->derives J(Eq(rn g F)(lam ann b))->
 (forall L h y,mv J L h->derives L(paid(rename_parameters h(rename_parameters g R))(rn h(rn g(normal_bound R)))
      (rn h(rn g n))(rn h(rn g X))(rn h b)y)->derives L(rename_formula h W))->derives J W.
Definition outcome G K v n z t Z:=forall J g y,mv G J g->derives J(paid(rename_parameters g K)(it 2202(rn g v))(rn g n)(rn g z)(rn g t)y)->
 derives J(rename_formula g Z).
Local Lemma inspect G F Z
 (yes:forall J g ann b,mv G J g->derives J(Eq(rn g F)(lam ann b))->derives J(rename_formula g Z))
 (no:derives (Not(lambda F)::G)Z):derives G Z.
Proof.
 eapply or_elim;[exact(classical G(lambda F))| |exact no].
 pose(J:=lambda F::G).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 F);[|exact(here G(lambda F))].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 J F A);
  eapply(yes (A::C)(fun i=>2+i)(Var 1)(Var 0)(fun V (h:derives G V)=>m V(under _ _ _ h)));exact(here C A)end.
Qed.
Theorem at_children G Q R K n z f a l d F r e X Z (v:=cap Q(normal_bound R))
 (mq:derives G(conditions Q))(mr:derives G(conditions R))(mk:derives G(conditions K))(cash:derives G(price K v))
 (left:derives G(row Q n Zero z f l d F))(right:derives G(row Q n Zero z a r e X))
 (high:booking G R n X F)(go:outcome G K v n z(app f a)Z):derives G Z.
Proof.
 eapply(inspect G F Z).
 - intros J g ann b more shape.
   eapply(high J g ann b(rename_formula g Z)more shape).
   intros L h y later sub;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(gh:=fun i=>h(g i)).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in sub;repeat rewrite rename_term_comp in sub.
   pose proof(later _ shape)as e0;cbn[rename_formula]in e0;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in e0.
   eapply(go L gh y both);unfold v;rewrite cap_ren,ArithmeticBinaryConstructors.binary_rename.
   eapply(at_lambda L(rename_parameters gh Q)(rename_parameters gh R)(rename_parameters gh K)(rn gh n)(rn gh z)(rn gh f)(rn gh a)
    (rn gh l)(rn gh d)(rn gh F)(rn gh r)(rn gh e)(rn gh X)(rn h ann)(rn h b)y
    ltac:(lift both mq conditions_rename)ltac:(lift both mr conditions_rename)ltac:(lift both mk conditions_rename)).
   + pose proof(both _ cash)as lim;rewrite pay_ren in lim;unfold v in lim;rewrite cap_ren in lim;exact lim.
   + lift both left ArithmeticCapturedBinderRows.row_ren.
   + lift both right ArithmeticCapturedBinderRows.row_ren.
   + exact e0.
   + exact sub.
 - pose(J:=Not(lambda F)::G).
   pose(p:=at_neutral J Q K(normal_bound R)n z f a l d F r e X (under _ _ _ mq)(under _ _ _ mk)(under _ _ _ cash)
    (under _ _ _ left)(under _ _ _ right)(here G(Not(lambda F)))).
   pose(m:=fun U (d0:derives G U)=>under G(Not(lambda F))U d0).
   (* Open the actual receipt before returning to the external continuation.
      The binder extension supplies its own renaming. *)
   eapply(ArithmeticFusedCalleeReceipt.open_pair J K(it 2202 v)n z(app f a)(app F X)Z p).
   intros L h w j more bw bj row0.
   eapply(go L h(rn h(app F X))(fun U u=>more U(m U u))).
   eapply(ArithmeticFusedCalleeReceipt.pack L(rename_parameters h K)(it 2202(rn h v))(rn h n)(rn h z)(rn h(app f a))(rn h(app F X))w j);
   [rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact bw|rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact bj|exact row0].
Qed.

Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Lemma ret_ren P N n D z T o a b i j g raw0 h y e:rename_formula e(ret P N n D z T o a b i j g raw0 h y)=
 ret(rename_parameters e P)(rename_parameters e N)(rn e n)(rn e D)(rn e z)(rn e T)(rr e o)(rn e a)(rn e b)(rn e i)(rn e j)(rn e g)(rn e raw0)(rn e h)(rn e y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** Specialize both child substitutions to the actual enclosing sibling and
    the two fields of its settled operator body. This pays the entire subject
    and types the same endpoint at the enclosing source classifier. *)
Theorem at_parent G X A T0 P N Q R K n D fn x z C T r0 o a0 b0 i0 j0 g0 w0 h0 endpoint ann body f a l d F u e V Z
 (M:=obs X)(v:=cap Q(normal_bound R))
 (mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mk:derives G(conditions K))
 (ap:derives G(inc A P))(rp:derives G(inc T0 P))(sp:derives G(inc M P))(kp:derives G(inc K P))
 (cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price K P))(cash:derives G(price K v))
 (inner:derives G(orig X n D fn x C r0))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A T0 n D x C r0 a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq body(app f a)))(left:derives G(row Q n Zero z f l d F))(right:derives G(row Q n Zero z a u e V))
 (high:booking G R n V F)(ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (go:forall J g y w h,mv G J g->derives J(paid(rename_parameters g K)(it 2202(rn g v))(rn g n)(rn g z)(rn g body)y)->
 derives J(ret(rename_parameters g P)(rename_parameters g N)(rn g n)(rn g D)(rn g z)(rn g T)(rr g o)
  (rn g ann)(rn g body)(rn g(o 3))(rn g(o 5))(rn g(o 9))w h y)->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply(at_children G Q R K n z f a l d F u e V Z mq mr mk cash left right high).
 intros J g y more bought.
 eapply(ArithmeticFusedCalleeReceipt.open_pair J(rename_parameters g K)(it 2202(rn g v))(rn g n)(rn g z)(rn g(app f a))y(rename_formula g Z)bought).
 intros L h w k later bw bk pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(gh:=fun i=>h(g i)).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair.
 rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in bw,bk.
 pose proof(both _ shape)as same;cbn[rename_formula]in same;pose(back:=symmetry _ _ _ same).
 assert(actual:derives L(row(rename_parameters gh K)(rn gh n)Zero(rn gh z)(rn gh body)w k(rn h y))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pair)];eqs|exact(and_right _ _ _ pair)]. }
 pose proof(both _ outer)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(both _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 eapply(go L gh(rn h y)w k both).
 - exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ w k bw bk actual).
 - exact(ArithmeticDevelopedEnclosingOperator.at_application L(ArithmeticSelectedStampWitness.ren gh X)(rename_parameters gh A)(rename_parameters gh T0)
  (rename_parameters gh P)(rename_parameters gh K)(rename_parameters gh N)(rn gh n)(rn gh D)(rn gh fn)(rn gh x)(rn gh z)(rn gh C)(rn gh T)(rr gh r0)(rr gh o)
  (rn gh a0)(rn gh b0)(rn gh i0)(rn gh j0)(rn gh g0)(rn gh w0)(rn gh h0)(rn gh endpoint)(rn gh ann)(rn gh body)w k(rn h y)
  ltac:(lift both mm conditions_rename)ltac:(lift both mp conditions_rename)ltac:(lift both mk conditions_rename)
  ltac:(lift both ap ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both rp ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both sp ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both kp ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both cost ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift both inner ArithmeticOriginalApplicationOccurrences.origin_ren)src
  ltac:(lift both prev ret_ren)sh actual ltac:(lift both ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingApplicationPayment.
Print Assumptions ArithmeticDevelopedEnclosingApplicationPayment.at_raw.
Print Assumptions ArithmeticDevelopedEnclosingApplicationPayment.at_neutral.
Print Assumptions ArithmeticDevelopedEnclosingApplicationPayment.at_lambda.
Print Assumptions ArithmeticDevelopedEnclosingApplicationPayment.at_children.
Print Assumptions ArithmeticDevelopedEnclosingApplicationPayment.at_parent.
