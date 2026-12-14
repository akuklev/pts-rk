(** Read the two substitutions made with the physical argument. The old
    reads may come from different checkers. The literal contractum and the
    dependent classifier are recovered in the same designated checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDevelopedPhysicalOperand ArithmeticDevelopedClassifierTravel ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierNormalPath
 ArithmeticDevelopedNormalArgument ArithmeticStandardReadbackBudget ArithmeticFusedSymbolicFiringProduct ArithmeticDevelopedInsertedArgument ArithmeticDiscreteOrder
 ArithmeticNormalizedProgram ArithmeticWorkerBodyParallelProgram ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticCapturedBetaEndpoint
 ArithmeticProjectedRawInput ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicScopedPass ArithmeticDevelopedReadbackSupply
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackFixed ArithmeticFusedPaidReadReturn ArithmeticSubstitutionCrossModel
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticLiftedPassFunctionality ArithmeticGuardedSubstitutionSweep
 ArithmeticDevelopedSelectedContractum ArithmeticDevelopedInsertionModels ArithmeticDevelopedPhysicalBody ArithmeticUniformStampObservers
 ArithmeticDevelopedComponentChecker ArithmeticWorkerSourceScope ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticFusedPathDeclarationSquareRows
 ArithmeticCapturedBinderRows ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalOperandChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation su:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation cert:=ArithmeticDevelopedReadbackFixed.cert.
Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields. Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation it_ren:=ArithmeticTermTowerBounds.iterate_rename.
Local Ltac move_fee m h:=let a:=fresh in pose proof(m _ h)as a;cbn[rename_formula]in a;rewrite it_ren in a;exact a.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition receipt M n a B y d z:=And(raw(syntax_bound M)(syntax_table M)B a y)(cert(normal_bound M)(normal_table M)true n y d z).
Lemma receipt_ren M n a B y d z f:rename_formula f(receipt M n a B y d z)=
 receipt(rename_parameters f M)(rn f n)(rn f a)(rn f B)(rn f y)(rn f d)(rn f z).
Proof. unfold receipt;cbn[rename_formula];rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,ArithmeticDevelopedReadbackFixed.cert_ren;reflexivity. Qed.

(** Reading the unswept substitution pays for the residual read. Its
    actual raw output is pinned by cross-model substitution functionality. *)
Theorem child G P M q n a mark swept label B old y z d W R v X
 (mp:derives G(conditions P))(mm:derives G(conditions M))(tq:derives G(tables q))(mq:derives G(model(q 3)(q 2)(Succ(q 3))))
 (step:derives G(seen q n a mark swept label))(sa:sc G n a)(sy:sc G n swept)(sb:sc G(Succ n)B)
 (before:ArithmeticFusedPathDeclarationSquareRows.witness G Substitute[Zero;a;B;old])(prior:derives G(rd P n old d z))(mr:derives G(model W R(Succ W)))(value:derives G(raw W R B swept y))
 (nw:derives G(Le n v))(aw:derives G(Le swept v))(bw:derives G(Le B v))(limit:derives G(Le(it 153 v)X))
 (zw:derives G(Le z X))(dw:derives G(Le d X))(bs:derives G(Le(it 164 X)(syntax_bound M)))(bn:derives G(Le(it 164 X)(normal_bound M))):
 derives G(receipt M n swept B y d z).
Proof.
 pose(fit:=transitive _ _ _ _ limit(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 164 G X)bs)).
 pose(value0:=ArithmeticFusedPaidReadReturn.raw_at G W R M v n swept B y mr mm sy sb nw aw bw fit value).
 apply and_intro;[exact(and_right _ _ _ value0)|].
 pose(yn:=transitive _ _ _ _ (and_left _ _ _ value0)limit).
 pose(nn:=transitive _ _ _ _ nw(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 153 G v)limit)).
 destruct before as [W0 [R0 [m0 sub0]]].
 eapply(ArithmeticFusedSymbolicClassifierAdvance.from_sweep G q W0 R0 n B a mark swept label old _ tq mq step m0 sub0 sb sa).
 intros J f fresh ext ad;rewrite ArithmeticDevelopedReadbackFixed.cert_ren.
 destruct ad as [E F ef r K T H kt kh edge _ _].
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique J E F(rn f W)(rn f R)Zero(rn f swept)(rn f B)fresh(rn f y)
   ef ltac:(lift ext mr model_rename)r ltac:(lift ext value ArithmeticGuardedSubstitutionSweep.raw_ren)).
 assert(hop:derives J(ArithmeticWorkerBodyParallelProgram.pass K H(rn f n)(rn f old)(rn f y))).
 { unfold ArithmeticWorkerBodyParallelProgram.pass in *;eapply ArithmeticFactTransport.transport;[|exact edge];repeat first[split|apply eq_reflexivity|exact eq0|exact tt]. }
 eapply(ArithmeticDevelopedReadbackSupply.forward J(rename_parameters f P)true(rn f n)(rn f old)(rn f d)(rn f z)(rn f y)K K T H _
   ltac:(lift ext mp conditions_rename)ltac:(lift ext prior ArithmeticTypedSourcePackets.read_rename)kt kh(or_right _ _ _ hop)).
 intros I g Q e more ok _ fee done;rewrite ArithmeticDevelopedReadbackFixed.cert_ren.
 pose(fg:=fun k=>g(f k));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ ext more).
 rewrite rename_term_comp in fee;repeat rewrite rename_term_comp.
 apply(ArithmeticDevelopedReadback.pack I(ArithmeticDevelopedReadbackFixed.tables(rn fg(normal_bound M))(rn fg(normal_table M)))true _ _ _ _ e fee).
 change(derives I(rd Q(rn g(rn f n))(rn g(rn f y))e(rn g(rn f z))))in done;repeat rewrite rename_term_comp in done.
 eapply(ArithmeticFusedPaidReadReturn.recover I Q(rename_parameters fg M)(rn fg X)(rn fg n)(rn fg y)e(rn fg z)ok ltac:(lift both mm conditions_rename));
 [move_fee both bs|move_fee both bn|exact(both _ nn)|exact(both _ yn)|exact(transitive _ _ _ _ fee(both _ dw))|exact(both _ zw)|exact done].
Qed.
Definition funding M v X n a B d z:=And(Le n v)(And(Le a v)(And(Le B v)(And(Le(it 153 v)X)
 (And(Le z X)(And(Le d X)(And(Le(it 164 X)(syntax_bound M))(Le(it 164 X)(normal_bound M)))))))).
Lemma funding_ren M v X n a B d z f:rename_formula f(funding M v X n a B d z)=
 funding(rename_parameters f M)(rn f v)(rn f X)(rn f n)(rn f a)(rn f B)(rn f d)(rn f z).
Proof. unfold funding;cbn[rename_formula];rewrite !it_ren;reflexivity. Qed.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.

Lemma checked G P M q n a mark swept label B old y z d W R v X
 (mp:derives G(conditions P))(mm:derives G(conditions M))(tq:derives G(tables q))(mq:derives G(model(q 3)(q 2)(Succ(q 3))))
 (step:derives G(seen q n a mark swept label))(sa:sc G n a)(sb:sc G(Succ n)B)
 (before:wit G Substitute[Zero;a;B;old])(prior:derives G(rd P n old d z))
 (mr:derives G(model W R(Succ W)))(value:derives G(raw W R B swept y))(money:derives G(funding M v X n swept B d z)):
 derives G(receipt M n swept B y d z).
Proof.
 eapply(ArithmeticFusedSymbolicScopedPass.realize G q n a mark swept label _ tq mq step sa).
 intros J f pass ext _ _ sy;rewrite receipt_ren.
 pose proof(ext _ tq)as tab;unfold tables in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab.
 pose proof(ext _ money)as paid;rewrite funding_ren in paid.
 destruct before as [V [T [mt sub]]].
 eapply(child J(rename_parameters f P)(rename_parameters f M)(rr f q)(rn f n)(rn f a)(rn f mark)(rn f swept)(rn f label)(rn f B)(rn f old)(rn f y)
   (rn f z)(rn f d)(rn f W)(rn f R)(rn f v)(rn f X)ltac:(lift ext mp conditions_rename)ltac:(lift ext mm conditions_rename)tab
   ltac:(lift ext mq model_rename)ltac:(lift ext step ArithmeticLiftedPassFunctionality.seen_ren)(su _ _ _ _ _ ext sa)sy(su _ _ _ _ _ ext sb)).
 all: try solve [field paid].
 - exists(rn f V),(rn f T);split;[lift ext mt model_rename|lift ext sub fact_rename].
 - lift ext prior ArithmeticTypedSourcePackets.read_rename.
 - lift ext mr model_rename.
 - lift ext value ArithmeticGuardedSubstitutionSweep.raw_ren.
Qed.

(** The source and the physical run name different raw substitutions.
    For the body the new raw value is literally the output of the run.
    For the codomain the advanced six-coordinate packet names its value. *)
Theorem at_children G P K M q m F L a mark out label i s C total dom cod j old_body result_type z1 z2 d1 d2 v X
 (mp:derives G(conditions P))(mk:derives G(conditions K))(mm:derives G(conditions M))
 (body:derives G(nf M(Succ m)(s 3)))(packet:ArithmeticDevelopedInsertionModels.packet G m a C total dom cod j)
 (tq:derives G(tables q))(mq:derives G(model(q 3)(q 2)(Succ(q 3))))(physical:derives G(run(fields q a mark i)F L m out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G m C(s 0)total result_type)
 (old:derives G(row P m Zero a(s 3)old_body d1 z1))(classified:derives G(rd K m total d2 z2))
 (body_fund:derives G(funding M v X m(s 0)(s 3)d1 z1))(type_fund:derives G(funding M v X m(s 0)C d2 z2)):
 derives G(And(receipt M m(s 0)(s 3)out d1 z1)(receipt M m(s 0)C result_type d2 z2)).
Proof.
 pose(sa:=ArithmeticDevelopedInsertionModels.arg_scope _ _ _ _ _ _ _ _ packet).
 assert(step:derives G(seen q m a mark(s 0)(s 1)))by(field physical).
 assert(output:derives G(raw(q 3)(q 2)(s 3)(s 0)out))by(field physical).
 apply and_intro.
 - eapply(ArithmeticProjectedRawInput.fresh G(ArithmeticWorkerSourceScope.limit M));intros J f R ext mr;rewrite receipt_ren.
   rewrite ArithmeticWorkerSourceScope.limit_rename in mr.
   pose(M1:=rename_parameters f M);assert(ok:derives J(conditions M1))by(lift ext mm conditions_rename).
   pose(scope:=ArithmeticWorkerSourceScope.from_normal J M1 _ R(Succ(rn f m))(rn f(s 3))ok mr
    (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)ltac:(lift ext body ArithmeticHereditaryNormalSyntax.normal_rename)).
   pose proof(ext _ tq)as tab;unfold tables in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab.
   pose proof(ext _ old)as was;rewrite ArithmeticCapturedBinderRows.row_ren in was.
   eapply(checked J(rename_parameters f P)M1(rr f q)(rn f m)(rn f a)(rn f mark)(rn f(s 0))(rn f(s 1))(rn f(s 3))
    (rn f old_body)(rn f out)(rn f z1)(rn f d1)(rn f(q 3))(rn f(q 2))(rn f v)(rn f X)
    ltac:(lift ext mp conditions_rename)ok tab ltac:(lift ext mq model_rename)ltac:(lift ext step ArithmeticLiftedPassFunctionality.seen_ren)(su _ _ _ _ _ ext sa)).
   + exists(ArithmeticWorkerSourceScope.limit M1),R;split;assumption.
   + exists(syntax_bound(rename_parameters f P)),(syntax_table(rename_parameters f P));split;[apply original_model;lift ext mp conditions_rename|exact(and_left _ _ _ was)].
   + exact(and_right _ _ _ was).
   + lift ext mq model_rename.
   + lift ext output ArithmeticGuardedSubstitutionSweep.raw_ren.
   + lift ext body_fund funding_ren.
 - destruct advanced as [W R mr value E T H ok graph edge so sy].
   exact(checked G K M q m a mark(s 0)(s 1)C total result_type z2 d2 W R v X mk mm tq mq step sa
     (ArithmeticDevelopedInsertionModels.body_scope _ _ _ _ _ _ _ _ packet)(ArithmeticDevelopedInsertionModels.substitution _ _ _ _ _ _ _ _ packet)
     classified mr value type_fund).
Qed.
Definition clock_bound G K n t d z i (h:derives G(rd K n t d z)):
 derives G(Le(nth i[n;t;d;z]Zero)(normal_bound K)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[n;t;d;z]i h). Qed.
Definition obtained G M n a body out d1 z1 C result_type total d2 target:=forall J f z j h,mv G J f->
 derives J(Le j(rn f d2))->derives J(Le h(ArithmeticStandardReadbackBudget.normal_bound(rn f n)(rn f total)j))->
 derives J(And(receipt(rename_parameters f M)(rn f n)(rn f a)(rn f body)(rn f out)(rn f d1)(rn f z1))
              (receipt(rename_parameters f M)(rn f n)(rn f a)(rn f C)(rn f result_type)h z))->derives J(rename_formula f target).

(** Purchase the classifier read at its original Applied coordinate. The
    funded intermediate checker bounds both the transported term and its
    script, before the two earlier reads are advanced through the sweep. *)
Theorem after_travel G P K O M n x B start L H q m F l a mark out label i s C total dom cod j old_body result_type z1 z2 d1 d2 w v X target
 (mp:derives G(conditions P))(mk:derives G(conditions K))(mo:derives G(conditions O))(mm:derives G(conditions M))
 (history:ArithmeticDevelopedClassifierTravel.certificate G(ArithmeticDevelopedClassifierOffsets.vertex n x B start L H)
   (ArithmeticDevelopedClassifierOffsets.vertex m a C total dom cod))
 (entry:derives G(rd O n start d2 z2))(room:derives G(ArithmeticDevelopedComponentChecker.price K w))
 (nw:derives G(Le m w))(tw:derives G(Le total w))(dw:derives G(Le d2 w))
 (body:derives G(nf M(Succ m)(s 3)))(packet:ArithmeticDevelopedInsertionModels.packet G m a C total dom cod j)
 (tq:derives G(tables q))(mq:derives G(model(q 3)(q 2)(Succ(q 3))))(physical:derives G(run(fields q a mark i)F l m out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G m C(s 0)total result_type)
 (old:derives G(row P m Zero a(s 3)old_body d1 z1))(paid:derives G(funding M v X m(s 0)(s 3)d1 z1))
 (cb:derives G(Le C v))(payer:derives G(Le(normal_bound K)X))
 (go:obtained G M m(s 0)(s 3)out d1 z1 C result_type total d2 target):derives G target.
Proof.
 eapply(ArithmeticDevelopedComponentChecker.in_checker G ArithmeticDevelopedClassifierNormalPath.Applied O K
   (ArithmeticDevelopedNormalArgument.coords n x B start L H)(ArithmeticDevelopedNormalArgument.coords m a C total dom cod)
   d2 z2 w target mo mk history entry room nw tw dw).
 intros J f z count h ext fee cap rd0.
 change(derives J(rd(rename_parameters f K)(rn f m)(rn f total)h z))in rd0.
 pose(K1:=rename_parameters f K);pose(M1:=rename_parameters f M).
 pose proof(ext _ paid)as money;rewrite funding_ren in money.
 assert(bound:forall k,derives J(Le(nth k[rn f m;rn f total;h;z]Zero)(rn f X))).
 { intro k;eapply transitive;[exact(clock_bound J K1 _ _ _ _ k rd0)|exact(ext _ payer)]. }
 assert(price:derives J(funding M1(rn f v)(rn f X)(rn f m)(rn f(s 0))(rn f C)h z)).
 { unfold funding;repeat apply and_intro;first[field money|exact(ext _ cb)|exact(bound 3)|exact(bound 2)]. }
 pose proof(ext _ tq)as tabs;unfold tables in tabs;rewrite ArithmeticLiftedPassProgram.model_ren in tabs.
 eapply(go J f z count h ext fee cap).
 exact(at_children J(rename_parameters f P)K1 M1(rr f q)(rn f m)(rn f F)(rn f l)(rn f a)(rn f mark)(rn f out)(rn f label)
   (rn f i)(rr f s)(rn f C)(rn f total)(rn f dom)(rn f cod)(rn f j)(rn f old_body)(rn f result_type)(rn f z1)z(rn f d1)h(rn f v)(rn f X)
   ltac:(lift ext mp conditions_rename)ltac:(lift ext mk conditions_rename)ltac:(lift ext mm conditions_rename)ltac:(lift ext body ArithmeticHereditaryNormalSyntax.normal_rename)
   (ArithmeticDevelopedInsertedArgument.moved _ _ _ _ _ _ _ _ _ _ ext packet)tabs ltac:(lift ext mq model_rename)ltac:(lift ext physical ArithmeticDevelopedPhysicalOperand.run_ren)
   (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ ext advanced)ltac:(lift ext old ArithmeticCapturedBinderRows.row_ren)rd0 money price).
Qed.
End ArithmeticDevelopedPhysicalOperandChildren.
Print Assumptions ArithmeticDevelopedPhysicalOperandChildren.child.
Print Assumptions ArithmeticDevelopedPhysicalOperandChildren.at_children.
Print Assumptions ArithmeticDevelopedPhysicalOperandChildren.after_travel.
