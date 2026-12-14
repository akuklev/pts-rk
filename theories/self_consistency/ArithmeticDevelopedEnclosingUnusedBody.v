(** Remove a genuinely unused binder in the first enclosing call. Normality
    of its preimage follows by substituting a closed sort into its shift.
    The real operand then has the very same raw result, independently of
    its head or of applications inside the stored body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticProjectedNormalInputs ArithmeticProjectedRawInput ArithmeticFusedHigherScopedLeaf
 ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticShiftCancellation ArithmeticFactTransport ArithmeticCapturedBinderRows
 ArithmeticDevelopedGapPrice ArithmeticCapturedBetaEndpoint ArithmeticTypedSourcePackets ArithmeticFusedCalleeReceipt ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticFusedSpineWeakeningFormation ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingVariablePayment
 ArithmeticFusedZeroHead ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment ArithmeticFusedCompactVariableOrigin ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction ArithmeticTypedEnvironmentSyntax ArithmeticBinderSkeletonCertified ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticDevelopedEnclosingUnusedBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation filler:=(unary TSort(nc 0)). Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation box:=ArithmeticProjectedNormalInputs.box. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation image:=ArithmeticFusedSpineWeakeningFormation.image.
Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Local Opaque ArithmeticTermTowerBounds.iterate.

Theorem reflect G P W R n b old Z (mp:derives G(conditions P))(nb:derives G(nf P(Succ n)b))
 (mr:derives G(model W R(Succ W)))(sh:derives G(fact R(Succ W)Shift[Zero;old;b]))
 (go:forall J f H,mv G J f->derives J(conditions H)->derives J(nf H(rn f n)(rn f old))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(B:=sum[box P(Succ n)b;invoke Scope[n;filler];invoke Natural[nc 0;Zero];n;b;filler]).
 eapply(ArithmeticProjectedRawInput.fresh G B);intros J f T more mt.
 assert(num:derives J(fact T(Succ(rn f B))Natural[nc 0;Zero])).
 {eapply ArithmeticNumericConstructors.zero;[exact mt|apply(more(Le(invoke Natural[nc 0;Zero])B));unfold B;ArithmeticFusedZeroSelection.pick]. }
 assert(s0:derives J(fact T(Succ(rn f B))Scope[rn f n;filler])).
 {eapply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact mt|exact num|apply eq_reflexivity|
 apply(more(Le(invoke Scope[n;filler])B));unfold B;ArithmeticFusedZeroSelection.pick]. }
 assert(seed:sc J(rn f n)filler)by(exists(rn f B),T;split;assumption).
 assert(body:sc J(Succ(rn f n))(rn f b)).
 {eapply(ArithmeticProjectedNormalInputs.from_normal J(rename_parameters f P)_ _ _ T);
 [eapply ArithmeticTypedSourceTransfer.joint;lift more mp conditions_rename|lift more nb ArithmeticHereditaryNormalSyntax.normal_rename|exact mt|
 change (Succ(rn f n))with(rn f(Succ n));rewrite <-ArithmeticProjectedNormalInputs.box_ren;apply(more(Le _ B));unfold B;ArithmeticFusedZeroSelection.pick]. }
 eapply(ArithmeticProjectedRawInput.observe J(rn f B)(rn f n)Zero filler(rn f b)(rename_formula f Z)seed body(zero _ _));
 [apply(more(Le n B));unfold B;ArithmeticFusedZeroSelection.pick|apply(more(Le filler B));unfold B;ArithmeticFusedZeroSelection.pick|
 apply(more(Le b B));unfold B;ArithmeticFusedZeroSelection.pick|].
 intros L g y next value;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in value.
 pose(both:=join _ _ _ _ _ more next);pose(fg:=fun i=>g(f i)). pose(A:=it 153(rn fg B));pose(S0:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ value).
 pose(actual:=ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value);pose(cfg:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value).
 pose(e:=ArithmeticShiftCancellation.cross_model L(rn fg W)(rn fg R)A S0 Zero filler(rn fg old)(rn fg b)y
 ltac:(lift both mr model_rename)cfg ltac:(lift both sh fact_rename)actual).
 pose(s1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ next seed);rewrite rename_term_comp in s1.
 eapply(ArithmeticFusedHigherScopedLeaf.substitute L false(rename_parameters fg P)A S0(rn fg n)(rn fg b)(nc 0)y _
 ltac:(lift both mp conditions_rename)cfg actual ltac:(lift both nb ArithmeticHereditaryNormalSyntax.normal_rename)s1).
 intros K h H ext mh ny;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite rename_term_comp in ny.
 pose proof(ext _ e)as same;cbn[rename_formula]in same;rewrite rename_term_comp in same.
 apply(go K _ H(join _ _ _ _ _ both ext)mh);eapply ArithmeticFactTransport.transport;[|exact ny];eqs.
Qed.
Theorem at_normal G H M N P W R v n z A U Z (mh:derives G(conditions H))(mm:derives G(conditions M))
 (mn:derives G(ArithmeticTypedSourceTransfer.models N))(mp:derives G(conditions P))(mw:derives G(model W R(Succ W)))
 (nz:derives G(nf N n z))(na:derives G(nf H n A))(nu:derives G(nf M(Succ n)U))(sh:derives G(fact R(Succ W)Shift[Zero;A;U]))
 (dn:derives G(Le n v))(dz:derives G(Le z v))(du:derives G(Le U v))
 (bs:derives G(Le(it 306 v)(syntax_bound P)))(bn:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(rn f n)Zero(rn f z)(rn f U)(rn f A)d(rn f A))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticProjectedNormalInputs.with_inputs G M N n z U Z(ArithmeticTypedSourceTransfer.joint _ _ mm)mn nu nz).
 intros J f more sz su.
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)Zero(rn f z)(rn f U)(rename_formula f Z)sz su(zero _ _)(more _ dn)(more _ dz)(more _ du)).
 intros L g y later value;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in value.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(fg:=fun i=>g(f i)).
 pose(W0:=it 153(rn fg v));pose(R0:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ value).
 pose(eq:=ArithmeticShiftCancellation.cross_model L _ _ W0 R0 Zero(rn fg z)(rn fg A)(rn fg U)y
   ltac:(lift both mw model_rename)(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)
   ltac:(lift both sh fact_rename)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)).
 assert(norm:derives L(nf(rename_parameters fg H)(rn fg n)y)).
 { eapply ArithmeticFactTransport.transport;[|lift both na ArithmeticHereditaryNormalSyntax.normal_rename];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq|exact tt]. }
 eapply(ArithmeticDevelopedGapPrice.fixed L(rename_parameters fg P)(rename_parameters fg H)(rn fg v)(rn fg n)Zero(rn fg z)(rn fg U)y _
  ltac:(lift both mp conditions_rename)ltac:(lift both mh conditions_rename)norm).
 - pose proof(both _ bs)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(both _ bn)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - exact(both _ dn).
 - exact value.
 - intros K h d next obj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(all0:=ArithmeticSourceStageSelection.compose _ _ _ _ _ both next).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in obj;repeat rewrite rename_term_comp in obj.
   pose proof(next _ eq)as same;cbn[rename_formula]in same;rewrite rename_term_comp in same.
   eapply(go K _ d all0);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ obj)| |exact(and_right _ _ _ obj)];eqs.
Qed.

Theorem at_shift G M N P W R v n x b old Z (mm:derives G(conditions M))(mn:derives G(ArithmeticTypedSourceTransfer.models N))
 (mp:derives G(conditions P))(mw:derives G(model W R(Succ W)))(sh:derives G(fact R(Succ W)Shift[Zero;old;b]))
 (nb:derives G(nf M(Succ n)b))(nx:derives G(nf N n x))
 (dn:derives G(Le n v))(dx:derives G(Le x v))(db:derives G(Le b v))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(rn f n)Zero(rn f x)(rn f b)(rn f old)d(rn f old))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(reflect G M W R n b old Z mm nb mw sh);intros J f H more mh nh.
 eapply(at_normal J H(rename_parameters f M)(rename_parameters f N)(rename_parameters f P)(rn f W)(rn f R)(rn f v)(rn f n)(rn f x)(rn f old)(rn f b)_
  mh ltac:(lift more mm conditions_rename)ltac:(lift more mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more mp conditions_rename)
  ltac:(lift more mw model_rename)ltac:(lift more nx ArithmeticHereditaryNormalSyntax.normal_rename)nh
  ltac:(lift more nb ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift more sh fact_rename)(more _ dn)(more _ dx)(more _ db)).
 - pose proof(more _ sy)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(more _ au)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - intros L g d later pair;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair.
   exact(go L _ d(join _ _ _ _ _ more later)pair).
Qed.

Theorem at_image G M N P v n x b (mm:derives G(conditions M))(mn:derives G(ArithmeticTypedSourceTransfer.models N))
 (mp:derives G(conditions P))(nb:derives G(nf M(Succ n)b))(nx:derives G(nf N n x))(im:derives G(image M b))
 (dn:derives G(Le n v))(dx:derives G(Le x v))(db:derives G(Le b v))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P))):purchase G P n x b.
Proof.
 intros Z go;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact im];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(f:=fun i=>1+i);pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(syntax_bound M)F)end.
 eapply(at_shift J(rename_parameters f M)(rename_parameters f N)(rename_parameters f P)(rn f(syntax_bound M))(rn f(syntax_table M))
 (rn f v)(rn f n)(rn f x)(rn f b)(Var 0)_ ltac:(lift m mm conditions_rename)ltac:(lift m mn ArithmeticTypedSourceTransfer.models_rename)
 ltac:(lift m mp conditions_rename)ltac:(lift m (original_model _ _ mm) model_rename)ltac:(apply here)
 ltac:(lift m nb ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m nx ArithmeticHereditaryNormalSyntax.normal_rename)(m _ dn)(m _ dx)(m _ db)).
 - pose proof(m _ sy)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ au)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - intros L g d later pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair.
   pose(rd:=and_right _ _ _ pair).
   eapply(go L _ (rn g(Var 0))(join _ _ _ _ _ m later)).
   eapply ArithmeticFusedCalleeReceipt.pack;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 rd)|exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 rd)|exact pair].
Qed.

Local Abbreviation lam:=(binary TLam). Local Abbreviation reserve:=ArithmeticDevelopedEnclosingVariablePayment.reserve.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Theorem at_sibling G M Q N P n D z a V e A b (v:=reserve Q z)(mm:derives G(conditions M))(mn:derives G(ArithmeticTypedSourceTransfer.models N))
 (mp:derives G(conditions P))(nz:derives G(nf M n z))(arg:derives G(row Q n Zero z a V e V))(shape:derives G(Eq z(lam A b)))
 (comp:derives G(typed N n D V A))(im:derives G(image M b))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P))):purchase G P n V b.
Proof.
 assert(fn:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(nb:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A b mm fn).
 pose(rd:=and_right _ _ _ arg).
 assert(bb:derives G(Le b z))by(eapply right_equality;[apply symmetry;exact shape|apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.second_bound]).
 eapply(at_image G M N P v n V b mm mn mp nb(and_right _ _ _ comp)im).
 - eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n V e V 0 rd)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n V e V 3 rd)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact bb|apply ArithmeticDigitBounds.extend_left].
 - exact sy. - exact au.
Qed.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation space:=ArithmeticFusedExposedCalleeRow.space.
Local Abbreviation budget:=ArithmeticDevelopedEnclosingOperandTyping.budget. Local Abbreviation ih0:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation raw Q p xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))p xs).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Theorem at_request G X K L O Q P N R n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (ih:derives G(ih0 P N(o 9)))(mr:derives G(conditions R))
 (sy:derives G(Le(it 306(reserve Q z))(syntax_bound R)))(au:derives G(Le(it 306(reserve Q z))(normal_bound R)))
 (pay:forall J f V e A b,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(rn f a)V e V)->
  derives J(raw(rename_parameters f Q) Natural[rn f c;Zero])->derives J(Eq(rn f z)(lam A b))->
  derives J(lambda V)->derives J(Not(pure(rn f(normal_bound M))b))->derives J(typed(rename_parameters f N)(rn f n)(rn f D)V A)->
  derives J(Not(image(rename_parameters f M)b))->purchase J(rename_parameters f R)(rn f n)V b):ArithmeticDevelopedEnclosingVariablePayment.demand G M Q R n z c a.
Proof.
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 eapply(ArithmeticDevelopedEnclosingOperandTyping.at_request G X K L O Q P N R n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a
 mm mo mq mp ko lo so pn cash inner outer prev head ih).
 intros J f V e A b more kid hit shape arg missing comp Z use.
 pose(M1:=rename_parameters f M);pose(test:=image M1 b).
 eapply or_elim;[exact(classical J test)| |].
 - pose(up:=fun U(h:derives J U)=>under J test U h).
   pose(all0:=fun U(h:derives G U)=>up _ (more U h)).
   eapply(at_sibling (test::J)M1(rename_parameters f Q)(rename_parameters f N)(rename_parameters f R)(rn f n)(rn f D)(rn f z)(rn f a)V e A b
   ltac:(lift all0 mm conditions_rename)ltac:(lift all0 (and_left _ _ _ (and_right _ _ _ pn)) ArithmeticTypedSourceTransfer.models_rename)
   ltac:(lift all0 mr conditions_rename)ltac:(lift all0 nz ArithmeticHereditaryNormalSyntax.normal_rename)(up _ kid)(up _ shape)(up _ comp)(here _ _)).
   + pose proof(all0 _ sy)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   + pose proof(all0 _ au)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   + intros L1 g y later r1;exact(use L1 g y(fun U h=>later U(up U h))r1).
 - pose(up:=fun U(h:derives J U)=>under J(Not test)U h).
   apply(pay (Not test::J)f V e A b(fun U h=>up _ (more U h))(up _ kid)(up _ hit)(up _ shape)(up _ arg)(up _ missing)(up _ comp)(here _ _)Z).
   intros L1 g y later r1;exact(use L1 g y(fun U h=>later U(up U h))r1).
Qed.
End ArithmeticDevelopedEnclosingUnusedBody.
Print Assumptions ArithmeticDevelopedEnclosingUnusedBody.reflect.
Print Assumptions ArithmeticDevelopedEnclosingUnusedBody.at_normal.
Print Assumptions ArithmeticDevelopedEnclosingUnusedBody.at_shift.
Print Assumptions ArithmeticDevelopedEnclosingUnusedBody.at_image.
Print Assumptions ArithmeticDevelopedEnclosingUnusedBody.at_sibling.
Print Assumptions ArithmeticDevelopedEnclosingUnusedBody.at_request.
