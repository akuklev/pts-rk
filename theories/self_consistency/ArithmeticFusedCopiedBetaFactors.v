(** Simultaneous normalization of both children of a firing beta redex.
    The subject and dependent classifier use the same normalized operand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTermTowerBounds
 ArithmeticFusedCopiedFactorRead ArithmeticFusedCopiedClassifierRead ArithmeticFusedCopiedCalleeEntry ArithmeticFusedCalleeReceipt ArithmeticFusedCalleeReadNormal
 ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationSquare ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCountedObserver
 ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticStandardChainSyntax ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticSubstitutionInterchangeConstruction ArithmeticNeutralInterchangeSquare ArithmeticSubstitutionInterchangeModelBounds ArithmeticTypedEnvironmentSyntax
 ArithmeticNeutralLiteralEndpoint ArithmeticFusedCompactVariableOrigin ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticArgumentPruning
 ArithmeticCapturedBinderRead ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticParallelPassObservation
 ArithmeticFusedResidentDirectBeta ArithmeticCapturedDependentApplication ArithmeticDiscreteOrder ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedCopiedBetaFactors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet. Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation sub M k u t y:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;y]).
Local Abbreviation orig W R:=(model W R(Succ W)). Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation lam:=(binary TLam).
Local Ltac fee m h:=let l:=fresh in pose proof(m _ h)as l;cbn[rename_formula]in l;rewrite iterate_rename in l;exact l.
Local Opaque iterate.
Lemma of_read G P n x h z (mp:derives G(conditions P))(rd:derives G(read P n x h z)):
 derives G(packet(ArithmeticReadbackCommonChain.limit(syntax_bound P)(normal_bound P))n x h z).
Proof.
 apply ArithmeticFusedCountedObserver.build;intros J f R N H S0 O m common unused.
 rewrite ArithmeticUniformSubstitutionReadback.readback_limit_rename in common|-*.
 pose(P1:=rename_parameters f P). pose(m1:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 eapply(ArithmeticReadbackCommonChain.export J(syntax_bound P1)(normal_bound P1)(syntax_table P1)(normal_table P1));
 [apply and_intro;[exact(original_model _ _ m1)|apply and_intro;[exact(normal_model _ _ m1)|lift m rd ArithmeticTypedSourcePackets.read_rename]]|exact common|apply ArithmeticReadbackCommonChain.capacity].
Qed.
Theorem subject_tail G K E M v n fn ar an da t dt h z w
 (mk:derives G(conditions K))(me:derives G(conditions E))(mm:derives G(conditions M))(small:derives G(bounds K(iterate 1150 v)))(paid:derives G(fund v M))
 (edge:derives G(beta E n fn ar h z w))(arg:derives G(read K n ar da an))(body:derives G(read K(Succ n)(w 3)dt t))
 (hb:derives G(Le(w 1)(iterate 2352 v)))(zz:derives G(Le z(iterate 2352 v))):derives G(priced M(iterate 3054 v)n an t z).
Proof.
 assert(rd:derives G(read E n(w 4)(w 1)z))by field edge.
 eapply(ArithmeticFusedCopiedFactorRead.at_reads G K M(syntax_bound E)(syntax_table E)v n ar an da(w 3)t dt(w 4)z _ (w 1));
 [exact mk|exact mm|exact paid|exact small|exact arg|exact body|exact(original_model _ _ me)|field edge|exact(of_read _ _ _ _ _ _ me rd)|exact hb|exact zz].
Qed.
Theorem subject G K E M v n fn ar an da t dt h z w
 (mk:derives G(conditions K))(me:derives G(conditions E))(mm:derives G(conditions M))(small:derives G(bounds K(iterate 1150 v)))(paid:derives G(fund v M))
 (edge:derives G(beta E n fn ar h z w))(arg:derives G(read K n ar da an))(body:derives G(read K(Succ n)(w 3)dt t))
 (hh:derives G(Le h(iterate 2352 v)))(zz:derives G(Le z(iterate 2352 v))):derives G(priced M(iterate 3054 v)n an t z).
Proof.
 assert(hb:derives G(Le(w 1)(iterate 2352 v)))by(eapply transitive;[apply ArithmeticDiscreteOrder.reflects,successor_right;field edge|exact hh]).
 exact(subject_tail G K E M v n fn ar an da t dt h z w mk me mm small paid edge arg body hb zz).
Qed.
Theorem classifier G Q K M W R v n k u a T s ar br ur total h X rawX d z an da C dc
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(mm:derives G(conditions M))(small:derives G(bounds K(iterate 1150 v)))(paid:derives G(fund v M))
 (data:derives G(diag W R n k u a T s ar br ur total))(source:derives G(read Q(Succ n)s h X))(copy:derives G(sub K k u X rawX))(target:derives G(read K n rawX d z))
 (arg:derives G(read K n ar da an))(cod:derives G(read K(Succ n)br dc C))(hh:derives G(Le h(iterate 1500 v))):derives G(priced M(iterate 3054 v)n an C z).
Proof.
 pose(bound:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i target)(and_right _ _ _ small)).
 pose(cover:=fun i=>transitive _ _ _ _ (bound i)(height_monotone 1150 1451 ltac:(lia)G v)).
 assert(room:derives G(ArithmeticFusedCopiedClassifierRead.bounds v n rawX d z h))by(unfold ArithmeticFusedCopiedClassifierRead.bounds;repeat first[exact hh|exact(cover 0)|exact(cover 1)|exact(cover 2)|exact(cover 3)|apply and_intro]).
 pose(zz:=transitive _ _ _ _ (bound 3)(height_monotone 1150 2352 ltac:(lia)G v)).
 eapply(ArithmeticFusedCopiedClassifierRead.at_source G Q K W R n k u a T s ar br ur total h X rawX d z v _ mq mk data source copy target room).
 intros J f B c m cost packet0.
 pose proof(m _ data)as sq;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in sq.
 pose(inter:=ArithmeticSubstitutionInterchangeConstruction.construct J(rn f W)(rn f R)(rn f n)Zero(rn f k)(rn f a)(rn f u)(rn f ur)(rn f T)(rn f s)(rn f total)(rn f br)(rn f ar)
 ltac:(field sq)(zero _ _)ltac:(field sq)ltac:(field sq)ltac:(field sq)ltac:(field sq)ltac:(field sq)ltac:(field sq)ltac:(field sq)ltac:(field sq)ltac:(field sq)).
 eapply ex_elim;[exact inter|].
 match goal with |-derives (?A::?D) _=>pose(next:=ArithmeticSourceModelWitnesses.under_binder J A);pose(L:=A::D);pose(result:=and_right _ _ _ (here D A))end.
 pose(pair:=ArithmeticNeutralInterchangeSquare.moved_pair L(rn f W)(Var 0)(rn S(rn f ar))(rn S(rn f br))(rn S(rn f total))result).
 pose(fg:=fun i=>S(f i)). pose(both:=join _ _ _ _ _ m next).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose proof(next _ packet0)as p;rewrite ArithmeticFusedCountedObserver.packet_ren,!rename_term_comp in p.
 pose proof(next _ cost)as b;cbn[rename_formula]in b;rewrite iterate_rename,rename_term_comp in b.
 pose proof(both _ small)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in sz.
 pose proof(and_left _ _ _ pair)as mr. pose proof(and_right _ _ _ pair)as sub0.
 change(derives L(orig(ArithmeticSubstitutionInterchangeModelBounds.output(rn S(rn f W)))(Var 0)))in mr;rewrite rename_term_comp in mr.
 change(derives L(fact(Var 0)(Succ(ArithmeticSubstitutionInterchangeModelBounds.output(rn S(rn f W))))Substitute[Zero;rn S(rn f ar);rn S(rn f br);rn S(rn f total)]))in sub0;rewrite !rename_term_comp in sub0.
 eapply(ArithmeticFusedCopiedFactorRead.at_reads L(rename_parameters fg K)(rename_parameters fg M)(ArithmeticSubstitutionInterchangeModelBounds.output(rn fg W))(Var 0)(rn fg v)(rn fg n)(rn fg ar)(rn fg an)(rn fg da)(rn fg br)(rn fg C)(rn fg dc)(rn fg total)(rn fg z)(rn S B)(rn S c));
 [lift both mk conditions_rename|lift both mm conditions_rename|lift both paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact sz|lift both arg ArithmeticTypedSourcePackets.read_rename|
 lift both cod ArithmeticTypedSourcePackets.read_rename|exact mr|exact sub0|exact p|eapply transitive;[exact b|apply height_monotone;lia]|fee both zz].
Qed.
Lemma components G K E M v n D fr ar w script F an da ann t dt A C z ca av cb bv
 (mk:derives G(conditions K))(me:derives G(conditions E))(mm:derives G(conditions M))(small:derives G(bounds K(iterate 1150 v)))(paid:derives G(fund v M))
 (edge:derives G(beta E n fr ar script F w))(arg:derives G(read K n ar da an))(body:derives G(read K(Succ n)(w 3)dt t))
 (sh:derives G(Le(w 1)(iterate 2352 v)))(ff:derives G(Le F(iterate 2352 v)))(formed:derives G(kids M n D(lam ann t)an A C z ca cb))
 (na:derives G(num M ca av))(nb:derives G(num M cb bv))(cls:derives G(priced M(iterate 3054 v)n an C z)):
 derives G(rows M v(slots n D an A C F z ca av cb bv)t).
Proof.
 pose(body0:=subject_tail G K E M v n fr ar an da t dt script F w mk me mm small paid edge arg body sh ff).
 pose(nb0:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 arg)(and_right _ _ _ small)).
 assert(fit:derives G(Le(iterate 128(iterate 2352 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose(normal:=ArithmeticFusedCalleeReadNormal.from_read G E M(iterate 2352 v)n(w 4)(w 1)F me mm(transitive _ _ _ _ fit(and_left _ _ _ paid))
 (transitive _ _ _ _ fit(and_right _ _ _ paid))(transitive _ _ _ _ nb0(height_monotone 1150 2352 ltac:(lia)G v))ff ltac:(field edge)).
 eapply(ArithmeticFusedCopiedCalleeEntry.paired_at 3054 3054 ltac:(lia)ltac:(lia)G M v(slots n D an A C F z ca av cb bv)t);
 [exact(ArithmeticFusedCopiedCalleeEntry.declarations G M n D an A C F z ca av cb bv t ann mm formed na nb)|field formed|exact normal|exact body0|exact cls].
Qed.
Definition answer G M v n D an A C F z ca av cb bv fn Z:=forall J f ann t,mv G J f->
 derives J(Eq(rn f fn)(lam ann t))->derives J(rows(rename_parameters f M)(rn f v)(slots(rn f n)(rn f D)(rn f an)(rn f A)(rn f C)(rn f F)(rn f z)(rn f ca)(rn f av)(rn f cb)(rn f bv))t)->
 derives J(rename_formula f Z).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Theorem at_callee G K E M v n D fr ar w h F an da fn df A C z ca av cb bv Z
 (mk:derives G(conditions K))(me:derives G(conditions E))(mm:derives G(conditions M))(small:derives G(bounds K(iterate 1150 v)))(paid:derives G(fund v M))
 (edge:derives G(beta E n fr ar h F w))(arg:derives G(read K n ar da an))(op:derives G(read K n fr df fn))
 (sh:derives G(Le(w 1)(iterate 2352 v)))(ff:derives G(Le F(iterate 2352 v)))(formed:derives G(kids M n D fn an A C z ca cb))
 (na:derives G(num M ca av))(nb:derives G(num M cb bv))(cls:derives G(priced M(iterate 3054 v)n an C z))(go:answer G M v n D an A C F z ca av cb bv fn Z):derives G Z.
Proof.
 assert(shape:derives G(Eq fr(lam(w 2)(w 3))))by field edge.
 assert(input:derives G(read K n(lam(w 2)(w 3))df fn))by(eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 eapply(ArithmeticCapturedBinderRead.observe G K true n(w 2)(w 3)df fn Z mk input).
 intros J f dn dt ann t m eq0 ds readA readT.
 pose proof(m _ formed)as ch;rewrite ArithmeticCapturedDependentApplication.smaller_ren in ch.
 pose(M1:=rename_parameters f M).
 assert(kids1:derives J(kids M1(rn f n)(rn f D)(lam ann t)(rn f an)(rn f A)(rn f C)(rn f z)(rn f ca)(rn f cb))).
 {apply and_intro;[|exact(and_right _ _ _ ch)]. apply and_intro;
 [eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ ch))];eqs|
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ ch))];eqs]. }
 pose proof(m _ small)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in sz.
 pose proof(m _ cls)as cert;rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename in cert.
 apply(go J f ann t m eq0). unfold ArithmeticTypedSourcePackets.nat_value in na,nb.
 eapply(components J(rename_parameters f K)(rename_parameters f E)M1(rn f v)(rn f n)(rn f D)(rn f fr)(rn f ar)(ren f w)(rn f h)(rn f F)(rn f an)(rn f da)ann t dt(rn f A)(rn f C)(rn f z)(rn f ca)(rn f av)(rn f cb)(rn f bv));
 [lift m mk conditions_rename|lift m me conditions_rename|lift m mm conditions_rename|exact sz|lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 lift m edge ArithmeticFusedResidentDirectBeta.beta_ren|lift m arg ArithmeticTypedSourcePackets.read_rename|exact readT|fee m sh|fee m ff|exact kids1|lift m na fact_rename|lift m nb fact_rename|exact cert].
Qed.
End ArithmeticFusedCopiedBetaFactors.
Print Assumptions ArithmeticFusedCopiedBetaFactors.subject.
Print Assumptions ArithmeticFusedCopiedBetaFactors.classifier.
Print Assumptions ArithmeticFusedCopiedBetaFactors.at_callee.
