(** Rebuild the returned operator's classifier at the sort of the original
    inner application. Its accepted product fixes the maximum of the two
    outer component grades even if its argument is a higher-grade lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticArgumentPruning
 ArithmeticRankedLookupInterfaces ArithmeticGreedyClassifierGrades ArithmeticWorkerBodyLabelledLambda ArithmeticBinaryConstructors ArithmeticBetaProductTyping
 ArithmeticTypedSourceProductTyping ArithmeticProductEndpointTyping ArithmeticTermTowerBounds ArithmeticFusedCompactVariableOrigin ArithmeticCapturedDependentApplication
 ArithmeticNeutralLiteralEndpoint ArithmeticNormalizedApplicationOrigin ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticSourceTypedEndpoint ArithmeticDiscreteOrder ArithmeticNormalizedFacts ArithmeticSourceModelWitnesses ArithmeticLambdaCallOrigin ArithmeticCallCongruence ArithmeticFreshProductGrades ArithmeticSelectedProductRoot
 ArithmeticSelectedDeclarationTransport ArithmeticSelectedStampLeaves ArithmeticTypedOffsetPrefix ArithmeticNaturalModelRecovery ArithmeticDevelopedClassifierGrades.
Module ArithmeticFusedCallerProductTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw P o xs:=(fact(syntax_table P)(Succ(syntax_bound P))o xs). Local Abbreviation val:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation tn:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation tier:=ArithmeticTermTowerBounds.iterate.

Lemma maximum G P K n D A B a av b bv c cv
 (mp:derives G(conditions P))(mk:derives G(conditions K))(normal:derives G(nf P n(pi A B)))
 (old:derives G(sorted P n D(pi A B)c cv))(pair:derives G(grades K n D A B a av b bv)):
 derives G(raw P Maximum [Succ av;bv;cv]).
Proof.
 exact (ArithmeticDevelopedClassifierGrades.maxima G K K P n D A B a av b bv c cv mk mk mp
   (and_left _ _ _ pair)(and_right _ _ _ pair)normal(and_left _ _ _ old)(and_right _ _ _ old)).
Qed.

Theorem at_children G X P K M v m E n D f x arg A B T F V L H z ca av cb bv t h d s
 (mx:derives G(conditions(obs X)))(mp:derives G(conditions P))(mm:derives G(conditions M))
 (ix:derives G(inc(obs X)M))(ip:derives G(inc P M))(ik:derives G(inc K M))
 (sb:derives G(Le(tier 256 v)(syntax_bound M)))(nb:derives G(Le(tier 256 v)(normal_bound M)))
 (kc:derives G(Le(normal_bound K)v))(xc:derives G(Le(syntax_bound(obs X))v))
 (inner:derives G(orig X m E f x (pi A B)s))(outer:derives G(parts P m E (app f x)arg T A B ca av cb bv t h d))
 (children:derives G(kids K n D F V L H z ca cb)):
 derives G(target M n D F (pi L H)(s 4)).
Proof.
 pose (src:=and_left _ _ _ (and_right _ _ _ inner)).
 assert (class0:derives G(sorted (obs X)m E(pi A B)(s 4)(s 5))) by (apply and_intro;field src).
 assert (before:derives G(grades P m E A B ca av cb bv)) by (apply and_intro;apply and_intro;field outer).
 pose (max0:=maximum G (obs X) P m E A B ca av cb bv (s 4)(s 5) mx mp ltac:(field src) class0 before).
 pose (kid:=and_left _ _ _ children). pose (fn:=and_left _ _ _ kid).
 pose (bound:=fun i=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _
   (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;F;pi L H] i fn)) kc).
 pose (nm:=and_right _ _ _ class0).
 pose (croom:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [s 4;s 5] 0 nm))xc).
 pose (kids1:=ArithmeticCapturedDependentApplication.smaller_up _ _ _ _ _ _ _ _ _ _ _ _ ik children).
 pose (callerfn:=and_left _ _ _ kids1).
 apply and_intro;[exact (and_left _ _ _ callerfn)|apply and_intro;[exact (and_right _ _ _ callerfn)|]].
 eapply (ArithmeticProductEndpointTyping.product G M v n D L H ca av cb bv (s 4)(s 5)mm sb nb).
 - exact (bound 0).
 - exact (bound 1).
 - exact (bound 3).
 - exact croom.
 - field kids1.
 - field kids1.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ip);field outer.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ip);field outer.
 - exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ix nm).
 - exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Maximum _ ix max0).
Qed.
Local Abbreviation base:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation prefixes:=ArithmeticSelectedStampWitness.prefixes.
Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation price:=ArithmeticLambdaCallOrigin.origin.
Local Abbreviation var:=(unary TVar).

Theorem at_prefix G X P K M v (p:nat->term) body lU lV l h r b offset E name x arg A B T F V L H z
 n D ca av cb bv t hs ds s (depth:=Add (Succ(p 0))offset)
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(origin:derives G(price X p body lU lV l h r b))
 (under0:derives G(ArithmeticTypedOffsetPrefix.state(prefixes X)(Succ(p 0))(ctx p)offset E))
 (name0:derives G(raw(obs X)Natural [name;offset]))
 (mp:derives G(conditions P))(mm:derives G(conditions M))(ix:derives G(inc(obs X)M))(ip:derives G(inc P M))(ik:derives G(inc K M))
 (sb:derives G(Le(tier 256 v)(syntax_bound M)))(nb:derives G(Le(tier 256 v)(normal_bound M)))
 (kc:derives G(Le(normal_bound K)v))(xc:derives G(Le(syntax_bound(obs X))v))
 (inner:derives G(orig X depth E (var name)x(pi A B)s))(outer:derives G(parts P depth E (app(var name)x)arg T A B ca av cb bv t hs ds))
 (children:derives G(kids K n D F V L H z ca cb)):
 derives G(And (Eq (s 4)(p 8))(And (raw M Maximum [Succ av;bv;p 9])(target M n D F (pi L H)(p 8)))).
Proof.
 pose (mx:=and_left _ _ _ ready). pose (src:=and_left _ _ _ (and_right _ _ _ inner)).
 assert (gs:derives G(grades (obs X)depth E (s 0)(s 1)(s 2)(s 3)(s 4)(s 5))) by (apply and_intro;apply and_intro;field src).
 pose (eqgrade:=and_right _ _ _ (ArithmeticLambdaCallOrigin.at_call G X p body lU lV l h r b offset E name
   (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)ready origin under0 (and_left _ _ _ src)name0 gs)).
 pose (q:=base(prefixes X)). pose (family:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose (incl:=and_left _ _ _ (and_right _ _ _ family)).
 pose (mr:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ incl))).
 assert (decl:derives G(grades q (Succ(p 0))(ctx p)lU lV(p 6)(p 7)(p 8)(p 9))).
 { field (and_left _ _ _ origin). }
 assert (num:derives G(raw (obs X) Natural [s 4;p 9])).
 { eapply (ArithmeticFactTransport.transport G _ _ Natural [s 4;s 5]);[exact (eq_reflexivity _ _,(eqgrade,tt))|field src]. }
 pose (eqcode:=ArithmeticNaturalModelRecovery.cross_injective G (syntax_bound(obs X))(syntax_table(obs X))(syntax_bound q)(syntax_table q)
   (s 4)(p 8)(p 9)(original_model _ _ mx)mr num (and_right _ _ _ (and_right _ _ _ decl))).
 pose (out:=at_children G X P K M v depth E n D (var name)x arg A B T F V L H z ca av cb bv t hs ds s
   mx mp mm ix ip ik sb nb kc xc inner outer children).
 apply and_intro;[exact eqcode|apply and_intro].
 - assert (old:derives G(sorted (obs X)depth E(pi A B)(s 4)(s 5))) by (apply and_intro;field src).
   assert (before:derives G(grades P depth E A B ca av cb bv)) by (apply and_intro;apply and_intro;field outer).
   pose (size:=maximum G (obs X) P depth E A B ca av cb bv (s 4)(s 5) mx mp ltac:(field src) old before).
   eapply (ArithmeticFactTransport.transport G _ _ Maximum [Succ av;bv;s 5]);
     [exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eqgrade,tt)))|exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Maximum _ ix size)].
 - unfold target;apply and_intro;[field out|apply and_intro;[field out|apply and_intro;[|field out]]].
   eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ out)))].
   repeat first[split|apply eq_reflexivity|exact tt|unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eqcode]].
Qed.
End ArithmeticFusedCallerProductTyping.
Print Assumptions ArithmeticFusedCallerProductTyping.at_children.
Print Assumptions ArithmeticFusedCallerProductTyping.at_prefix.
