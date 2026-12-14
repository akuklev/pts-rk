(** The actual product read of a proper operator determines its two
    caller grades when both original components are application-free. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticFusedReadProductGrades ArithmeticFusedSourceTreeReadTyping ArithmeticFusedPathDeclarationAllocation ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTypedSourceTransfer ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticParallelPassObservation
 ArithmeticRankedLookupInterfaces ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticTypedSourcePackets ArithmeticSourceBinderOffsets
 ArithmeticCapturedBinderRows ArithmeticFusedSpineDependentFormation ArithmeticBinderSkeletonCertified ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticFusedSpineProductFormation ArithmeticSelectedStampLeaves ArithmeticFusedMarkedCallerReturn ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedMarkedCalleeHistory ArithmeticFactTransport ArithmeticParallelPassBounds.
Module ArithmeticFusedProperProductGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation srt:=(unary TSort).
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation facts:=ArithmeticFusedReadProductGrades.facts.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma compare G Q (s:nat->term) g i ca va cb vb (mq:derives G(conditions Q))(start:derives G(arg Q(s 0)(s 1)(s 2)(s 3)g i))
 (data:derives G(facts Q s))(code:derives G(num Q(s 15)(s 16)))
 (first:derives G(pure(normal_bound Q)(s 4)))(second:derives G(pure(normal_bound Q)(s 5)))
 (after:derives G(grades Q(s 0)(s 1)(s 6)(s 7)ca va cb vb)):
 derives G(And(Eq va(s 14))(Eq vb(s 16))).
Proof.
 pose(v:=Add(syntax_bound Q)(normal_bound Q)).
 eapply(ArithmeticSourceModelWitnesses.with_model G(iterate 3590 v));intros J f R N T B m _ _ _ _ mm.
 rewrite iterate_rename in mm. pose(w:=iterate 3590(rn f v)). pose(M:=ArithmeticTypedModelSyntax.instance w R N T B).
 pose(Q1:=rename_parameters f Q). pose(mq1:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 pose(sx:=m _ (ArithmeticAdditionCancellation.extend_right G(syntax_bound Q)(normal_bound Q))).
 pose(nx:=m _ (ArithmeticDigitBounds.extend_left G(syntax_bound Q)(normal_bound Q))).
 pose(bs:=ArithmeticTypedModelSyntax.syntax_cover J w). pose(bn:=ArithmeticTypedModelSyntax.normal_cover J w).
 pose(incl:=ArithmeticFusedSourceTreeReadTyping.include J Q1 M(rn f v)3590 mq1 mm sx nx bs bn).
 assert(paid:derives J(ArithmeticFusedPathDeclarationAllocation.budget Q1 M(rn f v)))by(repeat first[exact mm|exact mq1|exact sx|exact nx|exact bs|exact bn|apply and_intro]).
 pose(src:=ltac:(lift m data ArithmeticFusedReadProductGrades.facts_ren):derives J(facts Q1(rr f s))).
 pose(value:=ArithmeticFusedReadProductGrades.at_source J Q1 M(rn f v)(rr f s)(rn f g)(rn f i)paid ltac:(lift m start ArithmeticSourceBinderOffsets.input_ren)src
 ltac:(lift m first ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift m second ArithmeticBinderSkeletonCertified.pure_rename)).
 eapply(ArithmeticRankedLookupInterfaces.compare J M(rn f(s 0))(rn f(s 1))(rn f(s 6))(rn f(s 7))(rn f(s 6))(rn f(s 7))
 (rn f ca)(rn f va)(rn f cb)(rn f vb)(rn f(s 13))(rn f(s 14))(rn f(s 15))(rn f(s 16))mm).
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact incl|lift m after ArithmeticRankedLookupInterfaces.grades_ren].
 - apply and_intro;apply and_intro;[field value| |field value|];eapply(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl);
   [field src|unfold num,ArithmeticTypedSourcePackets.nat_value in code;lift m code fact_rename].
 - apply eq_reflexivity.
Qed.

Definition slots n D y A U V L H raised x h z j da i db k (ix:nat):=nth ix[n;D;y;A;U;V;L;H;raised;x;h;z;j;da;i;db;k]Zero.

Lemma product G M n D y A g gv U V L H x h da i db j ca va cb vb (mm:derives G(conditions M))
 (start:derives G(arg M n D y A g gv))(normal:derives G(nf M(Succ n)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D A)U V da i db j))(after:derives G(grades M n D L H ca va cb vb))
 (read:derives G(row M n Zero y(pi U V)x h(pi L H)))(first:derives G(pure(normal_bound M)U))(second:derives G(pure(normal_bound M)V)):
 derives G(And(Eq va i)(Eq vb j)).
Proof.
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode(Succ n)U V mm normal).
 eapply(ArithmeticCapturedBinderRows.project G M false n Zero y(pi U V)U V x h(pi L H)_ mm(eq_reflexivity _ _)read).
 intros J f raised ar br dh dk a b m er ef eh sh left right;rewrite ArithmeticBinaryConstructors.binary_rename in ef.
 pose(dest:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ef). pose(tail:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ef).
 pose(left0:=ArithmeticFusedSpineDependentFormation.named _ _ _ _ _ _ _ _ _ _ left dest).
 pose(right0:=ArithmeticFusedSpineDependentFormation.named _ _ _ _ _ _ _ _ _ _ right tail).
 pose(s:=slots(rn f n)(rn f D)(rn f y)(rn f A)(rn f U)(rn f V)(rn f L)(rn f H)raised ar dh br dk(rn f da)(rn f i)(rn f db)(rn f j)).
 pose proof(m _ before)as source;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in source.
 assert(na:derives G(nf M(Succ n)U))by(exact(and_left _ _ _ norms)).
 assert(nb:derives G(nf M(Succ(Succ n))V))by(exact(and_right _ _ _ norms)).
 pose proof(m _ na)as nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu.
 pose proof(m _ nb)as nv;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nv.
 eapply(compare J(rename_parameters f M)s(rn f g)(rn f gv)(rn f ca)(rn f va)(rn f cb)(rn f vb)).
 - lift m mm conditions_rename.
 - lift m start ArithmeticSourceBinderOffsets.input_ren.
 - unfold facts,ArithmeticFusedReadProductGrades.facts;cbn[s slots nth].
   repeat first[exact sh|exact left0|exact right0|field(and_left _ _ _ source)|field(and_right _ _ _ source)|exact nu|exact nv|apply and_intro].
 - exact(and_right _ _ _ (and_right _ _ _ source)).
 - lift m first ArithmeticBinderSkeletonCertified.pure_rename.
 - lift m second ArithmeticBinderSkeletonCertified.pure_rename.
 - lift m after ArithmeticRankedLookupInterfaces.grades_ren.
Qed.

Lemma prices G X M n D f y L H o U V da i db j ca va cb vb (Q:=obs X)
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M Q))
 (source:derives G(orig X n D f y(pi L H)o))(lit:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V da i db j))(after:derives G(grades Q n D L H ca va cb vb))
 (first:derives G(pure(normal_bound M)U))(second:derives G(pure(normal_bound M)V)):derives G(And(Eq va i)(Eq vb j)).
Proof.
 pose(mq:=and_left _ _ _ mx). pose(up:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm space).
 pose(parts:=and_left _ _ _ (and_right _ _ _ source)).
 pose(dom:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q M n D f(pi(o 0)(o 1))mq mm(and_left _ _ _ space)(and_right _ _ _ space)(and_left _ _ _ parts)).
 pose(both:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm dom).
 pose(ny:=ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.AppNode n f y mq(and_left _ _ _ (and_left _ _ _ source))).
 assert(input:derives G(arg M n D y(o 0)(o 2)(o 3))).
 { apply and_intro;[apply and_intro;[eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ up);field parts|
   exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ up ny)]|].
   apply and_intro;[apply and_intro;[eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ up);field parts|exact(and_left _ _ _ both)]|
   eapply(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ up);field parts]. }
 assert(base:derives G(row Q n Zero y(o 1)(o 6)(o 7)(pi L H)))by(apply and_intro;field parts).
 pose(rd:=ArithmeticFusedReadProductGrades.raise_row _ _ _ _ _ _ _ _ _ _ up base).
 assert(leaf:derives G(row M n Zero y(pi U V)(o 6)(o 7)(pi L H))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rd)];eqs|exact(and_right _ _ _ rd)]. }
 eapply(product G M n D y(o 0)(o 2)(o 3)U V L H(o 6)(o 7)da i db j ca va cb vb mm input).
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ both)];eqs.
 - exact before.
 - exact(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ up after).
 - exact leaf.
 - exact first.
 - exact second.
Qed.

Theorem at_operator G X M n D f y L H o U V ca va cb vb
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (source:derives G(orig X n D f y(pi L H)o))(lit:derives G(Eq(o 1)(pi U V)))(after:derives G(grades(obs X)n D L H ca va cb vb))
 (first:derives G(pure(normal_bound M)U))(second:derives G(pure(normal_bound M)V)):
 derives G(grades M(Succ n)(xt D(o 0))U V ca va cb vb).
Proof.
 eapply(ArithmeticFusedSpineProductFormation.certify_by G X M n D f y L H o U V ca va cb vb mx mm space source lit after).
 intros J g da i db j m before cost.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ lit)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 exact(prices J(ArithmeticSelectedStampWitness.ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g y)(rn g L)(rn g H)(act g o)(rn g U)(rn g V)da i db j
 (rn g ca)(rn g va)(rn g cb)(rn g vb)ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)ltac:(lift m mm conditions_rename)
 ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)src eq0 before ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)
 ltac:(lift m first ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift m second ArithmeticBinderSkeletonCertified.pure_rename)).
Qed.
End ArithmeticFusedProperProductGrades.
Print Assumptions ArithmeticFusedProperProductGrades.product.
Print Assumptions ArithmeticFusedProperProductGrades.at_operator.
