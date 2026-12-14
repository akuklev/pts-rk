(** Bounds obtained from physical history digits at the copied occurrence.
    The target may already contain the proper child typings. Only their
    term fields enter the formation cost, independently of its table sizes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticSourceTypedEndpoint ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticNormalizedApplicationOrigin ArithmeticFusedCallerProductTyping ArithmeticNeutralLiteralEndpoint ArithmeticProductEndpointTyping ArithmeticDiscreteOrder
 ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation
 ArithmeticGuardedArgumentEndpoint ArithmeticTypedSourceParallelContractum ArithmeticFusedMarkedOperandHistory ArithmeticNeutralTraceReadback
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticBinaryConstructors ArithmeticFusedPaidLowerRow ArithmeticCapturedDependentApplication.
Module ArithmeticFusedPaidCopyBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Opaque iterate.
Lemma digit G W L i x v (bound:derives G(Le W(iterate 650 v)))(d:derives G(ArithmeticBoundedDigits.digitF L(Succ W)i x)):
 derives G(Le x(iterate 652 v)).
Proof.
 eapply transitive;[exact(ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ d)|].
 change 652 with (2+650);rewrite iterate_add;change(iterate 2 (iterate 650 v))with (Exp(Exp(iterate 650 v))).
 apply ArithmeticExponentLaws.monotone;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact bound|apply ArithmeticExponentLaws.lower].
Qed.
Lemma position G r n x end0 len L j y v (cap:derives G(Le(r 0)(iterate 650 v)))(p:derives G(pos r n x end0 len L j y)):
 derives G(And(Le x(iterate 652 v))(Le y(iterate 652 v))).
Proof.
 apply and_intro;eapply digit;[exact cap|apply(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _(and_left _ _ _ p))|
 exact cap|exact(and_right _ _ _ (and_right _ _ _ p))].
Qed.
Lemma from_prefix G W R n x u k v (ww:derives G(Le W(iterate 650 v)))(h:derives G(pre W R n x u k)):
 derives G(And(Le k W)(Le u(iterate 652 v))).
Proof.
 eapply ex_elim;[exact h|].
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(trace:=and_right _ _ _ (here C A))end.
 cbn [shift_formula rename_formula];rewrite iterate_rename.
 apply and_intro;[exact(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ trace)|].
 eapply digit;[pose proof(m _ ww)as e;cbn [rename_formula] in e;rewrite iterate_rename in e;exact e|
 exact(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ trace)].
Qed.
Lemma firing G q n t x L k u v (ww:derives G(Le(q 0)(iterate 650 v)))(h:derives G(next q n t x L k u)):
 derives G(And(Le k(q 0))(Le u(iterate 652 v))).
Proof.
 eapply (ArithmeticGuardedArgumentEndpoint.open_next G q n t x L k u _ h).
 intros J f z m tr;cbn [rename_formula];rewrite iterate_rename.
 eapply from_prefix;[pose proof(m _ ww)as e;cbn [rename_formula] in e;rewrite iterate_rename in e;exact e|exact(and_right _ _ _ (and_right _ _ _ tr))].
Qed.
Lemma cost G q len k v (bounds:derives G(fee q len v))(cap:derives G(Le k(q 0))):derives G(fee q k (iterate 652 v)).
Proof.
 unfold fee in *;rewrite <-iterate_add.
 assert(large:derives G(Le(iterate 650 v)(iterate(650+652)v)))by(apply height_monotone;lia).
 apply and_intro;[|apply and_intro;[|apply and_intro]];
 eapply transitive;[field bounds|exact large|field bounds|exact large|field bounds|exact large|eapply transitive;[exact cap|field bounds]|exact large].
Qed.

Theorem from_children G X P M v m E n D f x arg A B T F V L H z ca av cb bv t h d s
 (mx:derives G(conditions(obs X)))(mp:derives G(conditions P))(mm:derives G(conditions M))(ix:derives G(inc(obs X)M))(ip:derives G(inc P M))
 (sb:derives G(Le(iterate 256 v)(syntax_bound M)))(nb:derives G(Le(iterate 256 v)(normal_bound M)))
 (nn:derives G(Le n v))(dd:derives G(Le D v))(tp:derives G(Le(pi L H)v))(xc:derives G(Le(syntax_bound(obs X))v))
 (inner:derives G(ArithmeticOriginalApplicationOccurrences.origin X m E f x (pi A B)s))(parent:derives G(ArithmeticNormalizedApplicationOrigin.parts P m E (app f x)arg T A B ca av cb bv t h d))
 (children:derives G(ArithmeticNeutralLiteralEndpoint.smaller M n D F V L H z ca cb)):
 derives G(ArithmeticFusedPaidLowerRow.formation M n D F L H(s 4)(s 5)ca av cb bv).
Proof.
 pose(src:=and_left _ _ _ (and_right _ _ _ inner)).
 assert(old:derives G(sorted (obs X)m E(pi A B)(s 4)(s 5)))by(apply and_intro;field src).
 assert(before:derives G(ranks P m E A B ca av cb bv))by(apply and_intro;apply and_intro;field parent).
 pose(mx0:=ArithmeticFusedCallerProductTyping.maximum G(obs X)P m E A B ca av cb bv(s 4)(s 5)mx mp ltac:(field src)old before).
 pose(max1:=ArithmeticTypedSourceTransfer.numeric _ _ _ Maximum _ ix mx0). pose(num:=and_right _ _ _ old).
 assert(rk:derives G(ranks M n D L H ca av cb bv)).
 { pose(components:=and_right _ _ _ (and_right _ _ _ children)).
   apply and_intro;apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ components))|
     exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ip (and_right _ _ _ (and_left _ _ _ before)))|
     exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ components)))|
     exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ip (and_right _ _ _ (and_right _ _ _ before)))]. }
 apply and_intro;[|apply and_intro;assumption].
 apply and_intro;[field(and_left _ _ _ children)|apply and_intro;[field(and_left _ _ _ children)|]].
 eapply (ArithmeticProductEndpointTyping.product G M v n D L H ca av cb bv (s 4)(s 5) mm sb nb nn dd tp).
 - eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Natural[s 4;s 5]0 num)|exact xc].
 - field children.
 - field children.
 - field(and_left _ _ _ rk).
 - field(and_right _ _ _ rk).
 - exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ix num).
 - exact max1.
Qed.
End ArithmeticFusedPaidCopyBounds.
Print Assumptions ArithmeticFusedPaidCopyBounds.firing.
Print Assumptions ArithmeticFusedPaidCopyBounds.from_children.
