(** Rebuild the classifier field of the real callee row. The caller sees
    two formations in its own context, at potentially different grades.
    Source product inversion supplies the original maximum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticFusedCalleeReadNormal ArithmeticFusedCalleeProductRead
 ArithmeticFusedSortGradeInduction ArithmeticFusedSpineLowerDomain ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax ArithmeticFusedCompactVariableOrigin
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticRankedLookupInterfaces ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticFusedZeroHead
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticProductEndpointTyping ArithmeticFusedPathDeclarationSquarePrice ArithmeticMaximumFunctionality
 ArithmeticCallBounds ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping ArithmeticFusedMarkedCallee ArithmeticCapturedLowerEntry ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedCalleeProductFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation bounds:=ArithmeticFusedCalleeProductRead.bounds.
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs. Local Abbreviation output:=ArithmeticCapturedLowerEntry.row. Local Opaque iterate.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma rebuild_using G M v n D y A aa av U V L H x h c j la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;pi U V;pi L H;x;h;j;li;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (old:derives G(typed M(Succ n)(xt D A)(pi U V)(srt c)))(number:derives G(num M c j))
 (receipt:derives G(row M n Zero y(pi U V)x h(pi L H)))(seen:derives G(grades M n D L H la li d b))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ av)rank)):derives G(typed M n D(pi L H)(srt c)).
Proof.
 pose(cap:=height_monotone 128 3413 ltac:(lia) G v). pose(bs:=transitive _ _ _ _ cap(and_left _ _ _ paid)). pose(bn:=transitive _ _ _ _ cap(and_right _ _ _ paid)).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G M M v n x h(pi L H)mm mm bs bn(small 0)(small 5)(and_right _ _ _ receipt)).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n L H mm norm).
 pose(left:=and_left _ _ _ seen). pose(right:=and_right _ _ _ seen).
 assert(after:derives G(ArithmeticFusedCalleeProductRead.formed M n D L H la li d b)).
 { unfold ArithmeticFusedCalleeProductRead.formed;repeat first[field left|field right|field kids|apply and_intro]. }
 eapply(ArithmeticBetaProductTyping.at_sort G M(Succ n)(xt D A)U V(srt c)c j _ mm(and_right _ _ _ old)(and_left _ _ _ old)(eq_reflexivity _ _)number).
 intros J f ua ui cb ab m parts;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in parts. pose(M1:=rename_parameters f M).
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(before:=ArithmeticFusedCalleeProductRead.from_product _ _ _ _ _ _ _ _ _ _ _ parts).
 assert(mx:derives J(raw M1 Maximum[Succ ui;ab;rn f j]))by field parts.
 pose(view:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ cfg)mx).
 pose(ub:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ view))(m _ (small 8))).
 pose(ab0:=transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ view))(m _ (small 8))).
 pose proof(m _ receipt)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename in rd.
 pose proof(m _ after)as out;rewrite ArithmeticFusedCalleeProductRead.formed_ren in out.
 assert(sb:bounds J(rn f v)[rn f n;rn f D;rn f y;rn f A;pi(rn f U)(rn f V);pi(rn f L)(rn f H);rn f x;rn f h;ui;rn f li;ab;rn f b]).
 { pose(p:=ArithmeticFusedCalleeProductRead.move_bounds _ _ _ _ _ m small);cbn[map]in p;rewrite !ArithmeticBinaryConstructors.binary_rename in p.
   intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];first[exact(p 0)|exact(p 1)|exact(p 2)|exact(p 3)|exact(p 4)|exact(p 5)|exact(p 6)|exact(p 7)|exact ub|exact(p 9)|exact ab0|exact(p 10)|destruct i;apply zero]. }
 pose(eq0:=ArithmeticFusedCalleeProductRead.price_using J M1(rn f v)(rn f n)(rn f D)(rn f y)(rn f A)(rn f aa)(rn f av)
 (rn f U)(rn f V)(rn f L)(rn f H)(rn f x)(rn f h)ua ui cb ab(rn f la)(rn f li)(rn f d)(rn f b)(rn f rank)cfg
 ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)sb ltac:(lift m ann ArithmeticWorkerBodyLabelledLambda.sorted_rename)
 ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren)before out rd
 ltac:(exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih))(m _ lower)).
 pose(w:=iterate 128(rn f v)). pose(top:=increasing 128 J(rn f v)). pose(paid1:=ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren):derives J(funds(rn f v)M1)).
 pose(lim:=transitive _ _ _ _ (height_monotone 128 3413 ltac:(lia) J(rn f v))(and_left _ _ _ paid1)).
 pose(nc:=ltac:(unfold num in number;lift m number fact_rename):derives J(num M1(rn f c)(rn f j))).
 pose(bound:=ArithmeticFusedSpineLowerDomain.numeral J M1(rn f v)(rn f c)(rn f j)cfg lim nc(m _ (small 8))).
 eapply(ArithmeticProductEndpointTyping.product J M1 w(rn f n)(rn f D)(rn f L)(rn f H)(rn f la)(rn f li)(rn f d)(rn f b)(rn f c)(rn f j)cfg).
 - unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|field paid1].
 - unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|field paid1].
 - exact(transitive _ _ _ _ (sb 0)top).
 - exact(transitive _ _ _ _ (sb 1)top).
 - exact(transitive _ _ _ _ (sb 5)top).
 - exact bound.
 - apply and_intro;field out.
 - apply and_intro;field out.
 - field out.
 - field out.
 - exact nc.
 - eapply ArithmeticFactTransport.transport;[|exact mx];repeat first[split|exact tt|apply eq_reflexivity|apply successor;exact(and_left _ _ _ eq0)|exact(and_right _ _ _ eq0)].
Qed.
Lemma rebuild G M v n D y A aa av U V L H x h c j la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;pi U V;pi L H;x;h;j;li;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (old:derives G(typed M(Succ n)(xt D A)(pi U V)(srt c)))(number:derives G(num M c j))
 (receipt:derives G(row M n Zero y(pi U V)x h(pi L H)))(seen:derives G(grades M n D L H la li d b))
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av)rank)):derives G(typed M n D(pi L H)(srt c)).
Proof. eapply(rebuild_using G M v n D y A aa av U V L H x h c j la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Theorem at_inputs_using G M v s body x h y j U V L H la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[s 0;s 1;s 2;s 3;s 4;s 6;y;j;s 10;li;b;s 5])
 (entry:derives G(inputs M s body x h y j))(source:derives G(Eq(s 4)(pi U V)))(result:derives G(Eq(s 6)(pi L H)))
 (seen:derives G(grades M(s 0)(s 1)L H la li d b))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(s 8))rank)):
 derives G(output M s body x h y j).
Proof.
 pose(args:=and_left _ _ _ entry). pose(rest:=and_right _ _ _ entry). pose(typing:=and_left _ _ _ (and_right _ _ _ rest)).
 pose(number:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 pose(reads:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 assert(old:derives G(typed M(Succ(s 0))(xt(s 1)(s 3))(pi U V)(srt(s 9)))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ typing)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ typing)]];eqs. }
 assert(rd:derives G(row M(s 0)Zero(s 2)(pi U V)y j(pi L H))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ reads))]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ reads))]];eqs. }
 pose(sb:=left_equality _ _ _ _ source(small 4)). pose(rb:=left_equality _ _ _ _ result(small 5)).
 assert(local0:bounds G v[s 0;s 1;s 2;s 3;pi U V;pi L H;y;j;s 10;li;b]).
 {intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];first[exact(small 0)|exact(small 1)|exact(small 2)|exact(small 3)|exact sb|exact rb|
 exact(small 6)|exact(small 7)|exact(small 8)|exact(small 9)|exact(small 10)|destruct i;apply zero]. }
 pose(domain:=and_left _ _ _ (and_right _ _ _ args)).
 pose(made:=rebuild_using G M v(s 0)(s 1)(s 2)(s 3)(s 7)(s 8)U V L H y j(s 9)(s 10)la li d b rank mm paid local0
 (and_intro _ _ _ (and_left _ _ _ domain)(and_right _ _ _ (and_right _ _ _ args)))(and_right _ _ _ domain)(and_left _ _ _ args)old number rd seen ih lower).
 assert(cf:derives G(typed M(s 0)(s 1)(s 6)(srt(s 9)))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ made)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ made)]];
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact result]. }
 pose(cap:=height_monotone 128 3413 ltac:(lia) G v).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G M M v(s 0)x h(s 5)mm mm(transitive _ _ _ _ cap(and_left _ _ _ paid))
 (transitive _ _ _ _ cap(and_right _ _ _ paid))(small 0)(small 11)(and_right _ _ _ (and_left _ _ _ reads))).
 unfold output,ArithmeticCapturedLowerEntry.row;repeat first[exact cf|exact norm|field args|field rest|field reads|apply and_intro].
Qed.
Theorem at_inputs G M v s body x h y j U V L H la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[s 0;s 1;s 2;s 3;s 4;s 6;y;j;s 10;li;b;s 5])
 (entry:derives G(inputs M s body x h y j))(source:derives G(Eq(s 4)(pi U V)))(result:derives G(Eq(s 6)(pi L H)))
 (seen:derives G(grades M(s 0)(s 1)L H la li d b))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(s 8))rank)):
 derives G(output M s body x h y j).
Proof. eapply(at_inputs_using G M v s body x h y j U V L H la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedCalleeProductFormation.
Print Assumptions ArithmeticFusedCalleeProductFormation.at_inputs.
Print Assumptions ArithmeticFusedCalleeProductFormation.at_inputs_using.
