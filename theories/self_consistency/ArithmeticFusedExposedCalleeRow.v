(** Construct the physical callee row when its classifier exposes a product
    at the end of the read. Its original classifier may have any head. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticFusedCalleeReadNormal ArithmeticFusedCalleeProductRead
 ArithmeticFusedSortGradeInduction ArithmeticFusedSpineLowerDomain ArithmeticFusedLowerSortSubstitution ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticRankedLookupInterfaces ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticProductEndpointTyping
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedMarkedCallee ArithmeticCapturedLowerEntry ArithmeticNeutralClassifierReadback ArithmeticDevelopedClassifiedProduct
 ArithmeticTypedSourceProductGrade ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroBinderPrice ArithmeticParallelPassBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedExposedCalleeRow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation bounds:=ArithmeticFusedCalleeProductRead.bounds. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
 Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs.
Local Abbreviation output:=ArithmeticCapturedLowerEntry.row. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation acted:=ArithmeticParallelPassBounds.acted. Local Opaque iterate.

Definition space v M:=And(Le(iterate 640 v)(syntax_bound M))(Le(iterate 640 v)(normal_bound M)).
Lemma space_ren v M f:rename_formula f(space v M)=space(rn f v)(rename_parameters f M).
Proof. unfold space;cbn[rename_formula];rewrite iterate_rename;reflexivity. Qed.
Lemma at_window G M v (paid:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v M)):
 derives G(space(iterate 1200 v)M).
Proof. unfold space;rewrite <-iterate_add;apply and_intro;eapply transitive;
 [apply(height_monotone _ 3413);lia|field paid|apply(height_monotone _ 3413);lia|field paid]. Qed.

Theorem from_sorted_using G M v s body x h y j c i rank
 (mm:derives G(conditions M))(paid:derives G(space v M))(small:bounds G v[s 0;s 1;s 2;s 3;s 5;s 6;s 10])
 (entry:derives G(inputs M s body x h y j))(seen:derives G(sorted M(s 0)(s 1)(s 6)c i))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(s 8))rank)):
 derives G(output M s body x h y j).
Proof.
 pose(args:=and_left _ _ _ entry). pose(rest:=and_right _ _ _ entry). pose(old:=and_left _ _ _ (and_right _ _ _ rest)).
 pose(number:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 pose(reads:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 pose(cap:=height_monotone 128 640 ltac:(lia) G v). pose(bs:=transitive _ _ _ _ cap(and_left _ _ _ paid)). pose(bn:=transitive _ _ _ _ cap(and_right _ _ _ paid)).
 pose(source_code:=ArithmeticFusedSpineLowerDomain.numeral G M v(s 9)(s 10)mm bs number(small 6)).
 pose(w:=iterate 128 v). pose(top:=increasing 128 G v).
 assert(paid2:derives G(And(Le(iterate 512 w)(syntax_bound M))(Le(iterate 512 w)(normal_bound M)))).
 {unfold w;rewrite <-iterate_add;apply and_intro;eapply transitive;[apply(height_monotone _ 640);lia|field paid|apply(height_monotone _ 640);lia|field paid]. }
 pose(r0:=and_right _ _ _ reads). pose(recpt:=ArithmeticNeutralClassifierReadback.close _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ r0)(and_right _ _ _ r0)).
 pose(domain:=and_left _ _ _ (and_right _ _ _ args)).
 pose(e:=and_left _ _ _ (ArithmeticDevelopedLowerSortReturn.compare G M w(s 0)(s 1)(s 2)(s 3)(s 4)(s 6)(s 7)(s 8)(s 9)(s 10)c i rank mm
 (and_left _ _ _ paid2)(and_right _ _ _ paid2)(transitive _ _ _ _ (small 0)top)(transitive _ _ _ _ (small 1)top)
 (transitive _ _ _ _ (small 2)top)(transitive _ _ _ _ (small 3)top)source_code
 (and_intro _ _ _ (and_left _ _ _ domain)(and_right _ _ _ (and_right _ _ _ args)))(and_right _ _ _ domain)(and_left _ _ _ args)old number recpt (ArithmeticFusedCalleeReadNormal.from_read G M M v(s 0)y j(s 6)mm mm bs bn(small 0)(small 5)(and_right _ _ _ r0)) seen ih lower)).
 assert(cf:derives G(typed M(s 0)(s 1)(s 6)(srt(s 9)))).
 { apply and_intro.
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ seen)];repeat first[split|exact tt|apply eq_reflexivity|unfold srt,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry;exact e]].
   - exact(ArithmeticFusedCalleeReadNormal.from_read G M M v(s 0)y j(s 6)mm mm bs bn(small 0)(small 5)(and_right _ _ _ r0)). }
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G M M v(s 0)x h(s 5)mm mm bs bn(small 0)(small 4)(and_right _ _ _ (and_left _ _ _ reads))).
 unfold output,ArithmeticCapturedLowerEntry.row;repeat first[exact cf|exact norm|field args|field rest|field reads|apply and_intro].
Qed.
Theorem from_sorted G M v s body x h y j c i rank
 (mm:derives G(conditions M))(paid:derives G(space v M))(small:bounds G v[s 0;s 1;s 2;s 3;s 5;s 6;s 10])
 (entry:derives G(inputs M s body x h y j))(seen:derives G(sorted M(s 0)(s 1)(s 6)c i))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(s 8))rank)):
 derives G(output M s body x h y j).
Proof. eapply(from_sorted_using G M v s body x h y j c i rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Local Abbreviation maxhead:=ArithmeticDevelopedClassifiedProduct.mx. Local Abbreviation head:=ArithmeticDevelopedClassifiedProduct.head.
Local Abbreviation ceil:=ArithmeticTypedSourceProductGrade.ceiling.
Lemma product_sort G M v n D L H ca i cb j X
 (mm:derives G(conditions M))(paid:derives G(space v M))(small:bounds G v[n;D;pi L H;i;j])
 (seen:derives G(grades M n D L H ca i cb j))(normal:derives G(nf M n(pi L H)))
 (go:forall J f c k,mv G J f->derives J(sorted(rename_parameters f M)(rn f n)(rn f D)(pi(rn f L)(rn f H))c k)->derives J(rename_formula f X)):
 derives G X.
Proof.
 pose(left:=and_left _ _ _ seen). pose(right:=and_right _ _ _ seen). pose(na:=and_right _ _ _ left). pose(nb:=and_right _ _ _ right).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n L H mm normal).
 assert(ln0:derives G(nf M n L))by field kids. assert(rn0:derives G(nf M(Succ n)H))by field kids.
 pose(cap:=transitive _ _ _ _ (height_monotone 128 640 ltac:(lia)G v)(and_left _ _ _ paid)).
 pose(ca0:=ArithmeticFusedSpineLowerDomain.numeral G M v ca i mm cap na(small 3)). pose(cb0:=ArithmeticFusedSpineLowerDomain.numeral G M v cb j mm cap nb(small 4)).
 assert(mx:forall flag,derives G(Le(maxhead flag i j)(syntax_bound M))).
 {intro flag;eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two(maxhead flag)_ (ArithmeticDevelopedClassifiedProduct.mx_sub flag)eq_refl G i j v(small 3)(small 4))|].
  eapply transitive;[|exact(and_left _ _ _ paid)];apply height_monotone;destruct flag;vm_compute;lia. }
 assert(hn:derives G(Le(head i)(syntax_bound M))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one head _ ArithmeticDevelopedClassifiedProduct.head_sub eq_refl G i v(small 3))|].
  eapply transitive;[|exact(and_left _ _ _ paid)];apply height_monotone;vm_compute;lia. }
 pose(val0:=ArithmeticTypedSourceProductGrade.construct G _ _ ca i cb j(original_model _ _ mm)na nb hn(mx false)(mx true)).
 assert(ceiling:derives G(Le(ceil ca cb)(iterate 256 v))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two ceil _ ArithmeticDevelopedClassifiedProduct.ceil_sub eq_refl G ca cb(iterate 128 v)ca0 cb0)|].
  rewrite <-iterate_add;apply height_monotone;vm_compute;lia. }
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact val0];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?B) _=>pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(syntax_bound M)A);pose(data:=here B A);pose(J:=A::B)end.
 pose proof(m _ ceiling)as en;cbn[rename_formula]in en;rewrite ArithmeticTypedSourceProductGrade.ceiling_rename,iterate_rename in en.
 pose proof(m _ right)as r;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in r.
 pose proof(m _ left)as l;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in l.
 pose proof(m _ (small 2))as pp;cbn[nth rename_formula]in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 pose(cash:=ltac:(lift m paid space_ren):derives J(space(rn f v)(rename_parameters f M))).
 pose(top:=increasing 256 J(rn f v)). pose(code:=and_left _ _ _ (and_right _ _ _ data)).
 apply(go J f (Var 1)(Var 0)m);apply and_intro;[|exact code].
 eapply and_left;eapply(ArithmeticProductEndpointTyping.product J(rename_parameters f M)(iterate 256(rn f v))(rn f n)(rn f D)(rn f L)(rn f H)(rn f ca)(rn f i)(rn f cb)(rn f j)(Var 1)(Var 0)).
 - lift m mm conditions_rename.
 - rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 640);lia|field cash].
 - rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 640);lia|field cash].
 - exact(transitive _ _ _ _ (m _ (small 0))top).
 - exact(transitive _ _ _ _ (m _ (small 1))top).
 - exact(transitive _ _ _ _ pp top).
 - exact(transitive _ _ _ _ (and_left _ _ _ data)en).
 - apply and_intro;[field l|lift m ln0 ArithmeticHereditaryNormalSyntax.normal_rename].
 - apply and_intro;[field r|lift m rn0 ArithmeticHereditaryNormalSyntax.normal_rename].
 - field l.
 - field r.
 - exact code.
 - field data.
Qed.

Theorem at_product_using G M v s body x h y j L H ca i cb k rank
 (mm:derives G(conditions M))(paid:derives G(space v M))(small:bounds G v[s 0;s 1;s 2;s 3;s 5;s 6;s 10;i;k])
 (entry:derives G(inputs M s body x h y j))(result:derives G(Eq(s 6)(pi L H)))(seen:derives G(grades M(s 0)(s 1)L H ca i cb k))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(s 8))rank)):derives G(output M s body x h y j).
Proof.
 pose(cap:=height_monotone 128 640 ltac:(lia) G v).
 pose(reads:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry))))).
 pose(nf0:=ArithmeticFusedCalleeReadNormal.from_read G M M v(s 0)y j(s 6)mm mm(transitive _ _ _ _ cap(and_left _ _ _ paid))(transitive _ _ _ _ cap(and_right _ _ _ paid))(small 0)(small 5)(and_right _ _ _ reads)).
 assert(pn:derives G(nf M(s 0)(pi L H)))by(eapply ArithmeticFactTransport.transport;[|exact nf0];repeat first[split|exact tt|apply eq_reflexivity|exact result]).
 assert(small0:bounds G v[s 0;s 1;pi L H;i;k]).
 { intros [|[|[|[|[|p]]]]];first[exact(small 0)|exact(small 1)|exact(left_equality _ _ _ _ result(small 5))|exact(small 7)|exact(small 8)|destruct p;apply zero]. }
 eapply(product_sort G M v(s 0)(s 1)L H ca i cb k _ mm paid small0 seen pn).
 intros J f c z m sort0;rewrite ArithmeticCapturedLowerEntry.row_ren.
 pose proof(m _ result)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 assert(seen0:derives J(sorted(rename_parameters f M)(rn f(s 0))(rn f(s 1))(rn f(s 6))c z)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ sort0)]|exact(and_right _ _ _ sort0)];
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact e]. }
 eapply(from_sorted_using J(rename_parameters f M)(rn f v)(acted f s)(rn f body)(rn f x)(rn f h)(rn f y)(rn f j)c z(rn f rank)).
 all:try first[lift m mm conditions_rename|lift m paid space_ren|
 lift m entry ArithmeticFusedMarkedCallee.inputs_ren|exact seen0|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ lower)].
 intros [|[|[|[|[|[|[|p]]]]]]];first[exact(m _ (small 0))|exact(m _ (small 1))|exact(m _ (small 2))|exact(m _ (small 3))|exact(m _ (small 4))|exact(m _ (small 5))|exact(m _ (small 6))|destruct p;apply zero].
Qed.
Theorem at_product G M v s body x h y j L H ca i cb k rank
 (mm:derives G(conditions M))(paid:derives G(space v M))(small:bounds G v[s 0;s 1;s 2;s 3;s 5;s 6;s 10;i;k])
 (entry:derives G(inputs M s body x h y j))(result:derives G(Eq(s 6)(pi L H)))(seen:derives G(grades M(s 0)(s 1)L H ca i cb k))
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ(s 8))rank)):derives G(output M s body x h y j).
Proof. eapply(at_product_using G M v s body x h y j L H ca i cb k rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedExposedCalleeRow.
Print Assumptions ArithmeticFusedExposedCalleeRow.from_sorted.
Print Assumptions ArithmeticFusedExposedCalleeRow.at_product.
Print Assumptions ArithmeticFusedExposedCalleeRow.from_sorted_using.
