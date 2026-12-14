(** Compute the maximum from the two original numeric grades, and type
    the physical product in the retained destination context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticAuxiliaryTypingConstructors ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticPairSquaring
 ArithmeticTypedVariable ArithmeticTypedSourceProductGrade ArithmeticTypedSourceProductTyping ArithmeticDevelopedClassifierNormal ArithmeticFusedPathDeclarationSquarePrice ArithmeticProductEndpointTyping
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticNumericEnvelopes ArithmeticSourceModelWitnesses ArithmeticDevelopedClassifiedProduct ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticFusedOperandApplicationGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation it:=iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend). Local Abbreviation small:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw P op vs:=(fact(syntax_table P)(Succ(syntax_bound P))op vs). Local Abbreviation ceil:=ArithmeticTypedSourceProductGrade.ceiling.
Local Abbreviation two:=ArithmeticFusedZeroBinderPrice.two. Local Abbreviation target v:=(it 1200 v).
Local Opaque iterate.
Local Abbreviation mx:=ArithmeticDevelopedClassifiedProduct.mx. Local Abbreviation head:=ArithmeticDevelopedClassifiedProduct.head.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.

Theorem numeric G Q Z v a av b bv X (mz:derives G(conditions Z))(inside:derives G(incl Q Z))
 (sq:derives G(small Q v))(rz:derives G(radius v Z))(ra:derives G(raw Q Natural[a;av]))(rb:derives G(raw Q Natural[b;bv]))
 (go:forall J f c cv,mv G J f->derives J(Le c(target(rn f v)))->derives J(raw(rename_parameters f Z)Natural[c;cv])->
 derives J(raw(rename_parameters f Z)Maximum[Succ(rn f av);rn f bv;cv])->derives J(rename_formula f X)):derives G X.
Proof.
 pose(na:=ArithmeticTypedSourceTransfer.numeric G Q Z _ _ inside ra). pose(nb:=ArithmeticTypedSourceTransfer.numeric G Q Z _ _ inside rb).
 assert(num:forall vals (h:derives G(raw Q Natural vals)) i,derives G(Le(nth i vals Zero)v)).
 {intros vals h i;eapply transitive;[apply reflects;exact(field_bound _ _ _ _ _ i h)|exact(and_left _ _ _ sq)]. }
 pose(aa:=num _ ra 0). pose(bb:=num _ rb 0). pose(an:=num _ ra 1). pose(bn:=num _ rb 1).
 assert(am:forall flag,derives G(Le(mx flag av bv)(syntax_bound Z))).
 {intro flag. pose(h0:=two(mx flag)_ (ArithmeticDevelopedClassifiedProduct.mx_sub flag)eq_refl G av bv v an bn).
  eapply transitive;[exact h0|]. eapply transitive;[|exact(and_left _ _ _ rz)].
  apply(height_monotone _ 3413);destruct flag;vm_compute;lia. }
 assert(hn:derives G(Le(head av)(syntax_bound Z))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one head _ ArithmeticDevelopedClassifiedProduct.head_sub eq_refl G av v an)|eapply transitive;[|exact(and_left _ _ _ rz)];apply(height_monotone _ 3413);vm_compute;lia]. }
 pose(g:=ArithmeticTypedSourceProductGrade.construct G _ _ a av b bv(original_model _ _ mz)na nb hn(am false)(am true)).
 assert(maxb:derives G(Le(ceil a b)(target v))).
 {eapply transitive;[exact(two ceil _ ArithmeticDevelopedClassifiedProduct.ceil_sub eq_refl G a b v aa bb)|apply height_monotone;vm_compute;lia]. }
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact g];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?C0) _=>pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(syntax_bound Z)A);pose(data:=here C0 A)end.
 pose(P:=rename_parameters f Z). pose(c:=Var 1). pose(cv:=Var 0).
 pose proof(m _ maxb)as mx0;cbn [rename_formula]in mx0;rewrite ArithmeticTypedSourceProductGrade.ceiling_rename,iterate_rename in mx0.
 exact(go _ f c cv m(transitive _ _ _ _ (and_left _ _ _ data)mx0)(and_left _ _ _ (and_right _ _ _ data))(and_right _ _ _ (and_right _ _ _ data))).
Qed.

Theorem product G Q M v n D U V ca av cb bv X (mm:derives G(conditions M))(inc0:derives G(incl Q M))(size:derives G(small Q v))(cash:derives G(radius v M))
 (left:derives G(sorted M n D U ca av))(right:derives G(sorted M(Succ n)(xt D U)V cb bv))
 (nu:derives G(nf M n U))(nv:derives G(nf M(Succ n)V))(ra:derives G(raw Q Natural[ca;av]))(rb:derives G(raw Q Natural[cb;bv]))
 (nn:derives G(Le n(target v)))(dd:derives G(Le D(target v)))(pp:derives G(Le(pi U V)(target v)))
 (go:forall J f c cv,mv G J f->derives J(sorted(rename_parameters f M)(rn f n)(rn f D)(pi(rn f U)(rn f V))c cv)->derives J(rename_formula f X)):
 derives G X.
Proof.
 eapply(numeric G Q M v ca av cb bv X mm inc0 size cash ra rb).
 intros J f c cv m bound code maximum.
 pose proof(m _ left)as l;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in l.
 pose proof(m _ right)as r;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in r.
 pose proof(m _ cash)as pay;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in pay.
 assert(room:derives J(Le(iterate 256(target(rn f v)))(iterate 3413(rn f v))))by(rewrite <-iterate_add;apply height_monotone;lia).
 eapply(go J f c cv m);apply and_intro;[|exact code].
 eapply and_left;eapply(ArithmeticProductEndpointTyping.product J(rename_parameters f M)(target(rn f v))(rn f n)(rn f D)(rn f U)(rn f V)(rn f ca)(rn f av)(rn f cb)(rn f bv)c cv).
 - lift m mm conditions_rename.
 - exact(transitive _ _ _ _ room(and_left _ _ _ pay)).
 - exact(transitive _ _ _ _ room(and_right _ _ _ pay)).
 - pose proof(m _ nn)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h.
 - pose proof(m _ dd)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h.
 - pose proof(m _ pp)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename in h;exact h.
 - exact bound.
 - apply and_intro;[exact(and_left _ _ _ l)|lift m nu ArithmeticHereditaryNormalSyntax.normal_rename].
 - apply and_intro;[exact(and_left _ _ _ r)|lift m nv ArithmeticHereditaryNormalSyntax.normal_rename].
 - exact(and_right _ _ _ l).
 - exact(and_right _ _ _ r).
 - exact code.
 - exact maximum.
Qed.
End ArithmeticFusedOperandApplicationGrade.
Print Assumptions ArithmeticFusedOperandApplicationGrade.product.
