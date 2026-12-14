(** At a selected variable applied twice, the physical nested product fixes the
    shape of the inner caller's codomain through both offsets of its declaration.
    The two observations give the same whole product grade. A source sort tail
    survives substitution and readback even when its domain uses the argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingOffsetParameters
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticRankedLookupInterfaces
 ArithmeticSelectedVariableClassifier ArithmeticFusedSelectedResultPoint ArithmeticFusedSelectedResultIndependent
 ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticLookupFunctionality ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup
 ArithmeticFusedPathDeclarationLookupProvider ArithmeticFusedPathDeclarationSourcePrefix
 ArithmeticFusedPathDeclarationSelectedProduct ArithmeticFusedPathDeclarationProductTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedSourceProductTyping ArithmeticDevelopedReadbackAgreement ArithmeticCapturedBetaEndpoint ArithmeticNormalizedProgram ArithmeticBetaProductTyping ArithmeticMaximumFunctionality ArithmeticRankStampGrade ArithmeticRankStampVariableGrade ArithmeticGreedyClassifierGrades ArithmeticTypedModelSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticOrderDeductions ArithmeticFusedSelectedResultProduct ArithmeticOperationLeaves ArithmeticCapturedBinderRead ArithmeticRigidReadback ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedResultCaptured.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module HP:=ArithmeticFusedPathDeclarationRecoveredProduct.ArithmeticFusedPathDeclarationRecoveredProduct.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Import EAProofTactics.ProjectGet.
Local Ltac eqs:=repeat first [split|exact tt|assumption|apply eq_reflexivity].
Import EAProofTactics.TransportLift.
Local Abbreviation offset := ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation condition := ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation product_shape := HP.is_product.

(** Both contexts see an offset of the same declaration. Reflect the outer
    product once, then transport its codomain shape under the binder. *)
Lemma codomain_at_offsets G F k d e declaration U T A B E
 (mf : derives G (condition F))
 (caller : derives G (offset F k d declaration (pi U T)))
 (physical : derives G (offset F k e declaration (pi A (pi B E)))) :
 derives G (product_shape T).
Proof.
 eapply (ArithmeticFusedPathDeclarationProductTransport.reflect G F k d declaration U T _ mf caller).
 intros J f domain codomain m root _ first_body.
 rewrite HP.product_ren.
 pose proof (m _ mf) as cfg; rewrite ArithmeticTypingOffsetSetup.conditions_rename in cfg.
 pose proof (m _ physical) as second; rewrite ArithmeticTypingOffsetOrigin.offset_rename,
   !ArithmeticBinaryConstructors.binary_rename in second.
 pose (Fj := O.rename_parameters f F).
 assert (outer : derives J (offset Fj (rn f k) (rn f e) (pi domain codomain)
   (pi (rn f A) (pi (rn f B) (rn f E))))).
 { eapply ArithmeticFactTransport.transport; [|exact second]; eqs. }
 pose (children := ArithmeticFusedPathDeclarationProductTransport.children
   J Fj (rn f k) (rn f e) domain codomain (rn f A) (pi (rn f B) (rn f E)) cfg outer).
 eapply HP.preserve; [exact cfg|exact first_body|].
 eapply HP.reflect; [exact cfg|exact (and_right _ _ _ children)|].
 eapply HP.put; apply eq_reflexivity.
Qed.

Definition codomain_at_inputs G F n0 D0 k n C D Z Y A B E g gv U T
 (inputs : ArithmeticFusedPathDeclarationSelectedProduct.inputs G F n0 D0 k n C D Z Y A (pi B E) g gv)
 (caller : derives G (fact (syntax_table (dst F Zero Zero)) (Succ (syntax_bound (dst F Zero Zero)))
                      Lookup [C;k;pi U T])) : derives G (product_shape T).
Proof.
 destruct inputs as [mf depth prefix0 prefix1 amount csize dsize form norm price lookup first second].
 pose (incl := ArithmeticFusedPathDeclarationSourcePrefix.ArithmeticFusedPathDeclarationSourcePrefix.includes G F mf).
 pose (model := and_left _ _ _ (and_left _ _ _ (and_right _ _ _ incl))).
 pose (same := ArithmeticLookupFunctionality.lookup_unique G _ _ C k Y (pi U T) model lookup caller).
 eapply (codomain_at_offsets G F Zero (Succ k) k Z U T A B E mf); [|exact second].
 eapply ArithmeticFactTransport.transport; [|exact first]; eqs.
Qed.

Theorem codomain_at_point G Q F T Z v r p q root s D C V0 A B E U cod
 (held : H.basis G Q F T Z (wide v) v r p q root s D C)
 (point : derives G (pt Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (caller : derives G (fact (syntax_table (dst F T Z)) (Succ (syntax_bound (dst F T Z)))
                       Lookup [s 1;s 2;pi U cod])) : derives G (product_shape cod).
Proof.
 eapply (ArithmeticFusedPathDeclarationLookupProvider.provide _ _ _ _ _ _ _ _ _ _ _ _ _ _ held).
 intros J f X Y m mx size lk shift; rewrite HP.product_ren.
 pose (bas := H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m held).
 rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in bas.
 pose proof (m _ shape) as nested; cbn [rename_formula] in nested.
 rewrite !ArithmeticBinaryConstructors.binary_rename in nested.
 pose (inputs := ArithmeticFusedPathDeclarationSelectedProduct.inputs_at_lookup
   _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bas ltac:(lift m point ArithmeticFusedSymbolicOffsetEvidence.point_ren)
   nested mx size lk shift).
 pose proof (m _ caller) as here0; rewrite fact_rename in here0; cbn [map] in here0.
 rewrite ArithmeticBinaryConstructors.binary_rename in here0.
 eapply codomain_at_inputs; [exact inputs|exact here0].
Qed.

Local Abbreviation parts := ArithmeticTypedSourceProductTyping.components.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation maximum := ArithmeticMaximumFunctionality.view.

(** Recover the formation at the very sort recorded for the return. The
    common checker contains both original typing and the normality witness. *)
Lemma return_components G X n D f a T o U V result
 (mx : derives G (ready X)) (inner : derives G (orig X n D f a T o))
 (shape : derives G (Eq (o 1) (pi U V)))
 (use : forall J h P ca i cb j, mv G J h -> derives J (conditions P) ->
   derives J (parts P (Succ (rn h n)) (xt (rn h D) (rn h (o 0)))
     (rn h U) (rn h V) (rn h (o 5)) ca i cb j) -> derives J (rename_formula h result)) :
 derives G result.
Proof.
 pose (Q := obs X); pose (mq := and_left _ _ _ mx).
 pose (src := and_left _ _ _ (and_right _ _ _ inner)).
 assert (typed : derives G (ty Q n D f (pi (o 0) (o 1)))) by get src.
 assert (form : derives G (ty Q (Succ n) (xt D (o 0)) (pi U V) (srt (o 4)))).
 { assert (t : derives G (ty Q (Succ n) (xt D (o 0)) (o 1) (srt (o 4)))) by get src.
   eapply ArithmeticFactTransport.transport; [|exact t]; eqs. }
 assert (grade : derives G (num Q (o 4) (o 5))) by get src.
 eapply (ArithmeticFusedPathDeclarationProductSource.normals G Q n D f (o 0) (o 1) result mq typed).
 intros J h P m mp _ body.
 pose proof (m _ shape) as eq0; cbn [rename_formula] in eq0; rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 assert (normal : derives J (nf P (Succ (rn h n)) (pi (rn h U) (rn h V)))).
 { eapply ArithmeticFactTransport.transport; [|exact body]; eqs. }
 pose (Qh := rename_parameters h Q).
 eapply (ArithmeticDevelopedReadbackAgreement.together J Qh P Zero (rename_formula h result)
           ltac:(lift m mq conditions_rename) mp).
 intros K z R more mr iq ip _.
 pose (hz := fun t => z (h t)); pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (both _ form) as t; rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,
   !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in t.
 pose proof (more _ normal) as nn; rewrite ArithmeticHereditaryNormalSyntax.normal_rename,
   ArithmeticBinaryConstructors.binary_rename in nn; cbn [rename_term] in nn; rewrite !rename_term_comp in nn.
 unfold num in grade; pose proof (both _ grade) as ng; rewrite fact_rename in ng.
 change (derives K (ArithmeticTypedSourceTransfer.includes (rename_parameters z Qh) R)) in iq.
 unfold Qh in iq; rewrite ArithmeticCapturedBetaEndpoint.model_comp in iq.
 eapply (ArithmeticBetaProductTyping.at_sort K R (Succ (rn hz n)) (xt (rn hz D) (rn hz (o 0)))
   (rn hz U) (rn hz V) (srt (rn hz (o 4))) (rn hz (o 4)) (rn hz (o 5)) (rename_formula hz result) mr).
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ ip); exact nn.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ iq); exact t.
 - apply eq_reflexivity.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ iq); exact ng.
 - intros L g ca i cb j later comp; rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticBinaryConstructors.binary_rename in comp; cbn [rename_term] in comp; rewrite !rename_term_comp in comp.
   eapply (use L _ (rename_parameters g R) ca i cb j (ArithmeticSourceStageSelection.compose _ _ _ _ _ both later));
     [lift later mr conditions_rename|exact comp].
Qed.

Theorem at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a T1 o Y ca i cb j result (X:=Settings(dst F T Z)PS R W M0)
 (held:H.basis G Q F T Z(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(shape:derives G(Eq V0(pi A(pi B E))))
 (mx:derives G(ready X))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a T1 o))(selected:derives G(num(obs X)name(s 2)))
 (my:derives G(models Y))(target:derives G(ranks Y(Succ(s 0))(xt D A)B E ca i cb j))
 (use : forall J f U V P c b, mv G J f ->
   derives J (Eq (rn f (o 1)) (pi U V)) -> derives J (conditions P) ->
   derives J (ranks P (Succ (Succ (rn f (s 0)))) (xt (rn f (s 1)) (rn f (o 0)))
                      U V c (rn f i) b (rn f j)) ->
   derives J (maximum (Succ (rn f i)) (rn f j) (rn f (o 5))) -> derives J (rename_formula f result)) :
 derives G result.
Proof.
 pose (source := and_left _ _ _ (and_right _ _ _ inner)).
 assert (operator : derives G (ty (obs X) (Succ (s 0)) (s 1) (var name) (pi (o 0) (o 1)))) by get source.
 pose (lookup := and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _
   (and_left _ _ _ mx) selected operator)).
 pose (codomain := codomain_at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held point shape lookup).
 eapply(HP.open0 _ _ _ codomain);intros J h U V m cod.
 pose(bas:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m held);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in bas.
 pose proof(m _ inner)as ch;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticArgumentPruning.unary_rename in ch.
 pose proof(m _ mx)as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof(m _ target)as tar;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in tar.
 pose proof(m _ shape)as e;cbn[rename_formula] in e;rewrite !ArithmeticBinaryConstructors.binary_rename in e.

 pose(oh:=fun t=>rn h(o t));pose(Xh:=ren h X).
 assert(hd:derives J(ty(obs Xh)(Succ(rn h(s 0)))(rn h(s 1))(var(rn h name))(pi(oh 0)(oh 1))))by get(and_left _ _ _ (and_right _ _ _ ch)).
 unfold num in selected.
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ (and_left _ _ _ mm)ltac:(lift m selected fact_rename)hd)).
 assert(lit:derives J(fact(syntax_table(obs Xh))(Succ(syntax_bound(obs Xh)))Lookup[rn h(s 1);rn h(s 2);pi(oh 0)(pi U V)])).
 {eapply ArithmeticFactTransport.transport;[|exact lk];repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact cod]]. }
 pose(hit:=m _ point);rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in hit.
 pose(myh:=m _ my);rewrite ArithmeticTypedSourceTransfer.models_rename in myh.
 eapply (return_components J Xh (Succ (rn h (s 0))) (rn h (s 1)) (var (rn h name))
   (rn h a) (rn h T1) oh U V _ mm ch cod).
 intros K z P ca0 i0 cb0 j0 more cfg comp.
 pose (mp := ArithmeticTypedSourceTransfer.joint _ _ cfg).
 assert (middle : derives K (ranks P (Succ (Succ (rn z (rn h (s 0)))))
     (xt (rn z (rn h (s 1))) (rn z (oh 0))) (rn z U) (rn z V) ca0 i0 cb0 j0)).
 { apply and_intro; apply and_intro; get comp. }
 pose(held2:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more bas);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in held2.
 pose(h2:=more _ hit);rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in h2.
 pose proof(more _ e)as e2;cbn[rename_formula]in e2;rewrite !ArithmeticBinaryConstructors.binary_rename in e2.
 pose proof(more _ lit)as l2;rewrite fact_rename in l2;cbn[map]in l2;rewrite !ArithmeticBinaryConstructors.binary_rename in l2.
 pose proof(more _ tar)as tar2;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in tar2.
 pose proof (ArithmeticFusedSelectedResultPoint.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held2 h2 e2 l2 mp ltac:(lift more myh ArithmeticTypedSourceTransfer.models_rename)middle tar2) as pair.
 pose (hz := fun t => z (h t)).
 pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (more _ cod) as shape2; cbn [rename_formula] in shape2.
 rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in shape2.
 eapply (use K hz (rn z U) (rn z V) P ca0 cb0 both shape2 cfg).
 - unfold oh in middle; cbn beta in middle; repeat rewrite rename_term_comp in middle; repeat rewrite rename_term_comp in pair.
   apply and_intro; apply and_intro; try exact (and_left _ _ _ (and_left _ _ _ middle)); try exact (and_left _ _ _ (and_right _ _ _ middle)).
   + eapply ArithmeticFactTransport.transport; [|exact (and_right _ _ _ (and_left _ _ _ middle))].
     repeat first [split|exact tt|apply eq_reflexivity|exact (and_left _ _ _ pair)].
   + eapply ArithmeticFactTransport.transport; [|exact (and_right _ _ _ (and_right _ _ _ middle))].
     repeat first [split|exact tt|apply eq_reflexivity|exact (and_right _ _ _ pair)].
 - eapply ArithmeticMaximumFunctionality.maximum_view; [exact (original_model _ _ cfg)|].
   assert (price : derives K (fact (syntax_table P) (Succ (syntax_bound P)) Maximum
     [Succ i0;j0;rn z (oh 5)])) by get comp.
   unfold oh in price; cbn beta in price; repeat rewrite rename_term_comp in price; repeat rewrite rename_term_comp in pair.
   eapply ArithmeticFactTransport.transport; [|exact price].
   split; [apply successor;exact (and_left _ _ _ pair)|].
   split; [exact (and_right _ _ _ pair)|split; [apply eq_reflexivity|exact tt]].
Qed.

Theorem maxima G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j (X:=Settings(dst F T Z)PS R W M0)
 (held:H.basis G Q F T Z(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(shape:derives G(Eq V0(pi A(pi B E))))
 (mx:derives G(ready X))(parent0:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))(selected:derives G(num(obs X)name(s 2)))
 (my:derives G(models Y))(target:derives G(ranks Y(Succ(s 0))(xt D A)B E ca i cb j)):derives G(And (maximum (Succ (parent 3)) (parent 5) (o 5)) (maximum (Succ i) j (o 5))).
Proof.
 apply and_intro.
 - pose (src := and_left _ _ _ (and_right _ _ _ inner)).
   assert (pair : derives G (ranks (obs X) (Succ (s 0)) (s 1) (parent 0) (parent 1)
                                     (parent 2) (parent 3) (parent 4) (parent 5)))
     by get (and_left _ _ _ parent0).
   eapply ArithmeticRankStampGrade.product_value; [exact (and_left _ _ _ mx)|get src|
     exact (and_left _ _ _ pair)|exact (and_right _ _ _ pair)|apply and_intro;get src].
 - eapply (at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a
     (pi (parent 0) (parent 1)) o Y ca i cb j _ held point shape mx inner selected my target).
   intros J f U V P c b m shape0 cfg grade cost; exact cost.
Qed.

Lemma zero_tail G i j v (M : derives G (maximum (Succ i) j v)) (tail : derives G (Eq j Zero)) :
 derives G (Eq v (Succ i)).
Proof.
 apply ArithmeticMaximumFunctionality.antisymmetric.
 - eapply ArithmeticMaximumFunctionality.least; [exact M|apply reflexive|].
   eapply left_equality; [apply symmetry; exact tail|apply zero].
 - exact (and_left _ _ _ M).
Qed.

Lemma sort_grade G P n D t level code grade (mp : derives G (models P))
 (typed : derives G (ArithmeticWorkerBodyLabelledLambda.sorted P n D t code grade))
 (shape : derives G (Eq t (srt level))) : derives G (Eq grade Zero).
Proof.
 pose (w := ArithmeticGreedyClassifierGrades.footprint P).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R N T A m _ _ _ _ cfg.
 pose (K := ArithmeticTypedModelSyntax.instance (rn f w) R N T A).
 pose (Pj := rename_parameters f P).
 assert (inc : derives J (ArithmeticTypedSourceTransfer.includes Pj K)).
 { eapply ArithmeticRankStampVariableGrade.include_models; [lift m mp ArithmeticTypedSourceTransfer.models_rename|
     exact cfg|apply reflexive]. }
 pose (sorted := ArithmeticGreedyClassifierGrades.lift_sort J Pj K _ _ _ _ _ inc
           ltac:(lift m typed ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 pose proof (m _ shape) as eq0; cbn [rename_formula] in eq0; rewrite ArithmeticArgumentPruning.unary_rename in eq0.
 eapply (ArithmeticRankStampGrade.sort_value J K (rn f n) (rn f D) (rn f level) (rn f code) (rn f grade)); [exact cfg|].
 apply and_intro; [|exact (and_right _ _ _ sorted)].
 eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ sorted)]; eqs.
Qed.

Theorem literal_tails G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o out_sort target_sort Y ca i cb j (X:=Settings(dst F T Z)PS R W M0)
 (held:H.basis G Q F T Z(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(shape:derives G(Eq V0(pi A(pi B E))))
 (mx:derives G(ready X))(parent0:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))(selected:derives G(num(obs X)name(s 2)))
 (outer_tail : derives G (Eq (parent 1) (srt out_sort))) (physical_tail : derives G (Eq E (srt target_sort)))(my:derives G(models Y))(target:derives G(ranks Y(Succ(s 0))(xt D A)B E ca i cb j)):derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 pose (cost := maxima G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j
                held point shape mx parent0 inner selected my target).
 pose (Q0 := obs X).
 assert (pair : derives G (ranks Q0 (Succ (s 0)) (s 1) (parent 0) (parent 1)
                           (parent 2) (parent 3) (parent 4) (parent 5))) by get (and_left _ _ _ parent0).
 pose (left0 := sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ (and_left _ _ _ mx))
                  (and_right _ _ _ pair) outer_tail).
 pose (right0 := sort_grade _ _ _ _ _ _ _ _ my (and_right _ _ _ target) physical_tail).
 pose (left_cost := zero_tail _ _ _ _ (and_left _ _ _ cost) left0).
 pose (right_cost := zero_tail _ _ _ _ (and_right _ _ _ cost) right0).
 apply and_intro.
 - eapply imp_elim; [apply arithmetic,successor_injective|].
   eapply transitivity; [apply symmetry;exact left_cost|exact right_cost].
 - eapply transitivity; [exact left0|apply symmetry;exact right0].
Qed.

Theorem physical G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o base Y ca i cb j (X:=Settings(dst F T Z)PS R W M0)
 (held:H.basis G Q F T Z(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(shape:derives G(Eq V0(pi A(pi B E))))
 (mx:derives G(ready X))(parent0:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))(selected:derives G(num(obs X)name(s 2)))
 (independent:wit G Shift[Zero;base;o 1])(my:derives G(models Y))(target:derives G(ranks Y(Succ(s 0))(xt D A)B E ca i cb j)):derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 eapply (at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a
   (pi (parent 0) (parent 1)) o Y ca i cb j _ held point shape mx inner selected my target).
 intros J h U V P c b m cod cfg middle; intros _; cbn [rename_formula].
 pose proof (m _ parent0) as par; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in par.
 pose proof (m _ inner) as ch; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in ch.
 pose (raw := wm _ _ _ _ _ m independent).
 refine (ArithmeticFusedSelectedResultIndependent.at_calls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ par ch cod raw middle); [lift m mx ArithmeticSelectedStampLeaves.ready_ren|
   exact (ArithmeticTypedSourceTransfer.joint _ _ cfg)].
Qed.

(** Follow the actual codomain substitution and both binder readings.
    The substituted domain may still reduce. *)
Theorem read_sort_tail G Q n a raw script L H U level
 (mq : derives G (conditions Q))
 (substitution : wit G Substitute [Zero;a;pi U (srt level);raw])
 (read : derives G (ArithmeticTypedSourcePackets.read Q n raw script (pi L H))) :
 derives G (Eq H (srt level)).
Proof.
 eapply (ArithmeticFusedSelectedResultProduct.product G Zero a U (srt level) raw _ substitution).
 intros J f raised left right m product _ _ [W [R [model moved]]].
 rewrite ArithmeticArgumentPruning.unary_rename in moved.
 pose (same := ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ model moved).
 pose proof (m _ read) as run; rewrite ArithmeticTypedSourcePackets.read_rename,
   ArithmeticBinaryConstructors.binary_rename in run.
 pose (P := rename_parameters f Q).
 assert (run0 : derives J (ArithmeticTypedSourcePackets.read P (rn f n) (pi left (srt (rn f level)))
                           (rn f script) (pi (rn f L) (rn f H)))).
 { eapply ArithmeticFactTransport.transport; [|exact run].
   repeat first [split|apply eq_reflexivity|exact tt|eapply transitivity;[exact product|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact same]]]. }
 pose proof (m _ mq) as cfg; rewrite conditions_rename in cfg.
 eapply (ArithmeticCapturedBinderRead.product J P (rn f n) left (srt (rn f level))
   (rn f script) (pi (rn f L) (rn f H)) _ cfg run0).
 intros K g dl dr A B more eq0 _ _ body.
 rewrite ArithmeticBinaryConstructors.binary_rename in eq0; rewrite ArithmeticArgumentPruning.unary_rename in body.
 pose (tail := ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq0).
 pose (fixed := ArithmeticRigidReadback.leaf K false _ _ _ _ _ _ _ _ _
    (normal_model _ _ ltac:(lift more cfg conditions_rename)) body).
 cbn [rename_formula]; rewrite !ArithmeticArgumentPruning.unary_rename.
 eapply transitivity; [exact tail|apply symmetry;exact fixed].
Qed.

(** A literal sort at the end of the source product fixes both observed grades.
    The readback and the physical classifier need no separate tail hypotheses. *)
Theorem source_sort_tail G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o domain level Y ca i cb j (X:=Settings(dst F T Z)PS R W M0)
 (held:H.basis G Q F T Z(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(shape:derives G(Eq V0(pi A(pi B E))))
 (mx:derives G(ready X))(parent0:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))(selected:derives G(num(obs X)name(s 2)))
 (end_sort : derives G (Eq (o 1) (pi domain (srt level))))(my:derives G(models Y))(target:derives G(ranks Y(Succ(s 0))(xt D A)B E ca i cb j)):derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 pose (src := and_left _ _ _ (and_right _ _ _ inner)).
 pose (P := obs X); pose (cfg := and_left _ _ _ mx).
 assert (sub : wit G Substitute [Zero;a;pi domain (srt level);o 6]).
 { exists (syntax_bound P),(syntax_table P); split; [exact (original_model _ _ cfg)|].
   assert (raw : derives G (fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;a;o 1;o 6])) by get src.
   eapply ArithmeticFactTransport.transport; [|exact raw]; eqs. }
 assert (read : derives G (ArithmeticTypedSourcePackets.read P (Succ (s 0)) (o 6) (o 7) (pi (parent 0) (parent 1)))) by get src.
 pose (tail := read_sort_tail _ _ _ _ _ _ _ _ _ _ cfg sub read).
 assert (old : derives G (ranks P (Succ (s 0)) (s 1) (parent 0) (parent 1)
       (parent 2) (parent 3) (parent 4) (parent 5))) by get (and_left _ _ _ parent0).
 pose (zero0 := sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ cfg) (and_right _ _ _ old) tail).
 assert (cost : derives G (maximum (Succ (parent 3)) (parent 5) (o 5))).
 { eapply ArithmeticRankStampGrade.product_value; [exact cfg|get src|exact (and_left _ _ _ old)|
     exact (and_right _ _ _ old)|apply and_intro;get src]. }
 pose (before := zero_tail _ _ _ _ cost zero0).
 eapply (at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a
    (pi (parent 0) (parent 1)) o Y ca i cb j _ held point shape mx inner selected my target).
 intros J f U V K c b m recognized mk pair total.
 pose proof (m _ end_sort) as literal; cbn [rename_formula] in literal.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in literal.
 pose (same := transitivity _ _ _ _ (symmetry _ _ _ recognized) literal).
 pose (tail1 := ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same).
 pose (zero1 := sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mk) (and_right _ _ _ pair) tail1).
 pose (after := zero_tail _ _ _ _ total zero1).
 cbn [rename_formula]; apply and_intro.
 - eapply imp_elim; [apply arithmetic,successor_injective|].
   eapply transitivity; [apply symmetry;exact (m _ before)|exact after].
 - eapply transitivity; [exact (m _ zero0)|apply symmetry;exact zero1].
Qed.

End ArithmeticFusedSelectedResultCaptured.
Print Assumptions ArithmeticFusedSelectedResultCaptured.codomain_at_point.
Print Assumptions ArithmeticFusedSelectedResultCaptured.at_selected.
Print Assumptions ArithmeticFusedSelectedResultCaptured.maxima.
Print Assumptions ArithmeticFusedSelectedResultCaptured.literal_tails.
Print Assumptions ArithmeticFusedSelectedResultCaptured.physical.
Print Assumptions ArithmeticFusedSelectedResultCaptured.read_sort_tail.
Print Assumptions ArithmeticFusedSelectedResultCaptured.source_sort_tail.
