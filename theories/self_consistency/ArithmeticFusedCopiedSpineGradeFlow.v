(** Carry the original grade across every proper operator. An unselected
    head remains neutral. A selected head bounds both formation grades
    of each subsequent application by the single original rank. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineLeaf
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticFusedOccurrenceCopySpineLocate ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedCopiedSpineGrade ArithmeticFusedCopiedSpineBounds
 ArithmeticTypedProductGrades ArithmeticOriginalApplicationOccurrences ArithmeticRankedLookupInterfaces ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses
 ArithmeticFusedSelectedApplication ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticInductionSyntax ArithmeticClauseRenaming.
Module ArithmeticFusedCopiedSpineGradeFlow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation bd:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation grade:=ArithmeticFusedCopiedSpineGrade.result. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation price:=ArithmeticFusedCopiedSpineGrade.price. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation anchor:=ArithmeticFusedCopiedSpineBounds.anchor.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box. Local Abbreviation head:=ArithmeticFusedSelectedSpineSyntax.app_head.
Local Abbreviation endcase:=ArithmeticFusedOccurrenceCopySpineFold.endcase. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation selected:=ArithmeticFusedOccurrenceCopySpineTerminal.selected.
Local Abbreviation bounds e o u:=(Or(inert(ArithmeticFusedCopiedSpineGrade.carrier e)u)(bd(o 3)(o 5)(e 20))).

Definition head_cost G X (e:nat->term):=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=ren g X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->
 derives J(selected Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->derives J(bd(o 3)(o 5)(z 20)).

Lemma terminal G X e f x T o uf ux bl br (fr:node G X e f x T o uf ux bl br)(last:derives G(endcase X e f o uf bl))
 (cost:derives(selected X(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f(pi(o 0)(o 1))uf bl::G)(bd(o 3)(o 5)(e 20))):derives G(bounds e o uf).
Proof.
 destruct fr as [original fn arg left right parent copied].
 pose(small:=ArithmeticFusedCopiedSpineGrade.covered _ e _ _ _ _ left).
 eapply or_elim;[exact last| |].
 - apply or_left;apply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under;exact small].
 - apply or_right;exact cost.
Qed.

Lemma extend G X e f x T o uf ux bl br (mx:derives G(ready X))(ct:derives G(chart X(e 0)))
 (fr:node G X e f x T o uf ux bl br)(app0:derives G(head f))(prev:derives G(grade e(o 10)uf)):derives G(bounds e o uf).
Proof.
 destruct fr as [original fn arg left right parent copied].
 eapply or_elim;[exact prev|apply or_left,here|].
 apply or_right;eapply(ArithmeticFusedCopiedSpineBounds.proper _ X(e 0)(e 1)(e 2)f(o 0)(o 1)(o 10)(o 2)(o 3)(o 4)(o 5)(e 20));
 [apply under;exact mx|apply under;exact ct|apply under;exact app0|apply under;exact fn|apply under;field(and_left _ _ _ original)|apply here].
Qed.

Lemma append G X e f x T o uf ux bl br (fr:node G X e f x T o uf ux bl br)(h:derives G(bounds e o uf)):derives G(bounds e o(app uf ux)).
Proof.
 destruct fr as [original fn arg left right parent copied].
 pose(size:=ArithmeticFusedCopiedSpineGrade.covered _ e _ _ _ _ copied).
 eapply or_elim;[exact h|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact size|apply here]|apply or_right,here].
Qed.

Lemma record_grade G e o uf ux (h:derives G(bounds e o(app uf ux))):derives G(grade e(label o)(app uf ux)).
Proof. eapply or_elim;[exact h|apply or_left,here|apply or_right,ArithmeticFusedCopiedSpineGrade.pack;eapply and_right;apply here]. Qed.

Lemma anchored G X e U c (mx:derives G(ready X))(start:derives G(anchor(obs X)(e 1)(e 2)(e 3)U c(e 20))):head_cost G X e.
Proof.
 intros J g z Y m ez ey f x T o uf ux bl br fr d active.
 pose proof(m _ start)as base;rewrite ArithmeticFusedCopiedSpineBounds.anchor_ren in base.
 rewrite (ez 20);subst Y.
 destruct fr as [original fn arg left right parent copied].
 eapply(ArithmeticFusedCopiedSpineBounds.selected J (obs(ren g X))(z 1)(z 2)(z 3)(rn g U)(rn g c)(rn g(e 20))(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)).
 - lift m (and_left _ _ _ mx) conditions_rename.
 - rewrite (ez 1),(ez 2),(ez 3);exact base.
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ active))).
 - field(and_left _ _ _ original).
Qed.

Theorem through G X e t T l u a (mx:derives G(ready X))(ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))(base:head_cost G X e)
 (call:derives G(head t))(old:derives G(signed X(e 0)(e 1)(e 2)t T l))(copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a)):derives G(grade e l u).
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineFold.through G ArithmeticFusedCopiedSpineGrade.motive X e t T l u a mx ct machine _ call old copy).
 Unshelve.
 constructor.
 - intros J g z Y m ez ey f x C o uf ux bl br fr d last.
   apply record_grade;eapply append;[exact fr|];eapply terminal;[exact fr|exact last|].
   match goal with |-derives (?P::_) _=>pose(more:=fun A(q:derives G A)=>under J P _ (m _ q));
   pose(next:=ArithmeticFusedOccurrenceCopySpineFold.weaken J P Y z f x C o uf ux bl br fr)end.
   exact(base _ g z Y more ez ey f x C o uf ux bl br next(under _ _ _ d)(here _ _)).
 - intros J g z Y m ez ey f x C o uf ux bl br fr app0 prev.
   subst Y;apply record_grade;eapply append;[exact fr|];eapply(extend J (ren g X) z f x C o uf ux bl br);[lift m mx ArithmeticSelectedStampLeaves.ready_ren|rewrite(ez 0);lift m ct ArithmeticFusedSelectedTypedMarkTable.model_ren|exact fr|exact app0|exact prev].
Qed.

Lemma function_with G X e f x T o uf ux bl br (mx:derives G(ready X))(ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))
 (base:head_cost G X e)(fr:node G X e f x T o uf ux bl br):derives G(bounds e o uf).
Proof.
 destruct fr as [original fn arg left right parent copied].
 pose(fr:=ArithmeticFusedOccurrenceCopySpineFrame.Frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ original fn arg left right parent copied).
 eapply or_elim;[exact(ArithmeticFusedSelectedSpineLeaf.leaf_or_app G X(e 1)(e 2)f x T o mx original)| |].
 - match goal with |-derives (?P::_) _=>pose(fr1:=ArithmeticFusedOccurrenceCopySpineFold.weaken G P X e f x T o uf ux bl br fr)end.
   eapply terminal;[exact fr1|eapply ArithmeticFusedOccurrenceCopySpineTerminal.at_leaf;[apply under;exact mx|apply under;exact machine|apply under;exact left|apply here]|].
   match goal with |-derives (?S0::?D0::G) _=>pose(fr2:=ArithmeticFusedOccurrenceCopySpineFold.weaken _ S0 X e f x T o uf ux bl br fr1);
     assert(m:mv G (S0::D0::G)(fun i=>i))by(intros A h;rewrite ArithmeticInductionSyntax.rename_identity;apply under,under;exact h)end.
   eapply(base _ (fun i=>i) e X m);[intro i;symmetry;apply ArithmeticClauseRenaming.term_identity| |exact fr2|apply under,here|apply here].
   destruct X as [Q P r s b];unfold ren,ArithmeticSelectedStampWitness.ren,ArithmeticSelectedStampWitness.map_settings;cbn.
   f_equal;try(symmetry;apply ArithmeticClauseRenaming.term_identity);
     first[rewrite <-(map_parameters_identity Q) at 1;apply map_parameters_ext;intro t;symmetry;apply ArithmeticClauseRenaming.term_identity|
     rewrite <-(ArithmeticSelectedStampWitness.O.map_parameters_identity P) at 1;
     apply ArithmeticSelectedStampWitness.O.map_parameters_ext;intro t;symmetry;apply ArithmeticClauseRenaming.term_identity].
 - match goal with |-derives (?P::_) _=>pose(fr1:=ArithmeticFusedOccurrenceCopySpineFold.weaken G P X e f x T o uf ux bl br fr)end.
   eapply extend;[apply under;exact mx|apply under;exact ct|exact fr1|apply here|].
   eapply(through _ X e f(pi(o 0)(o 1))(o 10)uf bl);[apply under;exact mx|apply under;exact ct|apply under;exact machine|
   idtac|apply here|apply under;exact fn|apply under;exact left].
   intros J g z Y m ez ey. apply(base J g z Y);[intros A h;apply m,under;exact h|exact ez|exact ey].
Qed.
Lemma frame_with G X e f x T o uf ux bl br (mx:derives G(ready X))(ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))
 (base:head_cost G X e)(fr:node G X e f x T o uf ux bl br):derives G(bounds e o(app uf ux)).
Proof. exact(append G X e f x T o uf ux bl br fr(function_with G X e f x T o uf ux bl br mx ct machine base fr)). Qed.
Theorem at_frame G X e U c f x T o uf ux bl br (mx:derives G(ready X))(ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))
 (start:derives G(anchor(obs X)(e 1)(e 2)(e 3)U c(e 20)))(fr:node G X e f x T o uf ux bl br):derives G(bounds e o(app uf ux)).
Proof. exact(frame_with G X e f x T o uf ux bl br mx ct machine(anchored _ _ _ _ _ mx start)fr). Qed.
End ArithmeticFusedCopiedSpineGradeFlow.
Print Assumptions ArithmeticFusedCopiedSpineGradeFlow.through.
Print Assumptions ArithmeticFusedCopiedSpineGradeFlow.at_frame.
