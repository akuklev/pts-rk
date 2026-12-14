(** Follow either child of an application in the caller's original path
    table. Each step retains the parent context and binder count. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathRows ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedQuery
 ArithmeticRankedRedexProgram ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedQuerySource ArithmeticRankedOccurrenceInduction
 ArithmeticDigitSubstitution ArithmeticSubstitutionComposition ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkRules
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedRegisteredTyping ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticSelectedStampStorage ArithmeticSelectedStampViews ArithmeticFusedSelectedApplication ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedTypedMark ArithmeticFusedZeroHead ArithmeticDevelopedSourceChecks.
Module ArithmeticDevelopedOperandAncestry.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectGet.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation fs:=(nat->term). Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation room:=ArithmeticFusedSelectedPathRows.room. Local Abbreviation reached:=ArithmeticFusedSelectedPath.reached. Local Abbreviation cap:=ArithmeticFusedSelectedPath.capacity.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation model:=ArithmeticFusedSelectedPath.model.
Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation motive:=ArithmeticRankedOccurrenceInduction.motive. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Record route:=Route{ bank:term; ceiling:term; context:term; subject:term; mark:term; depth:term; top:term }.
Definition for_source X (w:fs) b:=Route(w 14)(width X w)(w 1)(w 12)(w 13)b(w 12).
Definition below p t:=Route(bank p)(ceiling p)(context p)(subject p)(mark p)(depth p)t.
Definition evaluate (action:term->term)(p:route):=Route(action(bank p))(action(ceiling p))(action(context p))(action(subject p))(action(mark p))(action(depth p))(action(top p)).
Definition visit p E x l:=And(room(ceiling p)E(depth p)x l)
 (reached(bank p)(cap(ceiling p))(context p)(subject p)(mark p)E(depth p)x l).
Definition supports p:=And(model(cap(ceiling p))(bank p))(room(ceiling p)(context p)Zero(subject p)(mark p)).
Lemma visit_ren p E x l f:rename_formula f(visit p E x l)=visit(evaluate(rn f)p)(rn f E)(rn f x)(rn f l).
Proof. unfold visit,room;cbn[rename_formula];rewrite ArithmeticFusedSelectedPath.reached_ren;reflexivity. Qed.
Lemma visit_sub p E x l f:subst_formula f(visit p E x l)=visit(evaluate(st f)p)(st f E)(st f x)(st f l).
Proof. unfold visit,room;cbn[subst_formula];rewrite ArithmeticFusedSelectedPath.reached_sub;reflexivity. Qed.
Lemma visit_bound p E x l:bounded(visit p E x l).
Proof. unfold visit;apply bounded_and;[unfold room;repeat first[apply bounded_le|apply bounded_and]|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma supports_ren p f:rename_formula f(supports p)=supports(evaluate(rn f)p).
Proof. unfold supports,room;cbn[rename_formula rename_term];rewrite ArithmeticFusedSelectedPath.model_ren;reflexivity. Qed.
Definition applied p(e:fs):=evaluate(st(env e))p.
Lemma at_env p e f z (eq:forall i,z i=rn f(wire e i)):applied p z=evaluate(rn f)p.
Proof.
 assert(v:forall i,env z i=Var(f i))by(intro i;unfold env;rewrite eq;change(rn f(env(wire e)i)=Var(f i));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity).
 destruct p;unfold applied,evaluate;cbn;f_equal;rewrite <-(ArithmeticSubstitutionComposition.term_variables _ f);apply subst_term_ext,v.
Qed.
Lemma own p e:applied p(wire e)=p.
Proof.
 assert(id:forall t,st(env(wire e))t=t)by(intro t;rewrite <-(subst_term_identity t) at 2;apply subst_term_ext,ArithmeticFusedSelectedQueryPolicy.own_variable).
 destruct p;unfold applied,evaluate;cbn;rewrite !id;reflexivity.
Qed.
Definition at_node p e t l:=And(visit(applied p e)(e 2)t l)(Le t(top(applied p e))).
Definition visits (p:route):motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e _ t _ l _ _=>at_node p e t l)_ _ _ _).
 - intros;apply bounded_and;[apply visit_bound|apply bounded_le].
 - intros e z d t T l u a eq;assert(same:applied p e=applied p z)by(unfold applied,evaluate;f_equal;apply subst_term_ext;intro i;apply eq).
   unfold at_node;rewrite same,(eq 2);reflexivity.
 - intros;unfold at_node;cbn[rename_formula];rewrite visit_ren;unfold applied,evaluate;cbn;rewrite !ArithmeticDigitSubstitution.rename_subst_term;reflexivity.
 - intros;unfold at_node;cbn[subst_formula];rewrite visit_sub;unfold applied,evaluate;cbn;rewrite !ArithmeticSubstitutionComposition.term_comp;reflexivity.
Defined.
Lemma smaller G p e f x l (parent:derives G(at_node p e(app f x)l)):
 derives G(Le(Succ x)(top(applied p e))).
Proof. eapply transitive;[exact(ArithmeticBinaryConstructors.second_bound G TApp f x)|exact(and_right _ _ _ parent)]. Qed.
Definition child G p E f x k l r (side:bool)(source:derives G(visit p E(app f x)(tag k l r)))(paid:derives G(supports p)):
 derives G(visit p E(if side then x else f)(if side then r else l)).
Proof.
 pose(bounds:=and_left _ _ _ source).
 pose(sm:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bounds))).
 pose(marks:=ArithmeticFusedSelectedPathRows.kids G(ceiling p)false k Zero l r(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ bounds)))).
 apply and_intro.
 - apply and_intro;[get bounds|apply and_intro;[get bounds|apply and_intro]].
   + destruct side;eapply transitive;[eapply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.second_bound|exact sm|
       eapply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|exact sm].
   + destruct side;[exact(and_right _ _ _ (and_right _ _ _ marks))|exact(and_left _ _ _ (and_right _ _ _ marks))].
 - exact(ArithmeticFusedSelectedPathRows.descend G(ceiling p)(bank p)(context p)(subject p)(mark p)E(depth p)f x l r k Zero false side false
   (and_left _ _ _ paid)(and_right _ _ _ paid)bounds(and_right _ _ _ source)tt).
Qed.
Theorem from_grant G X Z P w Q U D V T oh th b (paid:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th)):
 derives G(supports(for_source X w b)).
Proof.
 pose(typed:=and_right _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ paid)).
 assert(signed:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 0)(w 1)(w 12)T Zero(w 13)th))by get paid.
 pose(cap0:=ArithmeticFusedSelectedQueryCopy.includes_source G X w).
 apply and_intro;[get paid|apply and_intro;[|apply and_intro;[apply zero|apply and_intro]]].
 - exact(transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed G X(w 0)(w 1)(w 12)T 1 typed)cap0).
 - exact(transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed G X(w 0)(w 1)(w 12)T 2 typed)cap0).
 - exact(transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.marked G X(w 0)(w 1)(w 12)Zero(w 13)th(and_left _ _ _ signed))cap0).
Qed.
(** All fields of the original activation entry for the right child. *)
Theorem right_operand G X Z P w Q U D V T oh th N E b c n u f x C o ux br
 (paid:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (anchored:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w N E b c n u))
 (old:derives G(ArithmeticOriginalApplicationOccurrences.origin X N E f x C o))
 (visited:derives G(visit(for_source X w b)E(app f x)(ArithmeticFusedSelectedApplication.label o)))
 (selected:derives G(ArithmeticSelectedStampStorage.sel(obs X)(ArithmeticSelectedStampWitness.selections X)N c(app f x)(ArithmeticFusedSelectedApplication.label o)(w 7)))
 (signed:derives G(ArithmeticFusedSelectedTypedMark.row X Z N E x(o 0)(o 12)))
 (copy:derives G(ArithmeticOccurrenceCopyDescent.move(ArithmeticFusedSelectedQuerySource.box w)c u(w 6)x(o 12)ux br)):
 derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P w N E b c n u x(o 12)ux br(o 0)(o 3)(o 13)).
Proof.
 pose(actual:=child G(for_source X w b)E f x(o 5)(o 10)(o 12)true visited(from_grant G X Z P w Q U D V T oh th b paid)).
 assert(charts:derives G(ArithmeticDevelopedSourceChecks.models X w))by get paid.
 pose(allowed:=ArithmeticSelectedStampViews.application G(ArithmeticSelectedStampStorage.size(obs X))(ArithmeticSelectedStampWitness.selections X)
  (ArithmeticHereditaryNormalSetup.syntax_bound(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X))N c f x(o 10)(o 12)(o 5)(w 7)
  (and_left _ _ _ (and_right _ _ _ charts))selected).
 pose(head:=and_left _ _ _ old);pose(dec:=and_right _ _ _ (and_right _ _ _ old)).
 pose(mark0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ dec))).
 apply and_intro.
 - apply and_intro;[exact(and_right _ _ _ actual)|apply and_intro;[exact anchored|apply and_intro;[exact(and_right _ _ _ allowed)|exact copy]]].
 - apply and_intro;[exact signed|apply and_intro;[get head|apply and_intro]].
   + exact(ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.AppNode N f x ltac:(get paid)(and_left _ _ _ head)).
   + exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ mark0))).
Qed.
End ArithmeticDevelopedOperandAncestry.
Print Assumptions ArithmeticDevelopedOperandAncestry.from_grant.
Print Assumptions ArithmeticDevelopedOperandAncestry.child.
Print Assumptions ArithmeticDevelopedOperandAncestry.right_operand.
