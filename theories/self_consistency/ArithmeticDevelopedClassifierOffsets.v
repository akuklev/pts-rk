(** A synchronized insertion history for the six fields of the dependent
    classifier. One cutoff and one amount move the argument, the applied
    type and the domain. Both binder bodies use the successor cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticStructuralCallBounds ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFusedPathClosure
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticClauseRenaming.
Module ArithmeticDevelopedClassifierOffsets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact.
Definition vertex n arg cod total dom body:=tuple_term[n;arg;cod;total;dom;body].
Definition ceiling w:=vertex w w w w w w.
Definition source (s:nat->term):=vertex(s 0)(s 1)(s 2)(s 3)(s 4)(s 5).
Definition dest (s:nat->term):=vertex(s 6)(s 7)(s 8)(s 9)(s 10)(s 11).
Definition offsets w O (s:nat->term):=
 let k:=s 12 in let d:=s 13 in let at0:=off O(Succ w)k d in let under:=off O(Succ w)(Succ k)d in
 And(Le k(s 0))(And(Eq(s 6)(Add(s 0)d))(And(at0(s 1)(s 7))(And(under(s 2)(s 8))
 (And(at0(s 3)(s 9))(And(at0(s 4)(s 10))(under(s 5)(s 11))))))).
Definition rule w O Z s:=Imp(offsets w O s)(Imp(mem Z(source s))(mem Z(dest s))).
Definition closed w O Z:=ArithmeticBoundedQuantifierBlocks.alls 14 w(rule(up 14 w)(up 14 O)(up 14 Z)Var).
Definition guard w O:=closed(shift_term w)(shift_term O)(Var 0).
Definition path w O from to:=ArithmeticFusedPathClosure.path(ceiling w)(guard w O)from to.
Lemma vertex_ren n a c t l b f:rn f(vertex n a c t l b)=vertex(rn f n)(rn f a)(rn f c)(rn f t)(rn f l)(rn f b).
Proof. unfold vertex;rewrite ArithmeticCallSyntax.tuple_rename;reflexivity. Qed.
Lemma vertex_sub n a c t l b f:st f(vertex n a c t l b)=vertex(st f n)(st f a)(st f c)(st f t)(st f l)(st f b).
Proof. unfold vertex;rewrite ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Lemma offsets_ren w O s f:rename_formula f(offsets w O s)=offsets(rn f w)(rn f O)(ren f s).
Proof. unfold offsets;cbn[rename_formula];rewrite !ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma offsets_sub w O s f:subst_formula f(offsets w O s)=offsets(st f w)(st f O)(sub f s).
Proof. unfold offsets;cbn[subst_formula];rewrite !ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Lemma rule_ext w O Z s v (e:forall i,i<14->s i=v i):rule w O Z s=rule w O Z v.
Proof. unfold rule,offsets,source,dest;repeat rewrite e by lia;reflexivity. Qed.
Lemma rule_ren w O Z s f:rename_formula f(rule w O Z s)=rule(rn f w)(rn f O)(rn f Z)(ren f s).
Proof. unfold rule,source,dest;cbn[rename_formula];rewrite offsets_ren,!ArithmeticFiniteSetActions.member_rename,!vertex_ren;reflexivity. Qed.
Lemma rule_sub w O Z s f:subst_formula f(rule w O Z s)=rule(st f w)(st f O)(st f Z)(sub f s).
Proof. unfold rule,source,dest;cbn[subst_formula];rewrite offsets_sub,!ArithmeticFiniteSetActions.member_subst,!vertex_sub;reflexivity. Qed.
Lemma closed_ren w O Z f:rename_formula f(closed w O Z)=closed(rn f w)(rn f O)(rn f Z).
Proof. unfold closed;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,rule_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma closed_sub w O Z f:subst_formula f(closed w O Z)=closed(st f w)(st f O)(st f Z).
Proof. unfold closed;rewrite ArithmeticUniversalBlocks.block_subst,rule_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma guard_ren w O f:rename_formula(lift_rename f)(guard w O)=guard(rn f w)(rn f O).
Proof. unfold guard;rewrite closed_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma guard_sub w O f:subst_formula(lift_subst f)(guard w O)=guard(st f w)(st f O).
Proof. unfold guard;rewrite closed_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma guard_inst w O U:inst U(guard w O)=closed w O U.
Proof. unfold guard,inst;rewrite closed_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma path_ren w O x y f:rename_formula f(path w O x y)=path(rn f w)(rn f O)(rn f x)(rn f y).
Proof. unfold path,ceiling;rewrite ArithmeticFusedPathClosure.path_ren,vertex_ren,guard_ren;reflexivity. Qed.
Lemma path_sub w O x y f:subst_formula f(path w O x y)=path(st f w)(st f O)(st f x)(st f y).
Proof. unfold path,ceiling;rewrite ArithmeticFusedPathClosure.path_sub,vertex_sub,guard_sub;reflexivity. Qed.
Lemma small w O x y:bounded(path w O x y).
Proof. apply ArithmeticFusedPathClosure.path_bounded,ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold rule,offsets,off;
 repeat first[apply bounded_imp|apply bounded_and|apply bounded_eq|apply bounded_le|apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma room G w n a c t l b (hn:derives G(Le n w))(ha:derives G(Le a w))(hc:derives G(Le c w))(ht:derives G(Le t w))(hl:derives G(Le l w))(hb:derives G(Le b w)):
 derives G(Le(vertex n a c t l b)(ceiling w)).
Proof. unfold ceiling,vertex;cbn[tuple_term];repeat first[assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Lemma at_set G w O U s (fit:forall i,i<14->derives G(Le(s i)w))(all0:derives G(closed w O U)):derives G(rule w O U s).
Proof. pose proof(ArithmeticUniversalBlocks.assigned 14 G w _ s fit all0)as h;rewrite rule_sub,!ArithmeticLocalAssignments.assign_up in h.
 erewrite rule_ext in h;[exact h|intros;apply ArithmeticLocalAssignments.assign_before;assumption]. Qed.
Theorem extend G w O root s (fit:forall i,i<14->derives G(Le(s i)w))(ed:derives G(offsets w O s))(prior:derives G(path w O root(source s))):
 derives G(path w O root(dest s)).
Proof.
 eapply ArithmeticFusedPathClosure.compose;[exact prior|]. eapply ArithmeticFusedPathClosure.edge;[exact(and_left _ _ _ (and_right _ _ _ prior))|apply room;apply fit;lia|].
 intros J f move U _ cl inside;rewrite guard_ren,guard_inst in cl;unfold source in inside;unfold dest;rewrite vertex_ren in inside|-*.
 pose proof(move _ ed)as step;rewrite offsets_ren in step.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (at_set J(rn f w)(rn f O)U(ren f s)(fun i lt=>move _ (fit i lt))cl)step)inside).
Qed.
End ArithmeticDevelopedClassifierOffsets.
Print Assumptions ArithmeticDevelopedClassifierOffsets.extend.
