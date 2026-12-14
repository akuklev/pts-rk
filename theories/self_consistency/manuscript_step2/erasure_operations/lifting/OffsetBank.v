(** Original scoped offset totality and adjacency. Every count refers to the
    original full and erased operands and the same physical offset table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftZero ArithmeticOffsetShiftTotality
 ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticDomainSyntax ArithmeticHornModelSubstitution
 ArithmeticLeastModelSubstitution ArithmeticTermTowerBounds ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticCallSyntax
 ArithmeticCallArguments ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticNaturalTotality ArithmeticFormulaActions ArithmeticEquality.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptErasureLifting Require Export Donor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition params(e:env):=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters(e 0)(e 3)(e 1)(e 2)(e 4).
Definition coherent(e:env):=ArithmeticOffsetShiftCoherenceSetup.conditions(params e).
Definition cap(e:env):=Add(Add(e 10)(e 5))(e 0).
Definition term_at(side:bool)(e:env):=if side then e 12 else e 13.
Definition off (side:bool)(e:env)d u:=ArithmeticOffsetShiftProgram.fact(e 2)(Succ(e 0))(e 11)d(term_at side e)u.
Definition scoped (side:bool)(e:env):=fact(e 6)(Succ(e 5))Scope[e 10;term_at side e].
Definition basis(e:env):=And(coherent e)(And(model(e 5)(e 6)(Succ(e 5)))(And(Le(ArithmeticOffsetShiftEnvelopes.limit(e 5))(e 0))
 (And(scoped true e)(And(scoped false e)(And(Le(e 11)(e 10))(And(model(e 7)(e 8)(Succ(e 7)))
 (And(TypingProgram.model(e 7)(e 8)(Succ(e 7))(e 9))(And(Le(width(cap e))(e 7))(active(e 7)(e 9)(e 10)(e 12)(e 13)))))))))).
Lemma basis_sub e s:subst_formula s(basis e)=basis(mapped(st s)e).
Proof.
 unfold basis,coherent,ArithmeticOffsetShiftCoherenceSetup.conditions,params;cbn[ArithmeticOffsetShiftCoherenceSetup.offset_bound
 ArithmeticOffsetShiftCoherenceSetup.completion_bound ArithmeticOffsetShiftCoherenceSetup.syntax_table ArithmeticOffsetShiftCoherenceSetup.offset_table
 ArithmeticOffsetShiftCoherenceSetup.completion_table].
 unfold scoped,width,Workspace.price,ceiling,Storage.exponent,ArithmeticInterchangeCarrier.limit,model,TypingProgram.model;
 cbn[subst_formula];rewrite ArithmeticOffsetShiftProgram.model_subst,paired_sub,!ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.original_operator_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 ArithmeticCallSyntax.invoke_subst,ArithmeticOffsetShiftEnvelopes.limit_subst,!fact_subst,ArithmeticTermTowerBounds.iterate_subst;
 cbn[st];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity.
Qed.
Lemma basis_ren e f:rename_formula f(basis e)=basis(mapped(rn f)e).
Proof. change(rename_formula f(basis(mapped(st e)Var))=basis(mapped(rn f)e));rewrite <-basis_sub,ArithmeticFormulaActions.rename_subst_formula,basis_sub;reflexivity. Qed.
Lemma off_sub side e d u s:subst_formula s(off side e d u)=off side(mapped(st s)e)(st s d)(st s u).
Proof. unfold off;rewrite ArithmeticOffsetShiftProgram.fact_subst;destruct side;reflexivity. Qed.
Lemma off_ren side e d u f:rename_formula f(off side e d u)=off side(mapped(rn f)e)(rn f d)(rn f u).
Proof. unfold off;rewrite ArithmeticOffsetShiftProgram.fact_rename;destruct side;reflexivity. Qed.
Definition prior_offset G e side d F (B:derives G(basis e))(small:derives G(Le d(e 5)))
 (use:forall J f,moves G J f -> forall u,derives J(off side(mapped(rn f)e)(rn f d)u)->derives J(rename_formula f F)):derives G F.
Proof.
 assert(C:derives G(coherent e))by frame_field B.
 eapply ex_elim;[refine(ArithmeticOffsetShiftTotality.shift_total G(e 5)(e 6)(e 0)(e 1)(e 2)d(e 10)(e 11)(term_at side e)
 ltac:(frame_field B)(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ C)(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ C)
 ltac:(frame_field B)small ltac:(frame_field B) _);destruct side;frame_field B|].
 destruct side;match goal with |-derives (?A::?J) _=>exact(use _ S (ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_right _ _ _(and_right _ _ _(here J A))))end.
Qed.
Definition adjacent G e side d u v (B:derives G(basis e))(p:derives G(off side e d u))(q:derives G(off side e(Succ d)v)):
 derives G(graph(e 3)(e 4)(e 11)u v):=ArithmeticOffsetShiftCoherence.adjacent G(params e)(e 11)d(term_at side e)u v(and_left _ _ _ B)p q.
Definition field G e side d u(h:derives G(off side e d u)):derives G(Le u(e 0)):=
 ArithmeticOffsetShiftCoherenceSyntax.renamed_field G(params e)(e 11)d(term_at side e)u 3 h.
Definition budget G e d u(h:derives G(Le d(e 5)))(v:derives G(Le u(e 0))):derives G(Le(Add(Add(e 10)d)u)(cap e)):=
 ArithmeticAdditionOrder.monotone _ _ _ _ _ (ArithmeticAdditionOrder.right_monotone _ _ _ _ h)v.
Definition known G U H n m t s y v(N:derives G(Eq n m))(T:derives G(Eq t s))(Y:derives G(Eq y v))
 (a:derives G(active U H n t y)):derives G(active U H m s v):=
 Compact.rename_out G(fun j=>nth j[Zero;Zero;Zero;Zero;Zero;Zero;Zero;U;H]Zero)n m t s y v N T Y a.
Print Assumptions adjacent.
