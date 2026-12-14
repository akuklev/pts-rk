(** The measured typing component of a source-induction builder at rule 6.
    The two child keys are decoded from the original Children row. *)
From Stdlib Require Import List Lia.
From ManuscriptTraceRegularity Require Trace ApplicationCase.
From ManuscriptFormationOperator Require Application.
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require Assembler LiteralChildren.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticTypedSourceApplicationRules
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticEquality ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation k:=RuleGraph.application.
Local Abbreviation shape:=(RuleGraph.shape k).
Local Abbreviation code:=ManuscriptFormationOperator.Application.code.
Lemma clock G z c C j (eq:derives G(Eq c C))(old:derives G(Trace.property z c j)):
 derives G(Trace.property z C j).
Proof.
 pose(use:=eq_subst G c C (Trace.property(sh z)(Var 0)(sh j))eq).
 unfold inst in use;rewrite !Trace.applied,!instantiate_shift_term in use;exact(use old).
Qed.
Lemma property_ren z c j f:rename_formula f(Trace.property z c j)=Trace.property(rn f z)(rn f c)(rn f j).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,Trace.applied.
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Theorem builder extra G V R c cs f lo out
 (ev:derives G(rename_formula f(Assembler.evidence(RuleGraph.cl k)shape V R c cs)))
 (paid:derives G(Assembler.ticket(length(subgoals shape))2442(Trace.template extra)(rn f V)(rn f R)out(rn f cs)(map(rn f)(subgoals shape))lo)):
 derives G(Trace.property out(rn f c)(rn f(judgment shape))).
Proof.
 pose(a:=fun i=>Var(f i)).
 pose proof(and_left _ _ _ ev)as src. change(derives G(rename_formula f(model V R(Succ V))))in src;rewrite model_rename in src.
 pose proof(and_left _ _ _(and_right _ _ _ ev))as eq.
 change(derives G(Eq(rn f(pair_term(judgment shape)(pair_term(rule_code shape)cs)))(rn f c)))in eq.
 rewrite !ArithmeticCallSyntax.pair_rename in eq.
 pose proof(and_left _ _ _(and_right _ _ _(and_right _ _ _ ev)))as node.
 change(derives G(rename_formula f(fact R(Succ V)Tree[c;judgment shape])))in node;rewrite fact_rename in node.
 pose proof(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ev))))as kids.
 change(derives G(rename_formula f(LiteralChildren.children V R cs(subgoals shape))))in kids;rewrite LiteralChildren.children_ren in kids.
 pose proof(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ev)))))as gd.
 change(derives G(rename_formula f(RuleGraph.guard V R k Var)))in gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 eapply(TagInductionChildren.open_list 2 G (rn f V)(rn f R)(rn f cs)(RuleGraph.kids k a) _ eq_refl src kids).
 intros J g move ps len order trees;rewrite property_ren.
 destruct ps as [|p [|q [|u us]]];try discriminate.
 pose(v:=act g a).
 pose proof(move _ gd)as guard;rewrite CutWalk.values_ren in guard.
 pose proof(move _ eq)as root;cbn [rename_formula]in root;rewrite !ArithmeticCallSyntax.pair_rename in root.
 assert(ec:derives J(Eq(code v p q)(rn g(rn f c)))).
 { eapply transitivity;[|exact root]. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact order]. }
 pose proof(move _ node)as origin;rewrite fact_rename in origin.
 pose proof(move _ src)as old;rewrite model_rename in old.
 pose proof(move _ paid)as credit;rewrite Assembler.ticket_ren in credit.
 apply(clock _ _ _ _ _ ec).
 eapply(ApplicationCase.run J extra _ _ (rn g lo)(rn g out)v p q(rn g(rn f cs))old).
 - eapply two_equal;[exact(symmetry _ _ _ ec)|apply eq_reflexivity|exact origin].
 - exact guard.
 - exact(symmetry _ _ _ order).
 - exact credit.
Qed.
Print Assumptions builder.
