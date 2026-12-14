(** Recover the root operand's original size from the first physical
    substitution, including at a path of length zero. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticAuxiliaryTypingConstructors ArithmeticFusedSymbolicPathInvariant
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSite ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticDiscreteOrder.
Module ArithmeticFusedBinderRootInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation rn:=rename_term.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Definition current G Q p q s (site:derives G(st Q p q s)):derives G(Le(s 3)(syntax_bound Q)).
Proof.
 apply ArithmeticDiscreteOrder.reflects;apply(field_bound G(syntax_table Q)(Succ(syntax_bound Q))Substitute[s 2;s 3;s 4;s 6]1).
 do 3 eapply and_left;do 3 eapply and_right;exact site.
Qed.
Lemma settle G a b B (one:derives G(Or(Le a B)(Eq b a)))(now:derives G(Le b B)):derives G(Le a B).
Proof. eapply or_elim;[exact one|apply here|eapply left_equality;[apply here|apply under;exact now]]. Qed.
Theorem path_bound G Q p q root E s D (way:derives G(path Q p q(vertex root E)s D))(site:derives G(st Q p q s)):
 derives G(Le(root 3)(syntax_bound Q)).
Proof.
 eapply(settle G(root 3)(s 3)(syntax_bound Q));[|exact(current _ _ _ _ _ site)].
 eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root E s D(Or(Le(Var 18)(Var 19))(Eq(Var 4)(Var 18)))
 (fun i=>match i with 0=>root 3|_=>syntax_bound Q end)).
 - apply bounded_or;constructor.
 - apply or_right,eq_reflexivity.
 - exact way.
 - intros J f z E0 a v m old edge before;apply or_left.
   exact(settle J(rn f(root 3))(z 3)(rn f(syntax_bound Q))before(current _ _ _ _ _ old)).
Qed.
Theorem captured G Q F T A budget v r p q root s D C W (base:ArithmeticFusedPathDeclarationHead.basis G Q F T A budget v r p q root s D C)
 (arg:derives G(Eq(r 2)(root 3)))(size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q W)):derives G(Le(r 2)W).
Proof.
 pose(phys:=ArithmeticFusedPathDeclarationHead.physical base).
 eapply left_equality;[apply symmetry;exact arg|eapply transitive;[exact(path_bound _ _ _ _ _ _ _ _(and_left _ _ _(and_right _ _ _ phys))(and_left _ _ _ phys))|exact(and_left _ _ _ size)]].
Qed.
End ArithmeticFusedBinderRootInput.
Print Assumptions ArithmeticFusedBinderRootInput.captured.
