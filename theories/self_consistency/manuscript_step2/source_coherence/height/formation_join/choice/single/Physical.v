(** The measured declaration can occupy an actual proof slot. The two
    enclosing pairs pay both new proof levels within the parent horizon. *)
From Stdlib Require Import List.
From ManuscriptSingleWeakening Require AtBinder AtSort.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require RuleStorage SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation price:=Workspace.price.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma credit G j key ps i q c cap (slot:nth_error ps i=Some q)
 (physical:derives G(Eq(pair_term j(pair_term key(codes ps)))c))(paid:derives G(Le c cap)):
 derives G(Le(Succ(Succ q))cap).
Proof.
 pose(bound:=RuleStorage.component ps i G).
 apply(nth_error_nth _ _ Zero)in slot;rewrite slot in bound.
 eapply transitive;[|exact paid]. eapply right_equality;[exact physical|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;apply ArithmeticSuccessorDeductions.successor_monotone;exact bound|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.right_bound|apply ArithmeticPairDeductions.right_bound].
Qed.

Theorem use G (base a:nat->term) k ps c i dc dg q F labels u t' p A l g h B Z
 (b:=AtBinder.before base a)(after:=BinderStep.next b(a 3)(a 4)F dg)
 (x:=AtSort.inputs b(a 2)(a 3)(a 4)dc dg q q u)
 (is_binder:AtBinder.binder k)(old_guard:derives G(RuleGraph.guard(b 0)(b 1)k a))
 (slot:nth_error ps i=Some q)
 (parent:derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)(codes ps)))c))
 (within:derives G(Le c(b 3)))
 (raw:derives G(model(b 0)(b 1)(Succ(b 0))))(tagger:derives G(SubjectTags.model(Storage.ceiling(b 0))(b 2)))
 (measures:derives G(Depth.model(b 4)(b 5)))(dest:derives G(model(b 6)(b 7)(Succ(b 6))))
 (shift_room:derives G(Le(b 0)(b 6)))(rw:derives G(Le(price(price B))(b 0)))
 (dw:derives G(Le(price(b 0))(b 4)))(fit:Workspace.small G x B)
 (declaration:derives G(Faithful.formed(b 0)(b 1)(b 2)(b 10)(b 11)(a 4)dc q F labels dg))
 (old:derives G(BinderStep.chosen b(U u)(nc 0)p A l g h))
 (step:derives G(row(b 0)(b 1)Shift[Zero;U u;t']))
 (consume:forall I f,ArithmeticSourceModelWitnesses.extends G I f->forall a' p' A' l' h',
  derives I(BinderStep.chosen(RoundLogic.mapped(rn f)after)(rn f t')a' p' A' l'(rn f g)h')->
  derives I(row(rn f(b 6))(rn f(b 7))Shift[Zero;rn f A;A'])->derives I(rename_formula f Z)):derives G Z.
Proof.
 pose(cap:=credit G _ _ ps i q c(b 3)slot parent within).
 pose(ht:=Original.from_tree _ _ _ _ _ q _ raw measures dw(and_left _ _ _ declaration)).
 pose(smaller:=ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _ cap)).
 eapply(AtBinder.use G base a k dc dg q F labels q u t' p A l g h B Z is_binder old_guard raw tagger measures dest shift_room rw).
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact rw|exact dw].
 - exact fit.
 - exact cap.
 - exact(and_intro _ _ _ declaration(and_intro _ _ _ ht smaller)).
 - exact old.
 - exact step.
 - exact consume.
Qed.
Print Assumptions use.
