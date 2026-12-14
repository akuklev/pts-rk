(** Invoke the chosen-site continuation using just the left declaration and the
    original binder's guards. The rule and its physical registers determine
    the old context, its length, the successor numeral and the annotation. *)
From Stdlib Require Import List Lia.
From ManuscriptSingleWeakening Require AtSort Graft.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticSourceModelWitnesses ArithmeticInductionSyntax ArithmeticClauseRenaming.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation env:=(nat->term).
Local Abbreviation price:=Workspace.price.
Definition binder k:=k=RuleGraph.product \/ k=RuleGraph.abstraction \/ k=RuleGraph.product_eq \/ k=RuleGraph.lambda_eq.
Definition before (base a:env)i:=match i with 10=>a 0|11=>a 1|_=>base i end.
Lemma guards G W R k a (ok:binder k)(physical:derives G(RuleGraph.guard W R k a)):
 (derives G(row W R Natural[a 0;a 2])*derives G(row W R Context[a 2;a 1])*
  derives G(row W R Scope[a 2;a 4])*derives G(row W R Natural[a 3;Succ(a 2)]))%type.
Proof.
 destruct k;try solve[exfalso;unfold binder in ok;intuition discriminate];unfold RuleGraph.guard in physical;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_lambda_equality
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in physical;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in physical;cbn [map subst_term]in physical.
 Local Ltac pick p:=first[exact p|exact(and_left _ _ _ p)|let r:=constr:(and_right _ _ _ p)in pick r].
 all:repeat split;pick physical.
Qed.
Theorem use G (base a:env) k dc dg q F labels dh u t' p A l g h B Z
 (b:=before base a)(after:=BinderStep.next b(a 3)(a 4)F dg)
 (x:=AtSort.inputs b(a 2)(a 3)(a 4)dc dg q dh u)
 (is_binder:binder k)(old_guard:derives G(RuleGraph.guard(b 0)(b 1)k a))
 (raw:derives G(model(b 0)(b 1)(Succ(b 0))))(tagger:derives G(SubjectTags.model(Storage.ceiling(b 0))(b 2)))
 (measures:derives G(Depth.model(b 4)(b 5)))(dest:derives G(model(b 6)(b 7)(Succ(b 6))))
 (shift_room:derives G(Le(b 0)(b 6)))(rw:derives G(Le(price(price B))(b 0)))
 (dw:derives G(Le(price(price(price B)))(b 4)))(fit:Workspace.small G x B)
 (cap:derives G(Le(Succ(Succ dh))(b 3)))
 (declaration:derives G(BinderStep.chosen b(a 4)dc q F labels dg dh))
 (old:derives G(BinderStep.chosen b(U u)(nc 0)p A l g h))
 (step:derives G(row(b 0)(b 1)Shift[Zero;U u;t']))
 (consume:forall I f,ArithmeticSourceModelWitnesses.extends G I f->forall a' p' A' l' h',
  derives I(BinderStep.chosen(RoundLogic.mapped(rn f)after)(rn f t')a' p' A' l'(rn f g)h')->
  derives I(row(rn f(b 6))(rn f(b 7))Shift[Zero;rn f A;A'])->derives I(rename_formula f Z)):derives G Z.
Proof.
 destruct(guards G _ _ _ _ is_binder old_guard)as [[[num cx] scope] next].
 pose(result:=AtSort.chosen G b(a 2)(a 3)(a 4)dc dg q F labels dh u t' p A l g h B raw tagger measures dest
 shift_room rw dw fit cap num cx scope next declaration old step).
 assert(m:ArithmeticSourceModelWitnesses.extends G G id)by(intros X proof;rewrite ArithmeticInductionSyntax.rename_identity;exact proof).
 pose proof(m _ (and_left _ _ _ result))as chosen;rewrite BinderStep.chosen_ren in chosen.
 pose proof(m _ (and_right _ _ _ result))as shifted;rewrite fact_rename in shifted.
 rewrite <-(ArithmeticInductionSyntax.rename_identity Z);exact(consume G id m _ _ _ _ _ chosen shifted).
Qed.
Print Assumptions use.
