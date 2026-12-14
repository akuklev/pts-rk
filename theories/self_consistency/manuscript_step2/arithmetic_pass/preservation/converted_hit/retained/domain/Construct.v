(** Introductions and complete inversion at a symbolic (possibly open)
    physical key. No source checker table is an input to an introduction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptRetainedDomain Require Domain Program.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation node:=TypingProgram.node.
Definition live G M k (v:nat->term):Type:=match k with
 |Program.abstraction=>derives G(Domain.good M(v 5))|_=>unit end.
Lemma key_ren kind v f:rn f(Program.key kind v)=Program.key kind (fun i=>rn f(v i)).
Proof. unfold Program.key;rewrite LabelViews.code_ren;destruct kind;reflexivity. Qed.
Lemma introduce G M kind v (fit:derives G(Le(Program.key kind v)M))(child:live G M kind v):
 derives G(Domain.good M(Program.key kind v)).
Proof.
 assert(write:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall H,
    derives J(Le H(Program.capacity(rn f M)))->derives J(Program.model(rn f M)H)->
    Program.premise J(rn f M)H kind(fun i=>rn f(v i))->
    derives J(rename_formula f(Domain.good M(Program.key kind v)))).
 { intros J f mv H cap model rec;rewrite Domain.good_ren,key_ren.
   pose proof(mv _ fit) as cost;cbn [rename_formula] in cost;rewrite key_ren in cost.
   apply(Domain.put _ _ _ H cost cap model). exact(Program.install _ _ _ _ _ model cost rec). }
 destruct kind.
 4:exact(Domain.open_good _ _ _ _ child (fun J f mv H bound model rec=>write J f mv H bound model rec)).
 all:eapply ex_elim;[exact(Program.allocate G M)|];apply(write _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));
 [rewrite <-Program.capacity_ren;eapply and_left;apply here|eapply and_right;apply here|exact tt].
Qed.
Definition regs (xs:list term)i:=nth i xs Zero.
Lemma sort G M a:derives G(Le(node CSort[a])M)->derives G(Domain.good M(node CSort[a])).
Proof. intro fit;exact(introduce G M Program.sort_leaf (regs[a]) fit tt). Qed.
Lemma variable G M i:derives G(Le(node CVar[i])M)->derives G(Domain.good M(node CVar[i])).
Proof. intro fit;exact(introduce G M Program.variable_leaf (regs[i]) fit tt). Qed.
Lemma product G M a b A B:derives G(Le(node CProduct[a;b;A;B])M)->derives G(Domain.good M(node CProduct[a;b;A;B])).
Proof. intro fit;exact(introduce G M Program.product_leaf (regs[a;b;A;B]) fit tt). Qed.
Lemma lambda G M a b A s T k (fit:derives G(Le(node CAbstraction[a;b;A;s;T;k])M))
 (child:derives G(Domain.good M k)):derives G(Domain.good M(node CAbstraction[a;b;A;s;T;k])).
Proof. exact(introduce G M Program.abstraction (regs[a;b;A;s;T;k]) fit child). Qed.

(** Complete single unfolding of the domain, including the fields of the
    selected constructor even when the caller supplied no shape for c. *)
Lemma cases G M c Z (ok:derives G(Domain.good M c))
 (use:forall kind J f,ArithmeticSourceModelWitnesses.extends G J f->forall v,
    derives J(Eq(Program.key kind v)(rn f c))->
    live J(rn f M)kind v->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof(Domain.size _ _ _ ok) as cost.
 eapply(Domain.open_good _ _ _ _ ok);intros J f m H cap model row.
 eapply(Program.inspect _ _ _ _ _ model row);intros kind I j v mv eqn rec.
 pose(combined:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticEquality.rename_term_comp in eqn.
 apply(use kind I _ combined v eqn).
 destruct kind;try exact tt. unfold live.
 rewrite <-ArithmeticEquality.rename_term_comp.
 pose proof(mv _ cap)as cap';cbn [rename_formula] in cap';rewrite Program.capacity_ren in cap'.
 pose proof(mv _ model)as model';rewrite Program.model_ren in model'.
 eapply(Domain.put _ _ _ (rn j H));[|exact cap'|exact model'|exact rec].
 rewrite ArithmeticEquality.rename_term_comp.
 eapply ArithmeticOrderDeductions.transitive;[|exact(combined _ cost)].
 eapply ArithmeticOrderDeductions.right_equality;[exact eqn|].
 exact(ArithmeticCallBounds.forget_successor _ _ _
   (GradeInduction.child_code I CAbstraction(Program.fields Program.abstraction v)5 ltac:(cbn;lia))).
Qed.
Print Assumptions introduce.
Print Assumptions cases.
Print Assumptions lambda.
