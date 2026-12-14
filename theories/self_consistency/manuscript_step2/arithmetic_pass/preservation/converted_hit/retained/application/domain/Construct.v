(** Introductions and complete inversion at a symbolic (possibly open)
    physical key. No source checker table is an input to an introduction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptApplicationDomain Require Domain Program.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation node:=TypingProgram.node.
Definition live G M k (v:nat->term):Type:=match k with
 |Program.abstraction=>derives G(Domain.good M(v 5))
 |Program.application=>(derives G(Domain.good M(v 6))*derives G(Domain.good M(v 7)))%type
 |_=>unit end.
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
 eapply ex_elim;[exact(Program.allocate G M)|].
 match goal with |-derives (?A :: ?I) _=>pose(row:=here I A);pose(mv:=ArithmeticSourceModelWitnesses.under_binder G A)end.
 pose(cap:=and_left _ _ _ row);pose(model:=and_right _ _ _ row).
 assert(fee:derives _ (Le(Var 0)(Program.capacity(rn S M))))by (rewrite <-Program.capacity_ren;exact cap).
 apply(write _ S mv (Var 0)fee model).
 destruct kind;try exact tt;cbn [live]in child.
 - pose proof(mv _ child)as ch;rewrite Domain.good_ren in ch;exact(Domain.at_model _ _ _ _ ch fee model).
 - destruct child as [l r]. split;[pose proof(mv _ l)as ch|pose proof(mv _ r)as ch];
   rewrite Domain.good_ren in ch;exact(Domain.at_model _ _ _ _ ch fee model).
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

Lemma application G M ca cb A B s t op arg (fit:derives G(Le(node CApplication[ca;cb;A;B;s;t;op;arg])M))
 (left:derives G(Domain.good M op))(right:derives G(Domain.good M arg)):
 derives G(Domain.good M(node CApplication[ca;cb;A;B;s;t;op;arg])).
Proof. exact(introduce G M Program.application (regs[ca;cb;A;B;s;t;op;arg])fit(left,right)). Qed.
Print Assumptions introduce.
Print Assumptions application.
