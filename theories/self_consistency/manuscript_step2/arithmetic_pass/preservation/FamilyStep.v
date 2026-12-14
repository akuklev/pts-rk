(** Dependent family action on an arbitrary written contextual step.
    Join the two actual contracta by reversing the first beta, lifting
    the given step under the operand, and taking the second beta. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticQuantifierBlocks.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation price:=Workspace.price.
Local Abbreviation vars xs:=(fun i=>nth i xs Zero).
Local Abbreviation scope R W n s:=(fact R(Succ W) Scope [n;s]).
Local Abbreviation sub0 R W u B x:=(fact R(Succ W) Substitute [Zero;u;B;x]).
Definition beta A B u:=unary SContract(ArithmeticTreeCodes.pair_term A (ArithmeticTreeCodes.pair_term B u)).
Definition under_operand A B e:=binary SAppRight (binary TLam A B) e.
Definition code A B u v e:=binary ETrans (unary ESym(unary EReduce(beta A B u)))
 (binary ETrans (unary EReduce(under_operand A B e)) (unary EReduce(beta A B v))).
Definition budget b:=price(price(price(price b))).
Local Fixpoint bounds G b (xs:list term):Type:=match xs with []=>unit|x::ys=>(derives G(Le x b)*bounds G b ys)%type end.
Local Lemma bounded_slots G b xs:bounds G b xs->Workspace.small G (vars xs) b.
Proof. induction xs as [|x xs ih];intros H [|i];cbn [nth];try apply zero;[exact(fst H)|apply(ih(snd H))]. Qed.
Local Definition enlarge G x b (P:derives G(Le x b)):derives G(Le x(price b)):=
 transitive _ _ _ _ P (ArithmeticTermTowerBounds.increasing 256 G b).
Local Definition decrease G b V (P:derives G(Le(price b)V)):derives G(Le b V):=
 transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b) P.
Local Ltac afford := first [assumption|match goal with |-derives _ (Le _ (price _))=>apply enlarge;afford end].
Local Ltac slots := apply bounded_slots;repeat split;first [afford|exact tt].
Local Ltac rows := first [assumption|apply eq_reflexivity|apply and_intro;rows].
Local Ltac save_row name M b k xs cap :=
 pose proof(EquationStorage.store _ _ _ _ _ b k (vars xs) M ltac:(slots) cap ltac:(rows) ltac:(rows))as name.
Local Ltac read_row r :=
 let h:=fresh "row" in let e:=fresh "proof_bound" in let s:=fresh "source_bound" in let t:=fresh "target_bound" in
 pose proof(fst r)as h;pose proof(EquationStorage.field _ _ _ _ _ _ r 1)as e;
 pose proof(EquationStorage.field _ _ _ _ _ _ r 2)as s;pose proof(EquationStorage.field _ _ _ _ _ _ r 3)as t.

Theorem step G V H W R n A B u v x y e
 (MT:derives G(TypingProgram.model V R(Succ W)H))(MR:derives G(model W R(Succ W)))
 (fit:derives G(Le(budget(Add W e))V))
 (abs_scope:derives G(scope R W n (binary TLam A B)))
 (su:derives G(scope R W n u))(sv:derives G(scope R W n v))
 (bx:derives G(sub0 R W u B x))(by0:derives G(sub0 R W v B y))
 (edge:derives G(fact H(Succ V)Context[n;e;u;v])):
 derives G(fact H(Succ V)Tree[n;code A B u v e;x;y]).
Proof.
 set(b:=Add W e)in *.
 pose proof(ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n A B MR abs_scope)as parts.
 pose proof(and_left _ _ _ parts)as sa;pose proof(and_right _ _ _ parts)as sb.
 pose(wb:=ArithmeticAdditionCancellation.extend_right G W e).
 assert(eb:derives G(Le e b))by(apply ArithmeticDigitBounds.extend_left).
 pose(old:=fun op xs i (h:derives G(fact R(Succ W)op xs))=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i h) wb).
 pose proof(old _ _ 0 sa)as bn;pose proof(old _ _ 1 sa)as ba;pose proof(old _ _ 1 sb)as bb.
 pose proof(old _ _ 1 abs_scope)as bl;pose proof(old _ _ 1 su)as bu;pose proof(old _ _ 1 sv)as bv.
 pose proof(old _ _ 3 bx)as bx';pose proof(old _ _ 3 by0)as by'.
 pose(f3:=decrease G (price(price(price b))) V fit).
 pose(f2:=decrease G (price(price b)) V f3).
 pose(f1:=decrease G (price b) V f2).
 save_row l MT b contract [n;A;B;u;x] f1.
 save_row r MT b contract [n;A;B;v;y] f1.
 save_row a MT b (right app) [n;binary TLam A B;e;u;v] f1.
 read_row l;read_row r;read_row a.
 set(f:=binary TLam A B) in *.
 save_row l' MT (price b) reduce [n;beta A B u;binary TApp f u;x] f2.
 save_row r' MT (price b) reduce [n;beta A B v;binary TApp f v;y] f2.
 save_row a' MT (price b) reduce [n;under_operand A B e;binary TApp f u;binary TApp f v] f2.
 read_row l';read_row r';read_row a'.
 save_row back MT (price(price b)) sym [n;unary EReduce(beta A B u);binary TApp f u;x] f3.
 save_row forth MT (price(price b)) trans [n;unary EReduce(under_operand A B e);unary EReduce(beta A B v);binary TApp f u;binary TApp f v;y] f3.
 read_row back;read_row forth.
 save_row final MT (price(price(price b))) trans
 [n;unary ESym(unary EReduce(beta A B u));binary ETrans(unary EReduce(under_operand A B e))(unary EReduce(beta A B v));x;binary TApp f u;y] fit.
 exact(fst final).
Qed.
Definition sentence:=let V:=Var 11 in let H:=Var 10 in let W:=Var 9 in let R:=Var 8 in let n:=Var 7 in
 let A:=Var 6 in let B:=Var 5 in let u:=Var 4 in let v:=Var 3 in let x:=Var 2 in let y:=Var 1 in let e:=Var 0 in
 ArithmeticQuantifierBlocks.alls 12
 (Imp(TypingProgram.model V R(Succ W)H)(Imp(model W R(Succ W))(Imp(Le(budget(Add W e))V)
 (Imp(scope R W n (binary TLam A B))(Imp(scope R W n u)(Imp(scope R W n v)
 (Imp(sub0 R W u B x)(Imp(sub0 R W v B y)(Imp(fact H(Succ V)Context[n;e;u;v])
 (fact H(Succ V)Tree[n;code A B u v e;x;y])))))))))).
Theorem uniform:derives [] sentence.
Proof. do 12 apply all_intro;do 9 apply imp_intro;eapply step;repeat first [apply here|apply under]. Qed.
Print Assumptions uniform.
