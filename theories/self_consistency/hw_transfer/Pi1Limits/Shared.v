(** Instantiate a pure equality proof with the five arithmetic terms.
    Two object-EA commutativity deductions identify the swapped columns. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAHilbertSubstitution EAInterpretation ArithmeticSemantics
 HFiniteMarginSemantics RelationalInterpretation.
From PTSrk.SelfConsistency Require ArithmeticAdditionOrder ArithmeticMultiplicationLaws.
From PTSHw Require HWDeduction HWArithmetic.
From EqualityPatterns Require Patterns ProofTable.
From FiniteArithmetic Require UniversalOrder.
From OrderReflection Require Matrix.
From Pi1Comparison Require Diagram Reflection.
From Pi1Reflection Require StandardPart.
From CutTransfer Require Ground Transfer.
From Pi1Limits Require Calibrate ReverseGraphs ReverseSamples.
Import ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.

Definition names n (c:ReverseGraphs.column n) := match c with
 | ReverseGraphs.sum swap j=>(if swap then 3 else 0,5+proj1_sig j)
 | ReverseGraphs.product swap j=>(if swap then 4 else 1,5+proj1_sig j)
 | ReverseGraphs.power j=>(2,5+proj1_sig j)
 | ReverseGraphs.equal i j=>(5+proj1_sig i,5+proj1_sig j)
 end.
Section Proof.
Variable n:nat.
Variable cols:nat->ReverseGraphs.column n.
Let fields i:=ReverseGraphs.atom(cols i).
Fixpoint matrix p := match p with
 | Diagram.input i=>let '(l,r):=names n (cols i) in Patterns.atom l r
 | Diagram.denial q=>Patterns.neg(matrix q)
 | Diagram.arrow q r=>Patterns.impl(matrix q)(matrix r)
 end.
Definition obligation p := Patterns.impl (Patterns.atom 0 3)
 (Patterns.impl (Patterns.atom 1 4)(matrix p)).
Lemma scoped_matrix p : Patterns.scope (5+n)(matrix p).
Proof.
 induction p as [i|p ih|p ih q jh];cbn [matrix].
 - destruct(cols i)as [[] [j hj]|[] [j hj]|[j hj]|[i' hi] [j hj]];
   unfold Patterns.scope;cbn [names Patterns.code scoped scoped_term proj1_sig];
   apply andb_true_iff;split;apply Nat.ltb_lt;lia.
 - exact ih.
 - exact(proj2(andb_true_iff _ _) (conj ih jh)).
Qed.

Definition actual i := match i with
 | 0=>add (Var 0)(Var 1) | 1=>mul(Var 0)(Var 1) | 2=>exp2(Var 0)
 | 3=>add (Var 1)(Var 0) | 4=>mul(Var 1)(Var 0)
 | S(S(S(S(S j))))=>Var(2+j) end.
Lemma inst p : subst actual (Patterns.code(matrix p))=StandardPart.flat(Diagram.body fields p).
Proof.
 induction p as [i|p ih|p ih q jh];cbn [matrix Diagram.body].
 - unfold fields;destruct(cols i)as [[] j|[] j|j|i' j];reflexivity.
 - cbn [Patterns.code subst StandardPart.flat];now rewrite ih.
 - cbn [Patterns.code subst StandardPart.flat];now rewrite ih,jh.
Qed.
Definition arithmetic p (yes:Patterns.decide (5+n)(obligation p)=true):
 Provable TEA(StandardPart.flat(Diagram.body fields p)).
Proof.
 assert(sc:Patterns.scope (5+n)(obligation p)).
 { unfold obligation,Patterns.scope;cbn [Patterns.code scoped scoped_term];apply scoped_matrix. }
 pose proof(ProofTable.checked TEA _ _ sc yes) as logical.
 pose proof(ea_provable_substitution logical actual ltac:(intros [|[|[|[|[|j]]]]];reflexivity)) as applied.
 change (Provable TEA(Imp(Eq(actual 0)(actual 3))(Imp(Eq(actual 1)(actual 4))(subst actual(Patterns.code(matrix p)))))) in applied.
 rewrite <-inst. eapply D_MP;[eapply D_MP;[exact applied|]|].
 - exact(HWDeduction.closed_proof _
    (ArithmeticAdditionOrder.ArithmeticAdditionOrder.commutative [] (HWArithmetic.Source.Var 0)(HWArithmetic.Source.Var 1))).
 - exact(HWDeduction.closed_proof _
    (ArithmeticMultiplicationLaws.ArithmeticMultiplicationLaws.commutative [] (HWArithmetic.Source.Var 0)(HWArithmetic.Source.Var 1))).
Defined.
Lemma truth p xs : Patterns.test xs(matrix p) =
 Diagram.eval (fun i=>let '(l,r):=names n(cols i) in nth l xs 0=?nth r xs 0)p.
Proof.
 induction p;cbn [matrix Diagram.eval Patterns.test];[destruct(names n(cols i));reflexivity|now rewrite IHp|now rewrite IHp1,IHp2].
Qed.

Definition assignment xs (x y:nat) (f:nat->nat) := x::y::map(fun j=>f(nth(5+j)xs 0))(seq 0 n).
Lemma position xs x y f j (inside:j<n):
 Ground.assignment(assignment xs x y f)(2+j)=N.of_nat(f(nth(5+j)xs 0)).
Proof. unfold Ground.assignment,assignment;cbn [Nat.add nth];now rewrite Matrix.read_index. Qed.
Lemma row xs x y f (s:f(nth 0 xs 0)=x+y)(prod:f(nth 1 xs 0)=x*y)
 (exp:f(nth 2 xs 0)=2^x)(ab:nth 0 xs 0=nth 3 xs 0)(cd:nth 1 xs 0=nth 4 xs 0)
 (inj:forall a b,f a=f b <-> a=b) c :
 let '(l,r):=names n c in
 (predicate_arithmetic_denote (Ground.assignment(assignment xs x y f))(ReverseGraphs.atom c)
 <-> nth l xs 0 = nth r xs 0).
Proof.
 assert(xx:Ground.assignment(assignment xs x y f)0=N.of_nat x)by reflexivity.
 assert(yy:Ground.assignment(assignment xs x y f)1=N.of_nat y)by reflexivity.
 destruct c as [[] [j hj]|[] [j hj]|[j hj]|[i hi] [j hj]];
 cbn [names ReverseGraphs.atom ReverseGraphs.slot predicate_arithmetic_denote term_denote proj1_sig];
 rewrite ?xx,?yy,!position by assumption.
 all: rewrite <-?Nat2N.inj_add,<-?Nat2N.inj_mul,<-?Nat2N.inj_pow.
 all: try replace (2 ^ N.of_nat x)%N with (N.of_nat(2^x)) by (rewrite Nat2N.inj_pow;reflexivity).
 all: rewrite ?Nat.add_comm with (n:=y),?Nat.mul_comm with (n:=y),<-?s,<-?prod,<-?exp,<-?ab,<-?cd.
 all: split;intro h;[apply inj;apply Nat2N.inj;exact h|apply f_equal;apply inj;exact h].
Qed.
Lemma observation p xs (v:nat->bool) :
 (forall i,predicate_arithmetic_denote (Ground.assignment xs)(fields i) <-> v i=true) ->
 (predicate_arithmetic_denote (Ground.assignment xs)(Diagram.body fields p) <-> Diagram.eval v p=true).
Proof.
 intro h;induction p;cbn [Diagram.body predicate_arithmetic_denote Diagram.eval].
 - apply h.
 - rewrite IHp;destruct(Diagram.eval v p);intuition discriminate.
 - rewrite IHp1,IHp2;destruct(Diagram.eval v p1),(Diagram.eval v p2);intuition discriminate.
Qed.

Theorem stage_decides p m b
 (typed:Transfer.closed_at(Transfer.classifier(ReverseGraphs.sentence n cols p)m b)):
 Patterns.decide (5+n)(obligation p)=true.
Proof.
 apply forallb_forall;intros xs member;unfold obligation;cbn [Patterns.test].
 destruct (Nat.eqb_spec (nth 0 xs 0)(nth 3 xs 0)) as [same|different];[|reflexivity].
 destruct (Nat.eqb_spec (nth 1 xs 0)(nth 4 xs 0)) as [same'|different];[|reflexivity].
 change(Patterns.test xs(matrix p)=true);rewrite truth.
 set(a:=nth 0 xs 0);set(c:=nth 1 xs 0);set(e:=nth 2 xs 0).
 pose proof(Calibrate.realizes a c e) as cal.
 destruct(Calibrate.coordinates a c e)as [x y];destruct cal as (hx & hy & sum & prod & exp & inj).
 set(f:=Calibrate.rename a c e) in *.
 set(v:=fun i=>let '(l,r):=names n(cols i) in nth l xs 0=?nth r xs 0).
 assert(obs:forall i,predicate_arithmetic_denote (Ground.assignment(assignment xs x y f))(fields i) <-> v i=true).
 { intro i;pose proof(row xs x y f sum prod exp same same' inj (cols i))as eq.
     unfold v,fields;destruct(names n(cols i));now rewrite Nat.eqb_eq. }
 apply(proj1(observation p (assignment xs x y f) v obs)).
 apply(ReverseSamples.stage_tuple n cols p m b (assignment xs x y f)).
 - unfold assignment;cbn;rewrite length_map,length_seq;lia.
 - exact hx.
 - exact hy.
 - exact typed.
Qed.

Theorem reverse p m b
 (typed:Transfer.closed_at(Transfer.classifier(ReverseGraphs.sentence n cols p)m b)):
 Provable TEA(StandardPart.flat(ReverseGraphs.sentence n cols p)) /\
 Provable TEA(ea_superexp_translation(ReverseGraphs.sentence n cols p)) /\
 Provable TEA(ea_double_superexp_translation(ReverseGraphs.sentence n cols p)).
Proof.
 pose proof(arithmetic p (stage_decides p m b typed))as base.
 assert (plain:forall k,Provable TEA(StandardPart.flat(hfm_prefix k(Diagram.body fields p)))).
 { intro k;induction k;[exact base|apply D_Gen,IHk]. }
 assert (same:forall dom, translate(ea_arithmetic_interpretation dom)(Diagram.body fields p)
                       =StandardPart.flat(Diagram.body fields p)).
 { clear plain base typed;intro dom;induction p;cbn [Diagram.body translate StandardPart.flat].
   - unfold fields;destruct(cols i)as [[] j|[] j|j|i' j];reflexivity.
   - now rewrite IHp.
   - now rewrite IHp1,IHp2. }
 split;[apply plain|split;apply UniversalOrder.close;[reflexivity|rewrite same;exact base|reflexivity|rewrite same;exact base]].
Qed.
End Proof.
Print Assumptions stage_decides.
Print Assumptions reverse.
Print Assumptions arithmetic.
