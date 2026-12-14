(** Open order laws as genuine Hilbert deductions in the source theory. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticMaximumFunctionality.
From Hw Require Import Theories Syntax Hilbert TheoryHilbertContext LogicalCertificates TheoryPropositionalSeeds.
From PTSHw Require HWDeduction HWArithmetic.
From EqualityPatterns Require Logic.
Import ListNotations.
Module E := HWArithmetic.Source.
Module ND := HWDeduction.A.
Module L := ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Module O := ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation D := (theory_context_derives TEA).
Definition edge i j := le(Var i)(Var j).

Lemma trans G i j k : D G(edge i j)->D G(edge j k)->D G(edge i k).
Proof.
 intros a b.
 assert(h:ND.derives [] (E.Imp(E.Le(E.Var i)(E.Var j))(E.Imp(E.Le(E.Var j)(E.Var k))(E.Le(E.Var i)(E.Var k))))).
 { apply ND.imp_intro,ND.imp_intro;eapply O.transitive;[apply L.under,L.here|apply L.here]. }
 exact(TC_mp (TC_mp (TC_theorem G (HWDeduction.closed_proof _ h)) a) b).
Qed.

Lemma antisym G i j : D G(edge i j)->D G(edge j i)->D G(Eq(Var i)(Var j)).
Proof.
 intros a b.
 assert(h:ND.derives [] (E.Imp(E.Le(E.Var i)(E.Var j))(E.Imp(E.Le(E.Var j)(E.Var i))(E.Eq(E.Var i)(E.Var j))))).
 { apply ND.imp_intro,ND.imp_intro;eapply ArithmeticMaximumFunctionality.ArithmeticMaximumFunctionality.antisymmetric;
   [apply L.under,L.here|apply L.here]. }
 exact(TC_mp (TC_mp (TC_theorem G (HWDeduction.closed_proof _ h)) a) b).
Qed.

Lemma of_equal G i j : D G(Eq(Var i)(Var j))->D G(edge i j).
Proof.
 intro a.
 assert(h:ND.derives [] (E.Imp(E.Eq(E.Var i)(E.Var j))(E.Le(E.Var i)(E.Var j)))).
 { apply ND.imp_intro;eapply O.right_equality;[apply L.here|apply O.reflexive]. }
 exact(TC_mp (TC_theorem G (HWDeduction.closed_proof _ h)) a).
Qed.

Lemma total G i j : D G (Or(edge i j)(edge j i)).
Proof.
 assert(h:ND.derives [] (E.Or(E.Le(E.Var i)(E.Var j))(E.Le(E.Var j)(E.Var i)))).
 { eapply ND.or_elim;[exact(ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.compare [] (E.Var i)(E.Var j))|apply ND.or_left,L.here|].
   apply ND.or_right;eapply O.transitive;[apply O.successor_right,O.reflexive|apply L.here]. }
 exact(TC_theorem G (HWDeduction.closed_proof _ h)).
Qed.

Lemma inconsistent G i j : D G(Not(edge i j))->D G(Not(edge j i))->D G theory_false.
Proof.
 intros l r. apply (Logic.contra TEA G (edge j i));[|exact r].
 exact(TC_mp (total G i j) l).
Qed.
Print Assumptions trans.
Print Assumptions inconsistent.
