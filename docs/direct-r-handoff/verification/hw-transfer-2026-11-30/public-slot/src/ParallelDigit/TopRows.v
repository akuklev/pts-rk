From SubstitutionBinders Require Import Ops.
From CutTransform Require Projected SubstRules.
From LocalLookup Require LogWidth.
From ParallelDigit Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticGroundClauseConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Local Abbreviation pr:=Projected.member.
Local Abbreviation fact2 W R op xs := (fact R (Succ W) op xs).

Definition transitivity G b0 i R T d D n z x y w A
 (W:=LogWidth.wide b0(Succ i))(md:derives G(model W R(Succ W)))(pt:derives G(Projected.model W R T))
 (paid:Price.fit_fields G b0 i [d;D;n;z;x;y;w;A])
 (r0:derives G(fact R(Succ W) Natural[d;n]))
 (r1:derives G(fact R(Succ W) Context[n;D]))
 (r2:derives G(fact R(Succ W) Scope[n;x]))
 (r3:derives G(fact R(Succ W) Scope[n;y]))
 (r4:derives G(fact R(Succ W) Scope[n;w]))
 (r5:derives G(fact R(Succ W) Scope[n;A]))
 (p0:derives G(pr T(Succ W)(ej d D x y A)))
 (p1:derives G(pr T(Succ W)(ej d D y w A)))
 : derives G(pr T(Succ W)(ej d D x w A)).
Proof.
 eapply(Projected.fire2 G W R T (ej d D x w A) (pair_term (nc 10) (codes [d;D;x;y;w;A])) (ej d D x y A) (ej d D y w A));[exact pt| |exact p0|exact p1].
 eapply(ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_transitivity 75 W R (SubstRules.assign [d;D;n;z;x;y;w;A]));[reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros k hk;eapply transitive;[apply paid|exact(Price.cover G b0 i 48 ltac:(lia))].
 - change(derives G(And(inst (invoke Natural[d;n])(predicate R(Succ W)))(And(inst (invoke Context[n;D])(predicate R(Succ W)))(And(inst (invoke Scope[n;x])(predicate R(Succ W)))(And(inst (invoke Scope[n;y])(predicate R(Succ W)))(And(inst (invoke Scope[n;w])(predicate R(Succ W)))(And(inst (invoke Scope[n;A])(predicate R(Succ W)))(Eq Zero Zero))))))));rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
 - change(derives G(Le(subst_term (SubstRules.assign [d;D;n;z;x;y;w;A])(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_transitivity))W)). apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions transitivity.

Definition variable G b stage R T nc0 D n ns i iv val
 (W:=LogWidth.wide b(Succ stage))(M:derives G (model W R (Succ W))) (P:derives G (Projected.model W R T))
 (paid:Price.fit_fields G b stage [nc0;D;n;ns;i;iv;val])
 (p0:derives G (fact2 W R Natural[nc0;n]))
 (p1:derives G (fact2 W R Context[n;D]))
 (p2:derives G (fact2 W R Natural[i;iv]))
 (p3:derives G (fact2 W R Lookup[D;iv;val]))
 (lt:derives G (Le (Succ iv) n))
 (ih0:derives G (pr T (Succ W) (cj nc0 D)))
 : derives G (pr T (Succ W) (tj nc0 D (unary TVar i) val)).
Proof.
 eapply (Projected.fire1 G W R T (tj nc0 D (unary TVar i) val) (pair_term (nc 3) (codes [nc0;D;i])) (cj nc0 D));[exact P| |exact ih0].
 eapply (ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_variable 68 W R (SubstRules.assign [nc0;D;n;ns;i;iv;val]));[reflexivity|exact M| |apply eq_reflexivity| | |].
 - intros slot hi;eapply transitive;[apply paid|exact(Price.cover G b stage 48 ltac:(lia))].
 - apply and_intro;[exact lt|apply eq_reflexivity].
 - change (derives G (And (inst (invoke Natural[nc0;n]) (predicate R (Succ W))) (And (inst (invoke Context[n;D]) (predicate R (Succ W))) (And (inst (invoke Natural[i;iv]) (predicate R (Succ W))) (And (inst (invoke Lookup[D;iv;val]) (predicate R (Succ W))) (Eq Zero Zero))))));rewrite !predicate_inst;repeat first [assumption|apply and_intro|apply eq_reflexivity].
 - change (derives G (Le (subst_term (SubstRules.assign [nc0;D;n;ns;i;iv;val]) (ArithmeticHornProofs.head ArithmeticCheckerRules.rule_variable)) W)).
   apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions variable.
