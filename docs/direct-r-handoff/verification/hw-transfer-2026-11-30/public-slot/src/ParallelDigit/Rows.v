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

Definition sort G b0 i R T d D n z a av
 (W:=LogWidth.wide b0(Succ i))(md:derives G(model W R(Succ W)))(pt:derives G(Projected.model W R T))
 (paid:Price.fit_fields G b0 i [d;D;n;z;a;av])
 (r0:derives G(fact R(Succ W) Natural[d;n]))
 (r1:derives G(fact R(Succ W) Context[n;D]))
 (r2:derives G(fact R(Succ W) Natural[a;av]))
 (p0:derives G(pr T(Succ W)(cj d D)))
 : derives G(pr T(Succ W)(tj d D (unary TSort a) (unary TSort(nc 0)))).
Proof.
 eapply(Projected.fire1 G W R T (tj d D (unary TSort a) (unary TSort(nc 0))) (pair_term (nc 2) (codes [d;D;a])) (cj d D));[exact pt| |exact p0].
 eapply(ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_sort 67 W R (SubstRules.assign [d;D;n;z;a;av]));[reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros k hk;eapply transitive;[apply paid|exact(Price.cover G b0 i 48 ltac:(lia))].
 - change(derives G(And(inst (invoke Natural[d;n])(predicate R(Succ W)))(And(inst (invoke Context[n;D])(predicate R(Succ W)))(And(inst (invoke Natural[a;av])(predicate R(Succ W)))(Eq Zero Zero)))));rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
 - change(derives G(Le(subst_term (SubstRules.assign [d;D;n;z;a;av])(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_sort))W)). apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions sort.

Definition extend G b0 i R T d D n ds A a av
 (W:=LogWidth.wide b0(Succ i))(md:derives G(model W R(Succ W)))(pt:derives G(Projected.model W R T))
 (paid:Price.fit_fields G b0 i [d;D;n;ds;A;a;av])
 (r0:derives G(fact R(Succ W) Natural[d;n]))
 (r1:derives G(fact R(Succ W) Context[n;D]))
 (r2:derives G(fact R(Succ W) Scope[n;A]))
 (r3:derives G(fact R(Succ W) Natural[a;av]))
 (r4:derives G(fact R(Succ W) Natural[ds;(Succ n)]))
 (p0:derives G(pr T(Succ W)(tj d D A (unary TSort a))))
 : derives G(pr T(Succ W)(cj ds (binary GExtend D A))).
Proof.
 eapply(Projected.fire1 G W R T (cj ds (binary GExtend D A)) (pair_term (nc 1) (codes [d;D;A;a])) (tj d D A (unary TSort a)));[exact pt| |exact p0].
 eapply(ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_extend 66 W R (SubstRules.assign [d;D;n;ds;A;a;av]));[reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros k hk;eapply transitive;[apply paid|exact(Price.cover G b0 i 48 ltac:(lia))].
 - change(derives G(And(inst (invoke Natural[d;n])(predicate R(Succ W)))(And(inst (invoke Context[n;D])(predicate R(Succ W)))(And(inst (invoke Scope[n;A])(predicate R(Succ W)))(And(inst (invoke Natural[a;av])(predicate R(Succ W)))(And(inst (invoke Natural[ds;(Succ n)])(predicate R(Succ W)))(Eq Zero Zero)))))));rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
 - change(derives G(Le(subst_term (SubstRules.assign [d;D;n;ds;A;a;av])(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_extend))W)). apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions extend.

Definition conversion G b0 i R T d D n z x A B a av
 (W:=LogWidth.wide b0(Succ i))(md:derives G(model W R(Succ W)))(pt:derives G(Projected.model W R T))
 (paid:Price.fit_fields G b0 i [d;D;n;z;x;A;B;a;av])
 (r0:derives G(fact R(Succ W) Natural[d;n]))
 (r1:derives G(fact R(Succ W) Context[n;D]))
 (r2:derives G(fact R(Succ W) Scope[n;x]))
 (r3:derives G(fact R(Succ W) Scope[n;A]))
 (r4:derives G(fact R(Succ W) Scope[n;B]))
 (r5:derives G(fact R(Succ W) Natural[a;av]))
 (p0:derives G(pr T(Succ W)(tj d D x A)))
 (p1:derives G(pr T(Succ W)(ej d D A B (unary TSort a))))
 : derives G(pr T(Succ W)(tj d D x B)).
Proof.
 eapply(Projected.fire2 G W R T (tj d D x B) (pair_term (nc 7) (codes [d;D;x;A;B;a])) (tj d D x A) (ej d D A B (unary TSort a)));[exact pt| |exact p0|exact p1].
 eapply(ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_conversion 72 W R (SubstRules.assign [d;D;n;z;x;A;B;a;av]));[reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros k hk;eapply transitive;[apply paid|exact(Price.cover G b0 i 48 ltac:(lia))].
 - change(derives G(And(inst (invoke Natural[d;n])(predicate R(Succ W)))(And(inst (invoke Context[n;D])(predicate R(Succ W)))(And(inst (invoke Scope[n;x])(predicate R(Succ W)))(And(inst (invoke Scope[n;A])(predicate R(Succ W)))(And(inst (invoke Scope[n;B])(predicate R(Succ W)))(And(inst (invoke Natural[a;av])(predicate R(Succ W)))(Eq Zero Zero))))))));rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
 - change(derives G(Le(subst_term (SubstRules.assign [d;D;n;z;x;A;B;a;av])(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_conversion))W)). apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions conversion.

Definition symmetry G b0 i R T d D n z x y A
 (W:=LogWidth.wide b0(Succ i))(md:derives G(model W R(Succ W)))(pt:derives G(Projected.model W R T))
 (paid:Price.fit_fields G b0 i [d;D;n;z;x;y;A])
 (r0:derives G(fact R(Succ W) Natural[d;n]))
 (r1:derives G(fact R(Succ W) Context[n;D]))
 (r2:derives G(fact R(Succ W) Scope[n;x]))
 (r3:derives G(fact R(Succ W) Scope[n;y]))
 (r4:derives G(fact R(Succ W) Scope[n;A]))
 (p0:derives G(pr T(Succ W)(ej d D x y A)))
 : derives G(pr T(Succ W)(ej d D y x A)).
Proof.
 eapply(Projected.fire1 G W R T (ej d D y x A) (pair_term (nc 9) (codes [d;D;x;y;A])) (ej d D x y A));[exact pt| |exact p0].
 eapply(ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_symmetry 74 W R (SubstRules.assign [d;D;n;z;x;y;A]));[reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros k hk;eapply transitive;[apply paid|exact(Price.cover G b0 i 48 ltac:(lia))].
 - change(derives G(And(inst (invoke Natural[d;n])(predicate R(Succ W)))(And(inst (invoke Context[n;D])(predicate R(Succ W)))(And(inst (invoke Scope[n;x])(predicate R(Succ W)))(And(inst (invoke Scope[n;y])(predicate R(Succ W)))(And(inst (invoke Scope[n;A])(predicate R(Succ W)))(Eq Zero Zero)))))));rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
 - change(derives G(Le(subst_term (SubstRules.assign [d;D;n;z;x;y;A])(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_symmetry))W)). apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions symmetry.

Definition beta G b0 i R T d D n ds A B t u a b av bv Bs ts
 (W:=LogWidth.wide b0(Succ i))(md:derives G(model W R(Succ W)))(pt:derives G(Projected.model W R T))
 (paid:Price.fit_fields G b0 i [d;D;n;ds;A;B;t;u;a;b;av;bv;Bs;ts])
 (r0:derives G(fact R(Succ W) Natural[d;n]))
 (r1:derives G(fact R(Succ W) Context[n;D]))
 (r2:derives G(fact R(Succ W) Scope[n;A]))
 (r3:derives G(fact R(Succ W) Scope[(Succ n);B]))
 (r4:derives G(fact R(Succ W) Scope[(Succ n);t]))
 (r5:derives G(fact R(Succ W) Scope[n;u]))
 (r6:derives G(fact R(Succ W) Natural[a;av]))
 (r7:derives G(fact R(Succ W) Natural[b;bv]))
 (r8:derives G(fact R(Succ W) Natural[ds;(Succ n)]))
 (r9:derives G(fact R(Succ W) Substitute[Zero;u;B;Bs]))
 (r10:derives G(fact R(Succ W) Substitute[Zero;u;t;ts]))
 (p0:derives G(pr T(Succ W)(tj d D A (unary TSort a))))
 (p1:derives G(pr T(Succ W)(tj ds (binary GExtend D A) B (unary TSort b))))
 (p2:derives G(pr T(Succ W)(tj ds (binary GExtend D A) t B)))
 (p3:derives G(pr T(Succ W)(tj d D u A)))
 : derives G(pr T(Succ W)(ej d D (binary TApp (binary TLam A t) u) ts Bs)).
Proof.
 eapply(Projected.fire4 G W R T (ej d D (binary TApp (binary TLam A t) u) ts Bs) (pair_term (nc 11) (codes [d;D;A;B;t;u;a;b])) (tj d D A (unary TSort a)) (tj ds (binary GExtend D A) B (unary TSort b)) (tj ds (binary GExtend D A) t B) (tj d D u A));[exact pt| |exact p0|exact p1|exact p2|exact p3].
 eapply(ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_beta 76 W R (SubstRules.assign [d;D;n;ds;A;B;t;u;a;b;av;bv;Bs;ts]));[reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros k hk;eapply transitive;[apply paid|exact(Price.cover G b0 i 48 ltac:(lia))].
 - change(derives G(And(inst (invoke Natural[d;n])(predicate R(Succ W)))(And(inst (invoke Context[n;D])(predicate R(Succ W)))(And(inst (invoke Scope[n;A])(predicate R(Succ W)))(And(inst (invoke Scope[(Succ n);B])(predicate R(Succ W)))(And(inst (invoke Scope[(Succ n);t])(predicate R(Succ W)))(And(inst (invoke Scope[n;u])(predicate R(Succ W)))(And(inst (invoke Natural[a;av])(predicate R(Succ W)))(And(inst (invoke Natural[b;bv])(predicate R(Succ W)))(And(inst (invoke Natural[ds;(Succ n)])(predicate R(Succ W)))(And(inst (invoke Substitute[Zero;u;B;Bs])(predicate R(Succ W)))(And(inst (invoke Substitute[Zero;u;t;ts])(predicate R(Succ W)))(Eq Zero Zero)))))))))))));rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
 - change(derives G(Le(subst_term (SubstRules.assign [d;D;n;ds;A;B;t;u;a;b;av;bv;Bs;ts])(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_beta))W)). apply Price.head;[cbn[ArithmeticCheckerRules.rules In];tauto|exact paid].
Qed.
Print Assumptions beta.
