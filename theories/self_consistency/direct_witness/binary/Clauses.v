(** Pair-preserving presentation of the published 81 clauses. The equality
    below checks every field, premise and side condition against the source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ArithmeticCheckerRules.
From DirectBinary Require Import Language.
Import ListNotations.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram Language.
Definition positive_one:=make Positive[atom POne;Succ Zero][][].
Definition positive_even:=make Positive[unary PEven(Var 0);Add(Var 1)(Var 1)]
 [invoke Positive[Var 0;Var 1]][].
Definition positive_odd:=make Positive[unary POdd(Var 0);Succ(Add(Var 1)(Var 1))]
 [invoke Positive[Var 0;Var 1]][].
Definition natural_zero:=make Natural[atom NZero;Zero][][].
Definition natural_positive:=make Natural[Var 0;Var 1][invoke Positive[Var 0;Var 1]][].
Definition scope_sort:=make Scope[Var 0;unary TSort(Var 1)][invoke Natural[Var 1;Var 2]][].
Definition scope_variable:=make Scope[Var 0;unary TVar(Var 1)]
 [invoke Natural[Var 1;Var 2]][LessEq(Succ(Var 2))(Var 0)].
Definition scope_binder tag:=make Scope[Var 0;binary tag(Var 1)(Var 2)]
 [invoke Scope[Var 0;Var 1];invoke Scope[Succ(Var 0);Var 2]][].
Definition scope_application:=make Scope[Var 0;binary TApp(Var 1)(Var 2)]
 [invoke Scope[Var 0;Var 1];invoke Scope[Var 0;Var 2]][].
Definition context_empty:=make Context[Zero;atom GEmpty][][].
Definition context_extend:=make Context[Succ(Var 0);binary GExtend(Var 1)(Var 2)]
 [invoke Context[Var 0;Var 1];invoke Scope[Var 0;Var 2]][].
Definition shift_sort:=make Shift[Var 0;unary TSort(Var 1);unary TSort(Var 1)]
 [invoke Natural[Var 1;Var 2]][].
Definition shift_below:=make Shift[Var 0;unary TVar(Var 1);unary TVar(Var 1)]
 [invoke Natural[Var 1;Var 2]][LessEq(Succ(Var 2))(Var 0)].
Definition shift_above:=make Shift[Var 0;unary TVar(Var 1);unary TVar(Var 3)]
 [invoke Natural[Var 1;Var 2];invoke Natural[Var 3;Succ(Var 2)]][LessEq(Var 0)(Var 2)].
Definition shift_binder tag:=make Shift[Var 0;binary tag(Var 1)(Var 2);binary tag(Var 3)(Var 4)]
 [invoke Shift[Var 0;Var 1;Var 3];invoke Shift[Succ(Var 0);Var 2;Var 4]][].
Definition shift_application:=make Shift[Var 0;binary TApp(Var 1)(Var 2);binary TApp(Var 3)(Var 4)]
 [invoke Shift[Var 0;Var 1;Var 3];invoke Shift[Var 0;Var 2;Var 4]][].
Definition subst_sort:=make Substitute[Var 0;Var 1;unary TSort(Var 2);unary TSort(Var 2)]
 [invoke Code[Var 1];invoke Natural[Var 2;Var 3]][].
Definition subst_below:=make Substitute[Var 0;Var 1;unary TVar(Var 2);unary TVar(Var 2)]
 [invoke Code[Var 1];invoke Natural[Var 2;Var 3]][LessEq(Succ(Var 3))(Var 0)].
Definition subst_selected:=make Substitute[Var 0;Var 1;unary TVar(Var 2);Var 1]
 [invoke Code[Var 1];invoke Natural[Var 2;Var 0]][].
Definition subst_above:=make Substitute[Var 0;Var 1;unary TVar(Var 2);unary TVar(Var 3)]
 [invoke Code[Var 1];invoke Natural[Var 2;Succ(Var 4)];invoke Natural[Var 3;Var 4]]
 [LessEq(Var 0)(Var 4)].
Definition subst_binder tag:=make Substitute[Var 0;Var 1;binary tag(Var 2)(Var 3);binary tag(Var 4)(Var 5)]
 [invoke Shift[Zero;Var 1;Var 6];invoke Substitute[Var 0;Var 1;Var 2;Var 4];
  invoke Substitute[Succ(Var 0);Var 6;Var 3;Var 5]][].
Definition subst_application:=make Substitute[Var 0;Var 1;binary TApp(Var 2)(Var 3);binary TApp(Var 4)(Var 5)]
 [invoke Substitute[Var 0;Var 1;Var 2;Var 4];invoke Substitute[Var 0;Var 1;Var 3;Var 5]][].
Definition lookup_zero:=make Lookup[binary GExtend(Var 0)(Var 1);Zero;Var 2]
 [invoke Code[Var 0];invoke Shift[Zero;Var 1;Var 2]][].
Definition lookup_successor:=make Lookup[binary GExtend(Var 0)(Var 1);Succ(Var 2);Var 4]
 [invoke Code[Var 1];invoke Lookup[Var 0;Var 2;Var 3];invoke Shift[Zero;Var 3;Var 4]][].
Definition maximum_left:=make Maximum[Var 0;Var 1;Var 0][][LessEq(Var 1)(Var 0)].
Definition maximum_right:=make Maximum[Var 0;Var 1;Var 1][][LessEq(Var 0)(Var 1)].
Definition children_nil:=make Children[atom GEmpty;atom GEmpty][][].
Definition children_cons:=make Children[pair_term(Var 0)(Var 1);pair_term(Var 2)(Var 3)]
 [invoke Tree[Var 0;Var 2];invoke Children[Var 1;Var 3]][].
Definition tree_node:=make Tree[pair_term(Var 0)(pair_term(Var 1)(Var 2));Var 0]
 [invoke Rule[Var 1;Var 0;Var 3];invoke Children[Var 2;Var 3]][].
Definition binary_atom tag:=make Binary[atom tag;Add(numeral 64)(Mul(numeral 2)(atom tag));numeral 6][][].
Definition binary_pair:=make Binary[pair_term(Var 0)(Var 1);Var 2;Succ(Add(Var 4)(Var 6))]
 [invoke Binary[Var 0;Var 3;Var 4];invoke Binary[Var 1;Var 5;Var 6]]
 [Equal(Add(Var 2)(Exp(Succ(Var 4))))
  (Add(Succ(Add(Var 3)(Var 3)))(Mul(Exp(Succ(Var 4)))(Var 5)))].
Definition code_bridge:=make Code[Var 0][invoke Binary[Var 0;Var 1;Var 2]][].
Definition proof_query:=make ProofQuery[Var 0]
 [invoke Binary[Var 1;Var 0;Var 3];invoke Tree[Var 1;Var 2]][].
Definition bottom_query:=make BottomQuery[Var 0]
 [invoke Binary[Var 1;Var 0;Var 3];invoke Tree[Var 1;
   tj(nc 0)(atom GEmpty)(Var 2)(binary TPi(unary TSort(nc 0))(unary TVar(nc 0)))]] [].

Definition rule_empty:=make Rule[(pair_term (nc 0) (codes []));(cj(nc 0)(atom GEmpty));(codes [])]
 []
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: a, 6: avalue. *)
Definition rule_extend:=make Rule[(pair_term (nc 1) (codes [(Var 0);(Var 1);(Var 4);(Var 5)]));(cj (Var 3) (binary GExtend (Var 1) (Var 4)));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 5)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Natural[(Var 5);(Var 6)];invoke Natural[(Var 3);(Succ (Var 2))]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: i, 5: ivalue. *)
Definition rule_sort:=make Rule[(pair_term (nc 2) (codes [(Var 0);(Var 1);(Var 4)]));(tj (Var 0) (Var 1) (unary TSort (Var 4)) (unary TSort(nc 0)));(codes [(cj (Var 0) (Var 1))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Natural[(Var 4);(Var 5)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: i, 5: ivalue, 6: lookup. *)
Definition rule_variable:=make Rule[(pair_term (nc 3) (codes [(Var 0);(Var 1);(Var 4)]));(tj (Var 0) (Var 1) (unary TVar (Var 4)) (Var 6));(codes [(cj (Var 0) (Var 1))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Natural[(Var 4);(Var 5)];invoke Lookup[(Var 1);(Var 5);(Var 6)]]
 [LessEq(Succ (Var 5))(Var 2)].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: a, 7: b, 8: avalue, 9: bvalue, 10: maxvalue, 11: maxcode. *)
Definition rule_product:=make Rule[(pair_term (nc 4) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(tj (Var 0) (Var 1) (binary TPi (Var 4) (Var 5)) (unary TSort (Var 11)));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 6)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 7)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Natural[(Var 6);(Var 8)];invoke Natural[(Var 7);(Var 9)];invoke Natural[(Var 3);(Succ (Var 2))];invoke Maximum[(Succ (Var 8));(Var 9);(Var 10)];invoke Natural[(Var 11);(Var 10)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: t, 7: a, 8: b, 9: avalue, 10: bvalue. *)
Definition rule_lambda:=make Rule[(pair_term (nc 5) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8)]));(tj (Var 0) (Var 1) (binary TLam (Var 4) (Var 6)) (binary TPi (Var 4) (Var 5)));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 7)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 8)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (Var 5))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Natural[(Var 7);(Var 9)];invoke Natural[(Var 8);(Var 10)];invoke Natural[(Var 3);(Succ (Var 2))]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: f, 7: u, 8: Bsub. *)
Definition rule_application:=make Rule[(pair_term (nc 6) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(tj (Var 0) (Var 1) (binary TApp (Var 6) (Var 7)) (Var 8));(codes [(tj (Var 0) (Var 1) (Var 6) (binary TPi (Var 4) (Var 5)));(tj (Var 0) (Var 1) (Var 7) (Var 4))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Substitute[Zero;(Var 7);(Var 5);(Var 8)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: A, 6: B, 7: a, 8: avalue. *)
Definition rule_conversion:=make Rule[(pair_term (nc 7) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(tj (Var 0) (Var 1) (Var 4) (Var 6));(codes [(tj (Var 0) (Var 1) (Var 4) (Var 5));(ej (Var 0) (Var 1) (Var 5) (Var 6) (unary TSort (Var 7)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Natural[(Var 7);(Var 8)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: A. *)
Definition rule_reflexivity:=make Rule[(pair_term (nc 8) (codes [(Var 0);(Var 1);(Var 4);(Var 5)]));(ej (Var 0) (Var 1) (Var 4) (Var 4) (Var 5));(codes [(tj (Var 0) (Var 1) (Var 4) (Var 5))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: u, 6: A. *)
Definition rule_symmetry:=make Rule[(pair_term (nc 9) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6)]));(ej (Var 0) (Var 1) (Var 5) (Var 4) (Var 6));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 6))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: u, 6: v, 7: A. *)
Definition rule_transitivity:=make Rule[(pair_term (nc 10) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7)]));(ej (Var 0) (Var 1) (Var 4) (Var 6) (Var 7));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 7));(ej (Var 0) (Var 1) (Var 5) (Var 6) (Var 7))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: t, 7: u, 8: a, 9: b, 10: avalue, 11: bvalue, 12: Bsub, 13: tsub. *)
Definition rule_beta:=make Rule[(pair_term (nc 11) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9)]));(ej (Var 0) (Var 1) (binary TApp (binary TLam (Var 4) (Var 6)) (Var 7)) (Var 13) (Var 12));(codes [(tj (Var 0) (Var 1) (Var 4) (unary TSort (Var 8)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 9)));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (Var 5));(tj (Var 0) (Var 1) (Var 7) (Var 4))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Natural[(Var 8);(Var 10)];invoke Natural[(Var 9);(Var 11)];invoke Natural[(Var 3);(Succ (Var 2))];invoke Substitute[Zero;(Var 7);(Var 5);(Var 12)];invoke Substitute[Zero;(Var 7);(Var 6);(Var 13)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: Ap, 6: B, 7: Bp, 8: a, 9: b, 10: avalue, 11: bvalue, 12: maxvalue, 13: maxcode. *)
Definition rule_product_equality:=make Rule[(pair_term (nc 12) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9)]));(ej (Var 0) (Var 1) (binary TPi (Var 4) (Var 6)) (binary TPi (Var 5) (Var 7)) (unary TSort (Var 13)));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (unary TSort (Var 8)));(ej (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (Var 7) (unary TSort (Var 9)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Scope[(Succ (Var 2));(Var 7)];invoke Natural[(Var 8);(Var 10)];invoke Natural[(Var 9);(Var 11)];invoke Natural[(Var 3);(Succ (Var 2))];invoke Maximum[(Succ (Var 10));(Var 11);(Var 12)];invoke Natural[(Var 13);(Var 12)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: Ap, 6: B, 7: t, 8: tp, 9: a, 10: b, 11: avalue, 12: bvalue. *)
Definition rule_lambda_equality:=make Rule[(pair_term (nc 13) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9);(Var 10)]));(ej (Var 0) (Var 1) (binary TLam (Var 4) (Var 7)) (binary TLam (Var 5) (Var 8)) (binary TPi (Var 4) (Var 6)));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (unary TSort (Var 9)));(ej (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 7) (Var 8) (Var 6));(tj (Var 3) (binary GExtend (Var 1) (Var 4)) (Var 6) (unary TSort (Var 10)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Succ (Var 2));(Var 6)];invoke Scope[(Succ (Var 2));(Var 7)];invoke Scope[(Succ (Var 2));(Var 8)];invoke Natural[(Var 9);(Var 11)];invoke Natural[(Var 10);(Var 12)];invoke Natural[(Var 3);(Succ (Var 2))]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: A, 5: B, 6: f, 7: fp, 8: u, 9: up, 10: Bsub. *)
Definition rule_application_equality:=make Rule[(pair_term (nc 14) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8);(Var 9)]));(ej (Var 0) (Var 1) (binary TApp (Var 6) (Var 8)) (binary TApp (Var 7) (Var 9)) (Var 10));(codes [(ej (Var 0) (Var 1) (Var 6) (Var 7) (binary TPi (Var 4) (Var 5)));(ej (Var 0) (Var 1) (Var 8) (Var 9) (Var 4))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Succ (Var 2));(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Scope[(Var 2);(Var 8)];invoke Scope[(Var 2);(Var 9)];invoke Substitute[Zero;(Var 8);(Var 5);(Var 10)]]
 [].

(** 0: ncode, 1: G, 2: n, 3: scode, 4: t, 5: u, 6: A, 7: B, 8: a, 9: avalue. *)
Definition rule_equality_conversion:=make Rule[(pair_term (nc 15) (codes [(Var 0);(Var 1);(Var 4);(Var 5);(Var 6);(Var 7);(Var 8)]));(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 7));(codes [(ej (Var 0) (Var 1) (Var 4) (Var 5) (Var 6));(ej (Var 0) (Var 1) (Var 6) (Var 7) (unary TSort (Var 8)))])]
 [invoke Natural[(Var 0);(Var 2)];invoke Context[(Var 2);(Var 1)];invoke Scope[(Var 2);(Var 4)];invoke Scope[(Var 2);(Var 5)];invoke Scope[(Var 2);(Var 6)];invoke Scope[(Var 2);(Var 7)];invoke Natural[(Var 8);(Var 9)]]
 [].
Definition rules:=[rule_empty;rule_extend;rule_sort;rule_variable;rule_product;rule_lambda;rule_application;rule_conversion;rule_reflexivity;rule_symmetry;rule_transitivity;rule_beta;rule_product_equality;rule_lambda_equality;rule_application_equality;rule_equality_conversion].
Definition primitives:=[positive_one;positive_even;positive_odd;natural_zero;natural_positive;scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application;context_empty;context_extend;shift_sort;shift_below;shift_above;shift_binder TPi;shift_binder TLam;shift_application;subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application;lookup_zero;lookup_successor;maximum_left;maximum_right].
Definition all_tags:=[NZero;POne;PEven;POdd;TSort;TVar;TPi;TLam;TApp;SContract;SPiLeft;SPiRight;SLamLeft;SLamRight;SAppLeft;SAppRight;ERefl;EReduce;ESym;ETrans;CSort;CVar;CProduct;CAbstraction;CApplication;CConversion;GEmpty;GExtend;Input].
Definition program:=[tree_node;children_nil;children_cons;binary_pair;code_bridge;proof_query;bottom_query]++map binary_atom all_tags++primitives++rules.

Theorem original : map unpack program = ArithmeticCheckerRules.program.
Proof. reflexivity. Qed.
Print Assumptions original.
