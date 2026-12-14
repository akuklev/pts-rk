(** In the algebra-first graph a low-rank indexed motive reads a finite
    set of paths. Rule heads alone specify whether the opcode is Nil.
    The Nil rule in turn specifies that the output is the empty tree. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectAlgebra Require Import Algebra.
Import ListNotations Core CommonCodes Structural FiniteTables.
Local Abbreviation v := NVar.
Definition state : closed_term := Arrow(selector_type 7)(selector_type 2).
Definition path i := NClosed(point 7 i).
Definition probe x i yes no := napps x [path i;yes;no].
Definition start := close(NLam 10 (NClosed(@selector_type 7 0))(NClosed(point 2 1))) eq_refl.
Definition bit x i := probe x i (v 13)(v 14).
(** Paths are empty, L, R, LL, LR, LLR, RR, in this order. *)
Definition branch := close(nlams [(10,NClosed state);(11,NClosed state);(12,NClosed(@selector_type 7 0));
 (13,NSort 1);(14,NSort 1)]
 (napps(v 12)[v 13;bit(v 10)0;bit(v 11)0;bit(v 10)1;bit(v 10)2;bit(v 10)4;bit(v 11)2])) eq_refl.
Definition test := close(NLam 10 (NClosed state)
 (probe(v 10)3 (probe(v 10)5 (NClosed Top)(probe(v 10)6 (NClosed Bottom)(NClosed Top))) (NClosed Top))) eq_refl.
Definition chosen := map NClosed [state;start;branch;test].
Fixpoint image (p:Graph.pat) := match p with
 |lit x=>napps(NClosed(Algebra.quote x))(firstn 3 chosen)
 |Graph.arg i=>v i |node l r=>napps(NClosed branch)[image l;image r] end.
Definition hypothesis p := NApp(NClosed test)(image p).
Definition steps r := map (fun i=>(i,NClosed state))(Run.args r) ++
 List.combine(Run.hypotheses r)(map hypothesis(earlier(schema r))).
Definition law r := close(nlams(steps r)(NClosed top_proof))
 (ltac:(destruct r;reflexivity)).
Definition law_type r := close(npis(steps r)(hypothesis(conclusion(schema r))))
 (ltac:(destruct r;reflexivity)).
Lemma all_methods r : Typed ε (law r)(law_type r).
Proof. destruct r;Retained.check_term. Qed.

Definition nodeN l r := napps(NClosed Algebra.fork_term)[l;r].
Definition data := map (fun i=>(i,Algebra.C))[0;1;2].
Definition denied := NApp(NClosed (Algebra.relation shallow))
 (nodeN(NClosed(Algebra.quote(code Machine.Nil)))(nodeN(v 0)(nodeN(v 1)(v 2)))).
Definition refuter := close(nlams(data++[(3,denied)])
 (napps(v 3)(chosen++map(fun r=>NClosed(law r))ops))) eq_refl.
Definition target := close(npis(data++[(3,denied)])(NClosed Bottom)) eq_refl.
Theorem rejects_any_fork : Typed ε refuter target.
Proof. Retained.check_term. Qed.
Definition wrong := Algebra.row(Algebra.quote(claim Machine.Nil tip (num 1))).
Definition at_empty := app(app(app refuter Algebra.empty)Algebra.empty)Algebra.empty.
Theorem rejects_empty_to_one : Typed ε at_empty (Arrow wrong Bottom).
Proof. Retained.check_term. Qed.
Definition actual_empty := Algebra.actual Machine.Nil tip.
Print Assumptions all_methods.
Print Assumptions rejects_any_fork.
Print Assumptions rejects_empty_to_one.
