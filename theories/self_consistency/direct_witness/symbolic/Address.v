(** Inspect a whole subtree at a symbolic address. The result algebra
    (X, z, h) is supplied before storing the suffix results. Since X is
    small, the vector of all these results fits the actual graph carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra Raise.
From DirectSymbolic Require Import Window.
Import Core CommonCodes ListNotations.
Local Abbreviation v := NVar.
Definition X := v 10.
Definition algebra := [(10,NSort 0);(11,X);(12,nArrow X(nArrow X X))].
Definition columns w := napps w[NSort 1;nArrow X X;nlams[(86,NSort 1);(87,NSort 1)](nArrow X(v 87))].
Definition idx w := nArrow X(columns w).
Definition vec w := nArrow(idx w)X.
Definition constants w := nArrow X(columns w).
Definition repeated := close(nlams ([(10,NSort 0)]++tree_args)(recursor constants
 (nlams[(22,X);(24,X)](v 22)) (nlams[(22,X);(24,X)](NApp(force(v 83))(v 22))) (v 1)))eq_refl.
Definition zeros := close(nlams(algebra++tree_args)(recursor vec
 (NLam 27 (idx(NClosed Run.empty))(napps(v 27)[v 11;v 11]))
 (NLam 27 (idx(Run.nodeN(v 80)(v 81)))(push(v 11)(force(v 83))(v 27))) (v 1)))eq_refl.
Definition algebra_vars := map v [10;11;12].
Definition constant_head c := NLam 24 X (NApp c(v 24)).
Definition smaller c := NLam 22 X(napps c[v 22;v 11]).
Definition suffix w vec := NLam 27(idx w)(NApp vec(NLam 24 X(v 27))).
Definition family_of_step w := nArrow(constants w)(nArrow(vec w)(nArrow(vec w)(vec w))).
Definition step_args w := [(20,constants w);(25,vec w);(26,vec w);(28,idx w)].
Definition base_step :=
 let here:=constant_head(v 20) in let value:=napps(v 12)[NApp(v 25)here;NApp(v 26)here] in
 nlams(step_args(NClosed Run.empty))(napps(v 28)[value;value]).
Definition node_step :=
 let c:=smaller(v 20) in let l:=suffix(v 81)(v 25) in let r:=suffix(v 81)(v 26) in
 let head:=constant_head c in
 let chosen:=napps(v 80)[X;NApp l head;nlams[(90,X);(91,X)](NApp r head)] in
 nlams(step_args(Run.nodeN(v 80)(v 81)))(push chosen(napps(force(v 83))[c;l;r])(v 28)).
Definition fork := close(nlams(algebra++tree_args)(recursor family_of_step base_step node_step(v 1)))eq_refl.
Definition coordinates w g :=
 let args:=algebra_vars++[w;g] in let c:=napps(NClosed repeated)[X;w;g] in
 [vec w;napps(NClosed zeros)args;napps(NClosed fork)(args++[c])].
Definition read := close(nlams(tree_args++[(2,Algebra.C)]++algebra)
 (napps(v 2)(coordinates(v 0)(v 1)++[constant_head(napps(NClosed repeated)[X;v 0;v 1])])))eq_refl.
Definition result := close(npis tree_args(nArrow Algebra.C Run.C))eq_refl.
Theorem ranked : Typed ε read result.
Proof. Retained.check_term. Qed.
Definition raw := close(nlams(tree_args++[(2,Run.C);(3,Shape.gen(v 2))])
 (napps(NClosed read)[v 0;v 1;napps(NClosed Raise.term)[v 2;v 3]]))eq_refl.
Definition raw_type := close(npis(tree_args++[(2,Run.C);(3,Shape.gen(v 2))])Run.C)eq_refl.
Theorem raw_rank : Typed ε raw raw_type.
Proof. Retained.check_term. Qed.
Definition carrier := close(nlams[(10,NSort 0);(0,Run.C)](vec(v 0)))eq_refl.
Lemma fits : Typed ε carrier (Arrow (𝓤 0)(Arrow Run.cell(𝓤 2))).
Proof. Retained.check_term. Qed.
Print Assumptions fits.
Print Assumptions ranked.
Print Assumptions raw_rank.
