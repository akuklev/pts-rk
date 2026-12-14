(** The right spine of the bound determines the arity of an index at run
    time. A vector applies an index to its stored entries. Prepending one
    entry and projecting the tail require no decoding of the index. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape.
From DirectPremise Require Import Automaton.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition state := @selector_type 4 0.
Definition B := NClosed state.
Definition arity w := napps w [NSort 2;nArrow B B;nlams[(80,NSort 2);(81,NSort 2)](nArrow B(v 81))].
Definition index w := nArrow B(arity w).
Definition vector w := nArrow(index w) B.
Definition repeat_type w := nArrow B(arity w).
Definition padded (a:named) := nArrow(NClosed Automaton.dummy)a.
Definition delayed f := NLam 88 (NClosed Automaton.dummy) f.
Definition force f := NApp f (NClosed Automaton.unit).
(** 80,81 are the raw children and 82,83 their recursive results. *)
Definition recursor (family:named->named) base body g :=
 let motive:=NLam 89 Run.C(padded(family(v 89))) in
 let step:=nlams[(80,Run.C);(81,Run.C);(82,padded(family(v 80)));(83,padded(family(v 81)))]
           (delayed body) in
 force(napps g[motive;delayed base;step]).
Definition tree_args := [(0,Run.C);(1,Shape.gen(v 0))].
Definition repeats := close(nlams tree_args(recursor repeat_type
 (nlams[(22,B);(24,B)](v 22))
 (nlams[(22,B);(24,B)](NApp(force(v 83))(v 22)))
 (v 1))) eq_refl.
Definition first c := NLam 24 B (NApp c(v 24)).
Definition narrow c := NLam 22 B(napps c[v 22;NClosed(point 4 0)]).
Definition tail w vec := NLam 27 (index w)(NApp vec(NLam 24 B(v 27))).
Definition push h vec idx := NApp vec (NApp idx h).
Definition pickbit b zero one := napps b[NSort 1;zero;nlams[(90,NSort 1);(91,NSort 1)]one].
Definition mark n := NClosed(point 4 n).
Definition empty := close(nlams tree_args(recursor vector
 (NLam 27 (index(NClosed Run.empty))(napps(v 27)[mark 2;mark 2]))
 (NLam 27 (index(Run.nodeN(v 80)(v 81)))(push(mark 0)(force(v 83))(v 27)))
 (v 1))) eq_refl.
Lemma repeat_rank : Typed ε repeats (close(npis tree_args(repeat_type(v 0)))eq_refl).
Proof. Retained.check_term. Qed.
Lemma empty_rank : Typed ε empty (close(npis tree_args(vector(v 0)))eq_refl).
Proof. Retained.check_term. Qed.
Print Assumptions repeat_rank.
Print Assumptions empty_rank.
