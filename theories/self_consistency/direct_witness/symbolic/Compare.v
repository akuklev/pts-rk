(** Compare the two original most-significant-bit-first words. The vector
    contains the comparison with every suffix of the bound, followed by
    a padding entry. Length takes precedence over lexicographic order. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Retained Machine.
From DirectBinder Require Import Shape.
From DirectSymbolic Require Import Window.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition update :=
 let front a b same:=pickbit a (pickbit b same(v 42)) (pickbit b (v 43) same) in
 close(nlams ([(20,Run.C);(21,Run.C);(23,B)]++map(fun i=>(i,NSort 1))[40;41;42;43])
 (napps(v 23)[v 40;v 41;front(v 20)(v 21)(v 42);front(v 20)(v 21)(v 43)])) eq_refl.
Definition update_type := Arrow Run.cell(Arrow Run.cell(Arrow state state)).
Lemma update_rank : Typed ε update update_type.
Proof. Retained.check_term. Qed.
Definition delta_type w := nArrow(repeat_type w)(nArrow Run.C(nArrow(vector w)(vector w))).
Definition delta_args w := [(20,repeat_type w);(21,Run.C);(25,vector w);(28,index w)].
Definition delta :=
 let root:=Run.nodeN(v 80)(v 81) in let small:=narrow(v 20) in
 let vec:=tail(v 81)(v 25) in let prior:=NApp vec(first small) in
 let h:=napps(NClosed update)[v 21;v 80;prior] in
 close(nlams tree_args(recursor delta_type
 (nlams(delta_args(NClosed Run.empty))(napps(v 28)[mark 1;mark 1]))
 (nlams(delta_args root)(push h(napps(force(v 83))[small;v 21;vec])(v 28))) (v 1))) eq_refl.
Lemma delta_rank : Typed ε delta (close(npis tree_args(delta_type(v 0)))eq_refl).
Proof. Retained.check_term. Qed.
Definition arguments := tree_args++[(2,Run.C);(3,Shape.gen(v 2))].
Definition scan :=
 let constant:=napps(NClosed repeats)[v 0;v 1] in let z:=napps(NClosed empty)[v 0;v 1] in
 let step:=napps(NClosed delta)[v 0;v 1;constant;v 80;force(v 83)] in
 close(nlams arguments(recursor(fun _=>vector(v 0))z step(v 3))) eq_refl.
Lemma scan_rank : Typed ε scan (close(npis arguments(vector(v 0)))eq_refl).
Proof. Retained.check_term. Qed.
Definition term := close(nlams arguments
 (napps (NClosed scan)(map v [0;1;2;3]++[first(napps(NClosed repeats)[v 0;v 1]);
 NClosed Top;NClosed Bottom;NClosed Top;NClosed Bottom]))) eq_refl.
Definition result := close(npis arguments(NSort 1))eq_refl.
Theorem ranked : Typed ε term result.
Proof. Retained.check_term. Qed.
Print Assumptions delta_rank.
Print Assumptions ranked.
