From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Theories Syntax Hilbert HSetSemantics HFiniteMarginSemantics
 EAInterpretation FullNATInterpretation EARelationalSemantics EAAckermannNumerals.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From Pi1Reflection Require StandardPart Ordinary Guard Obstruction Equations.
From CutTransfer Require Transfer.
Import ListNotations.
Unset Implicit Arguments.
Theorem forward (classic:h_classical) phi (ok:pi1_pred_sentenceb phi=true)
 (h:Provable TEA(StandardPart.flat phi)):
 (sigT (fun first:nat => forall b,(first<=b)%nat ->
 sig (fun t:Term nat 0 => @typ nat RankSorts 0 ε t(Transfer.classifier phi 0 b)))).
Proof. exact(Ordinary.zero_margin classic phi ok h). Qed.
Example variable_bound :
 let p:=All(Imp(le(Var 0)(Var 1))(le(Var 0)(Var 2))) in
 (Equations.value(Equations.compile p)(fun _=>0%N)=1%N) /\
 (Equations.value(Equations.compile p)(fun i=>match i with O=>2%N|_=>1%N end)=0%N).
Proof. split;reflexivity. Qed.
Example graphs :
 let env:=fun i=>nth i [2%N;3%N;5%N;6%N;8%N] 0%N in
 Equations.value(Equations.compile(Rel3 0 (Var 0)(Var 1)(Var 2)))env=1%N /\
 Equations.value(Equations.compile(Rel3 1 (Var 0)(Var 1)(Var 3)))env=1%N /\
 Equations.value(Equations.compile(Rel2 2 (Var 1)(Var 4)))env=1%N /\
 Equations.value(Equations.compile(Rel3 1 (Var 0)(Var 1)(Var 2)))env=0%N.
Proof. repeat split;reflexivity. Qed.
Theorem nonstandard_parameter (classic:h_classical) phi m b t
 (ok:pi1_pred_sentenceb phi=true)
 (typed:@typ nat RankSorts 0 ε t(Transfer.classifier phi m b))
 (absent:~Provable TEA(ea_superexp_translation phi)):
 exists M,er_model M /\ exists x,
   (forall k y,eaa_index_value M k y-> ~er_order M x y) /\
   ~Guard.guarded M(fun _=>True)x.
Proof.
 destruct(Obstruction.necessary_counterexample classic phi ok m b (exist _ t typed) absent)
 as [M [hm [_ [n [q [rho [i [_ [_ [_ [_ [_ [_ big]]]]]]]]]]]]].
 exists M;split;[exact hm|exists(rho i);split];[intros;now apply big with (k:=k)|exact(proj2(Guard.outside M classic hm _ big))].
Qed.
Print Assumptions forward.
Print Assumptions graphs.
Print Assumptions variable_bound.
Print Assumptions nonstandard_parameter.
