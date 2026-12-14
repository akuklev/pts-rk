(** The old higher-order beta method forces a relational fixed point for
    every endomap, even without symmetry, transitivity or eta. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing.
From PTSrk.SelfConsistency Require Import NativeProofCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRCheck.
From DirectWitness Require Import Branch Machine Retained.
Import Core CommonCodes ListNotations.
Local Abbreviation v := NVar.
Definition world := Branch.syntax_fields ++ [(5,Branch.row);(9,Branch.beta_rule);(20,Branch.c);(60,Branch.family)].
Definition self_body := NLam 61 Branch.c(NApp(v 60)(Branch.ap(v 61)(v 61))).
Definition diagonal := Branch.abs(v 20)self_body.
Definition point := Branch.ap diagonal diagonal.
Definition fixrow := Branch.eqn point(NApp(v 60)point).
Definition program := close(nlams world(napps(v 9)[v 20;self_body;diagonal]))eq_refl.
Lemma fixed_point : Typed ε program(close(npis world fixrow)eq_refl).
Proof. Retained.check_term. Qed.
Definition excludes := npis[(61,Branch.c)](nArrow(Branch.eqn(v 61)(NApp(v 60)(v 61)))(NClosed Bottom)).
Definition reject := close(nlams(world++[(62,excludes)])
 (napps(v 62)[point;napps(v 9)[v 20;self_body;diagonal]]))eq_refl.
Lemma excludes_impossible : Typed ε reject(close(npis(world++[(62,excludes)])(NClosed Bottom))eq_refl).
Proof. Retained.check_term. Qed.

(** A genuine scoped source body realizes the offending beta instance
    for the operation that builds one more product. *)
Module N := NativeProofCodes.NativeProofCodes.
Local Abbreviation U := (𝓤 0).
Definition b {n} : Term nat(S n) := Π U (app(var(fsucc fzero))(var(fsucc fzero))).
Definition self {n} : Term nat n := lam U b.
Definition start {n} : Term nat n := app self self.
Definition grow {n} := @N.Contract n U b self.
Lemma step n : N.step_source(@grow n)=start /\ N.step_target(@grow n)=Π U (@start(S n)).
Proof. split; reflexivity. Qed.
Definition erased {n} (x:Term nat n) := @N.Contract n U U x.
Definition hidden : N.EqualityCode 0 :=
 N.Transitivity (N.Symmetry(N.Reduce(erased start)))
 (N.Transitivity(N.Reduce(N.AppRight(lam U U)grow))(N.Reduce(erased(Π U start)))).
Definition certificate := N.ConversionRule (𝓤 1) U U 0 (N.SortRule 1)(N.SortRule 0)hidden.
Theorem accepted_detour : N.equality_check hidden=true /\ N.equality_source hidden=U /\
 N.equality_target hidden=U /\ N.check ε certificate=true.
Proof. repeat split;reflexivity. Qed.
(** A finite observation which strictly increases under this constructor
    and ignores weakening of closed syntax cannot respect that local step. *)
Theorem no_product_height (size:forall n,Term nat n->nat)
 (weak:size 1 start=size 0 start)
 (product:size 1 start<size 0 (Π U start)) :
 size 0 (N.step_source grow)<>size 0(N.step_target grow).
Proof. change(size 0 start<>size 0(Π U start));lia. Qed.
Print Assumptions fixed_point.
Print Assumptions excludes_impossible.
Print Assumptions accepted_detour.
Print Assumptions no_product_height.
