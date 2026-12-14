(** Compare two data fields at every algebra they already accept. The
    address generator stays outside this family. An arbitrary generated
    address can subsequently be observed by instantiating its algebra. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Address Agreement.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition observer := (84,nArrow(v 80)(NSort 1)).
Definition read_at s := NApp(v 84)(Algebra.read s).
Definition signature := Algebra.algebra++[observer].
Definition agree s t := npis signature (nArrow(read_at s)(read_at t)).
Definition family := close(nlams Agreement.trees(agree(v 70)(v 71)))eq_refl.
Lemma rank : Typed ε family (Agreement.lands 4).
Proof. Retained.check_term. Qed.
Definition padded := close(nlams Agreement.trees(nArrow Algebra.C(agree(v 70)(v 71))))eq_refl.
Lemma motive_rank : Typed ε padded (Agreement.lands 5).
Proof. Retained.check_term. Qed.
Definition refl := close(nlams([(70,Algebra.C)]++signature++[(85,read_at(v 70))])(v 85))eq_refl.
Lemma reflexive : Typed ε refl(close(npis[(70,Algebra.C)](agree(v 70)(v 70)))eq_refl).
Proof. Retained.check_term. Qed.
(** Specialize the rank-four comparison at the suffix vector already
    used in Address.read. The observation extracts its first column. *)
Definition special := [(10,NSort 0);(11,v 10);(12,nArrow(v 10)(nArrow(v 10)(v 10)))].
Definition transport := nlams (special++[(85,agree(v 70)(v 71));(86,nArrow(v 10)(NSort 1))])
 (napps(v 85)(Address.coordinates(v 0)(v 1)++
 [NLam 88 (Address.vec(v 0))(NApp(v 86)(NApp(v 88)
 (Address.constant_head(napps(NClosed Address.repeated)[v 10;v 0;v 1]))))])).
Definition to_addresses := close(nlams (Agreement.trees++[(90,agree(v 70)(v 71))]++
 Agreement.addr++Agreement.signs)(napps transport[NSort 1;v 4;
 nlams[(6,NSort 1);(7,NSort 1)](v 5);v 90;NLam 91 (NSort 1)(v 91)]))eq_refl.
Definition addresses_type := close(npis Agreement.trees(nArrow(agree(v 70)(v 71))
 (Agreement.all_at(v 70)(v 71))))eq_refl.
Theorem all_addresses : Typed ε to_addresses addresses_type.
Proof. Retained.check_term. Qed.
Print Assumptions rank.
Print Assumptions motive_rank.
Print Assumptions reflexive.
Print Assumptions all_addresses.
