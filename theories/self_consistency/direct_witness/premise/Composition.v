(** Keep an evaluation of a known sequential program split at its actual
    midpoint. The observer chooses a result type and receives both complete
    indexed subproofs. Each can subsequently be used with a fresh motive. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting Typing Ranks Inversions.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectBinary Require Import Classifier.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.

Definition outer := map (fun i=>(i,Run.C)) [0;1;2;4].
Definition inner := [(3,Run.C);(10,relation (v 0)(v 2)(v 3));(11,relation (v 1)(v 3)(v 4))].
Definition branch result := npis inner result.
Definition package := close (nlams outer (npis [(90,NSort 4);(91,branch (v 90))] (v 90))) eq_refl.
Definition packed := napps (NClosed package) (map v [0;1;2;4]).
Definition claimN := pattern (conclusion(schema compose)) v.
Definition forget := close (nlams (outer++[(92,packed)])
 (napps (v 92) [proofN claimN;nlams inner
 (napps (Run.constructor compose) [v 10;v 11])])) eq_refl.
Definition forget_type := close (npis outer (nArrow packed (proofN claimN))) eq_refl.
Theorem forget_typed : Typed ε forget forget_type.
Proof. Retained.check_term. Qed.

Definition store := close (nlams (outer++inner++[(90,NSort 4);(91,branch(v 90))])
 (napps(v 91)[v 3;v 10;v 11])) eq_refl.
Definition store_type := close (npis (outer++inner) packed) eq_refl.
Theorem store_typed : Typed ε store store_type.
Proof. Retained.check_term. Qed.

(* Left and right have exactly the same midpoint. The second consumer
   receives the first consumer's result at a type depending on that point.
   Both functions and the stored pair of proofs remain variables. *)
Definition observers :=
 [(93, nArrow Run.C (NSort 4));(94,NSort 4);
  (95,npis (firstn 2 inner) (NApp(v 93)(v 3)));
  (96,npis [(3,Run.C);(97,NApp(v 93)(v 3));(11,relation(v 1)(v 3)(v 4))] (v 94))].
Definition body := napps (v 96) [v 3;napps(v 95)[v 3;v 10];v 11].
Definition reuse := close (nlams (outer++[(92,packed)]++observers)
 (napps (v 92) [v 94;nlams inner body])) eq_refl.
Definition reuse_type := close (npis (outer++[(92,packed)]++observers) (v 94)) eq_refl.
Theorem reuse_typed : Typed ε reuse reuse_type.
Proof. Retained.check_term. Qed.

Definition stored := napps (NClosed store) (map v [0;1;2;4;3;10;11]).
Definition observed := close (nlams (outer++inner++observers)
 (napps (NClosed reuse) (map v [0;1;2;4] ++ [stored] ++ map v [93;94;95;96]))) eq_refl.
Definition direct := close (nlams (outer++inner++observers) body) eq_refl.
Theorem reuse_computes : observed =ᵝ direct.
Proof. apply (HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.

Definition handler := close (nlams (outer++[(93,nArrow Run.C (NSort 4));(94,NSort 4)])
 (branch (v 94))) eq_refl.
Definition returns k := close (npis (outer++[(93,nArrow Run.C (NSort 4));(94,NSort 4)]) (NSort k)) eq_refl.
Theorem handler_rank : Typed ε handler (returns 5).
Proof. Retained.check_term. Qed.
Theorem handler_cannot_be_low : ~Typed ε handler (returns 1).
Proof.
 intro H;pose proof (uniqueness_of_typing ε _ _ _ handler_rank H) as E.
 do 6 (apply equiv_Π_inversion in E as [_ E]). apply equiv_𝓤_inversion in E;discriminate.
Qed.
Print Assumptions store_typed.
Print Assumptions forget_typed.
Print Assumptions reuse_typed.
Print Assumptions reuse_computes.
Print Assumptions handler_cannot_be_low.
