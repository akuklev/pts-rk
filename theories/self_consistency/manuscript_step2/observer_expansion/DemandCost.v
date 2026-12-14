(** The computed inverse uses the actual original contractum and supplies the
    literal CostProgram rows for both parts and the complete redex. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ArithmeticCheckerSoundness ArithmeticCheckerMeaning
 ArithmeticCheckerCoverageBase ArithmeticCheckerOperations ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticNumeralDeductions.
From PTSrk.FiniteObservations Require Import ObservationChecker FiniteObservations.
From ObserverExpansion Require Import DemandWalk MeasuredQuote OriginalChecked.
Import ListNotations.
Definition full r:=Pair (encode_domain (tokens (entries r))) (Pair (Pair (Atom CAbstraction) (body_proof r)) (proofs (entries r))).
Definition total r q h j:=mass q+(mass(FiniteObservations.arrow (tokens(entries r)) q)+h)+j.
Theorem from_original a n (A:Term nat n) b u y E q d k
 (cut:ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Substitute
 [0;ArithmeticCheckerMeaning.enc(encode_term u);ArithmeticCheckerMeaning.enc(encode_term b);ArithmeticCheckerMeaning.enc y])
 (incoming:check_code a n y E q d=Some k):
 exists r h j,collect b q d=Some r /\
 check a b (fin_match (member (tokens(entries r))) E) q (body_proof r)=Some h /\
 accurate (check a u E) (entries r) j /\ check a (app (lam A b) u) E q (full r)=Some (total r q h j) /\
 certified (tw q (body_proof r) h) /\ certified (dw (tokens(entries r)) (proofs(entries r)) j) /\
 certified (tw q (full r) (total r q h j)) /\ h<=k /\ j<=k /\ total r q h j<=5*k+1 /\ total r q h j<=8*k*k.
Proof.
 pose proof (ArithmeticCheckerSoundness.opcode_sound _ _ cut) as sound.
 destruct sound as [v[b0[z[eu[eb[ey calc]]]]]].
 apply ArithmeticTreeCodes.encode_injective in eu,eb,ey;subst v b0 z.
 rewrite (ArithmeticCheckerOperations.replace_agreement _ _ (substitution_environment(encode_term u))) in calc
 by apply ArithmeticCheckerOperations.replacement_zero.
 change(raw_subst(encode_term b)(encode_term u)=Some y) in calc;rewrite raw_subst_encode in calc;injection calc as <-.
 unfold check_code in incoming;rewrite term_roundtrip in incoming.
 destruct (DemandWalk.computed a n A b u E q d k incoming) as [r[h[j[R[J[H[B[C[F limit]]]]]]]]].
 exists r,h,j;split;[exact R|split;[exact H|split;[exact J|split;[exact F|]]]].
 split;[exact (weight _ _ _ _ _ _ _ H)|split;[exact (args_weight _ (weight a n u E) _ _ _ J)|]].
 split;[exact (weight _ _ _ _ _ _ _ F)|split;[exact B|split;[exact C|split;[exact limit|]]]].
 pose proof (funded_check _ _ _ _ _ _ _ incoming). pose proof (mass_positive q);unfold total;nia.
Qed.
Print Assumptions from_original.
