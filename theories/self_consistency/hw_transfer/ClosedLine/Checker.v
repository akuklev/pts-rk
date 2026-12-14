(** Compare the object graph with the actual previous claims, including
    failed references. The proof prefix need not end at the referenced line. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Hw Require Syntax Theories Hilbert SyntaxCodec BitAccess ProofCode.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ClosedLine Require Wire Graph Manifest.
Import ListNotations.
Definition offer D slots := witness 3 (V 0) (Graph.manifest D slots).
Lemma bounded D slots : Reflection.bounded(offer D slots).
Proof. apply Reflection.b_ex;[discriminate|apply Graph.bounded]. Qed.
Definition fields D previous i claim (s:nat) :=
 match s with 0=>Manifest.pack D previous |1=>length previous |2=>i
 |4=>Wire.body claim |5=>Wire.code(Wire.reason i)
 |6=>Wire.code(SyntaxCodec.enc_line(Wire.line claim i))|_=>0 end.
Lemma field_le D A i : N.to_nat(BitAccess.field_at D (N.of_nat A)i)<=A.
Proof.
 rewrite BitAccess.field_at_arithmetic,N2Nat.inj_mod,N2Nat.inj_div,Nat2N.id,!Wire.exponent.
 pose proof(Nat.pow_nonzero 2 D ltac:(lia));pose proof(Nat.pow_nonzero 2 (D*i) ltac:(lia)).
 pose proof(Nat.div_mod A (2^(D*i)) ltac:(lia));pose proof(Nat.div_mod (A/2^(D*i)) (2^D) ltac:(lia));nia.
Qed.

Theorem agrees D slots previous i claim (room:length previous<=slots)(paid:Manifest.fits D previous) :
 Validation.holds(fields D previous i claim)(offer D slots) <->
 Hilbert.check_line (Theories.axiom_formula Theories.THFinite) (map Hilbert.claim previous) (Wire.line claim i)=true.
Proof.
unfold offer;rewrite Reflection.ex_eval by discriminate. set(v:=fields D previous i claim).
 change ((exists x, x<=v 0 /\ Validation.holds(set v 3 x)(Graph.manifest D slots)) <->
 match nth_error(map Hilbert.claim previous)i with
 | Some p=>Syntax.formula_eqb(Syntax.All p)claim |None=>false end=true).
 split.
 - intros [x [_ accepted]]. apply (Manifest.at_prefix D slots previous _ room paid eq_refl eq_refl)in accepted.
   destruct accepted as[p [row [_ [eqc _]]]]. change(nth_error (map Hilbert.claim previous) i=Some p)in row.
   change(Wire.body claim=Wire.body(Syntax.All p))in eqc.
   rewrite row;apply Syntax.formula_eqb_eq;exact(eq_sym(Manifest.unique_formula _ _ eqc)).
 - destruct(nth_error(map Hilbert.claim previous)i)as[p|]eqn:row;try discriminate.
   intro same;apply Syntax.formula_eqb_eq in same;subst claim.
   exists(Wire.body p);split.
   + rewrite <-(Manifest.field D previous i p paid row);apply field_le.
   + apply (Manifest.at_prefix D slots previous _ room paid eq_refl eq_refl).
     exists p;repeat split;try reflexivity;exact row.
Qed.
Theorem signed D slots previous i claim (room:length previous<=slots)(paid:Manifest.fits D previous) :
 if Hilbert.check_line (Theories.axiom_formula Theories.THFinite) (map Hilbert.claim previous) (Wire.line claim i)
 then proves (fields D previous i claim)(offer D slots)
 else rejects (fields D previous i claim)(offer D slots).
Proof.
 pose proof(agrees D slots previous i claim room paid)as A.
 destruct(Hilbert.check_line _ _ _)eqn:H.
 - apply(proj1(Reflection.ground _ (bounded D slots)_)),A;reflexivity.
 - apply(proj2(Reflection.ground _ (bounded D slots)_));intros sat;apply A in sat;discriminate.
Qed.

Theorem packet_check T d i claim :
 ProofCode.check_code_for T claim (ProofCode.encode_packet_code
   (ProofCode.Packet T claim (d++[Wire.line claim i]))) =
 (Hilbert.check_lines (Theories.axiom_formula T) [] d &&
  Hilbert.check_line (Theories.axiom_formula T)(map Hilbert.claim d)(Wire.line claim i)).
Proof.
 rewrite ProofCode.check_code_encode. unfold Theories.check_proof,Hilbert.check.
 rewrite Hilbert.check_lines_append,Hilbert.last_claim_snoc.
 cbn [app Hilbert.check_lines Hilbert.claim Wire.line].
 rewrite Syntax.formula_eqb_refl,!andb_true_r;reflexivity.
Qed.
Print Assumptions agrees.
Print Assumptions signed.
Print Assumptions packet_check.
