(** Install the actual fixed R operators at an arbitrary object numeral.
    The second product in the multiplication-zero law is the observation
    premise of the repository's original interpretation of equality. *)
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalAxioms.
From Interpretation_of_R Require Import DirectRKernel.
From PTSrk Require Import -(notations) Context.
From Pi1Limits Require Export FixedDegreeEmitUnary.
From Pi1Limits Require Import FixedDegreeQuoteRanks FixedDegreeQuoteCompiler FixedDegreeQuoteCodec FixedDegreeEmitPort.
Import StructuralCodes.

Definition body_at {n} (T:Term nat n):Term nat(S n):=
 match T with Π _ U=>U|_=>Codes.V0 end.
Definition multiplication_family:=body_at Codes.Law_mul_zeroType.
Definition multiplication:port Codes.Law_mul_zero multiplication_family:=
 FixedDegreeEmitPort.select Codes.Law_mul_zero multiplication_family Foundations.Law_mul_zero_typed.
Definition mul_zero_at:=@FixedDegreeEmitUnary.source _ _ multiplication.
Definition observation_family:Term nat 1:=
 Codes.Arrow(Codes.GAt Codes.V0)(Codes.GAt(Syntax.app(Codes.lift_closed Codes.successor) Codes.V0)).
Definition observation:port Codes.g_succ_proof observation_family:=
 FixedDegreeEmitPort.select Codes.g_succ_proof observation_family Foundations.observed_successor_typed.
Definition observe_at:=@FixedDegreeEmitUnary.source _ _ observation.
Definition admission_family:Term nat 1:=
 Codes.Arrow(Codes.GoodAt Codes.V0)(Codes.GoodAt(Syntax.app(Codes.lift_closed Codes.successor) Codes.V0)).
Definition admission:port Codes.good_succ_proof admission_family:=
 FixedDegreeEmitPort.select Codes.good_succ_proof admission_family Foundations.good_successor_typed.
Definition admit_at:=@FixedDegreeEmitUnary.source _ _ admission.

(** Realizes supplies existence in Prop. Read back the fixed head and its
    six derivation together, before introducing the EA index. *)
Definition trial B n:option(sigT(fun F:Term nat 0=>port F B)):=
 v<-ProofBinaryCodec.ProofBinaryCodec.decode n;;
 match v with Pair f i=>f<-FixedDegreeQuoteCodec.read f 0;;i<-decode_nat i;;
 p<-FixedDegreeEmitPort.trial (OriginalEndpoint.forget f) B i;;Some(existT _ _ p)
 | _=>None end.
Lemma possible B (p:Core.Realizes(Π Codes.Domain B)):exists i,found(trial B i).
Proof.
 destruct p as [F native].
 destruct(FixedDegreeEmitPort.total _ _ native)as [j [P h]].
 exists(ProofBinaryCodec.ProofBinaryCodec.encode(Pair(FixedDegreeQuoteCodec.write(op P))(encode_nat j))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind].
 rewrite FixedDegreeQuoteCodec.roundtrip,nat_roundtrip;cbn [bind].
 rewrite (original_operator _ _ P),h;eexists;reflexivity.
Qed.
Definition law B (p:Core.Realizes(Π Codes.Domain B)) :=
 let i:=ConstructiveEpsilon.constructive_indefinite_ground_description_nat _ (fun n=>found_dec(trial B n))(possible B p) in
 value_of(trial B(proj1_sig i))(proj2_sig i).
Definition bounded k:=law (body_at(Codes.R4 k))(FunctionalAxioms.R4_realized k).
Definition comparable k:=law (body_at(Codes.R5 k))(FunctionalAxioms.R5_realized k).
Definition bounded_at k:=@FixedDegreeEmitUnary.source _ _ (projT2(bounded k)).
Definition comparable_at k:=@FixedDegreeEmitUnary.source _ _ (projT2(comparable k)).
Print Assumptions mul_zero_at.
Print Assumptions observe_at.
Print Assumptions admit_at.
Print Assumptions bounded_at.
Print Assumptions comparable_at.
