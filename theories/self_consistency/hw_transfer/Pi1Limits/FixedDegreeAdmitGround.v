From Stdlib Require Import Logic.ConstructiveEpsilon.
From Interpretation_of_R Require Import DirectRKernel.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFunctionalAxioms.
From Pi1Limits Require Import FixedDegreeAdmitNative FixedDegreeAdmitSpecialize FixedDegreeEmitGround FixedDegreeQuoteCompiler FixedDegreeQuoteCodec.
Import StructuralCodes.
Definition trial B n:option(sigT(fun F=>FixedDegreeAdmitNative.port F B)):=
 w<-ProofBinaryCodec.ProofBinaryCodec.decode n;;
 match w with Pair f i=>f<-FixedDegreeQuoteCodec.read f 0;;i<-decode_nat i;;
 z<-FixedDegreeAdmitNative.trial (OriginalEndpoint.forget f) B i;;Some(existT _ _ z)
 | _=>None end.
Lemma possible B(p:Core.Realizes(FixedDegreeAdmitNative.all_type B)):exists i,found(trial B i).
Proof.
 destruct p as [F native].
 destruct(FixedDegreeAdmitNative.total _ _ native)as [i [z eq]].
 exists(ProofBinaryCodec.ProofBinaryCodec.encode(Pair(FixedDegreeQuoteCodec.write(FixedDegreeAdmitNative.op _ _ z))(encode_nat i))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind].
 rewrite FixedDegreeQuoteCodec.roundtrip,nat_roundtrip;cbn [bind];rewrite(FixedDegreeAdmitNative.original_op _ _ z),eq.
 eexists;reflexivity.
Qed.
Definition law B(p:Core.Realizes(FixedDegreeAdmitNative.all_type B)):=
 let i:=constructive_indefinite_ground_description_nat _ (fun n=>found_dec(trial B n))(possible B p) in
 value_of(trial B(proj1_sig i))(proj2_sig i).
Definition instance B(p:Core.Realizes(FixedDegreeAdmitNative.all_type B)):=
 let port:=projT2(law B p) in FixedDegreeAdmitSpecialize.source
 (FixedDegreeAdmitNative.arithmetic _ _ port)(FixedDegreeAdmitNative.grade _ _ port)(FixedDegreeAdmitNative.body _ _ port)(FixedDegreeAdmitNative.op _ _ port)(FixedDegreeAdmitNative.typing _ _ port).
Definition bounded k:=instance (body_at(body_at(Codes.R4 k)))(FunctionalAxioms.R4_realized k).
Definition comparable k:=instance (body_at(body_at(Codes.R5 k)))(FunctionalAxioms.R5_realized k).
Print Assumptions bounded.
Print Assumptions comparable.
