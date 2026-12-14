(** A single native reconstruction identifies the accepted original bit string,
    the compressed subject and pass labels, and a written six-rule certificate.
    Bounds include the auxiliary typing grade as well as both active degrees. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes ExplicitSourceRanks
 ExplicitCompressedCompiler ExplicitSourceCompression ExplicitBinaryProofs ProofBinaryCodec CertificateRankBounds ArithmeticTreeCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular Coherence Elaboration SourcePass.
From ManuscriptArithmeticTyping Require SixCode TypingProgram.
Import ListNotations.

Definition leaf {n} (s:expr n):Prop:=match s with abstraction _ _|application _ _=>False|_=>True end.
Lemma leaf_grade n D s T g (J:@judgment n D s T g):
 forall k,(forall i,ScopedEvaluation.grade D i<=k)->leaf s->g<=k.
Proof. induction J;intros k env l;cbn[leaf] in l;try contradiction;try lia;auto. Qed.

Theorem marked_grade n (s:marked n): forall D T g k,
 (forall i,ScopedEvaluation.grade D i<=k)->typed D s T g->
 g<=Nat.max k (Nat.max(head s)(peak s)).
Proof.
 induction s as [n i|n a b A B|n i|n a b A body IH|n f IH u IHu];
 intros D T g k env H.
 1-3:eapply Nat.le_trans;[eapply leaf_grade;[exact H|exact env|exact I]|apply Nat.le_max_l].
 - destruct H as [B [[E _] _]]. cbn[head peak];lia.
 - destruct H as [a[A[B [[F U] E]]]]. specialize (IH _ _ _ _ env F).
   cbn[head peak];unfold rank in IH;lia.
Qed.

Lemma context_cost n G s T (p:@E.typ n G s T):
 ExplicitSourceRanks.context_literals(ctx_of p)<=ExplicitSourceRanks.typing_literals p.
Proof. induction p;cbn[ctx_of ExplicitSourceRanks.typing_literals];unfold CertificateRankBounds.maximum;cbn[fold_right];lia. Qed.

Definition telescope_for n : forall (G:Ctx nat n)(w:E.wf G),
 {D & (faithful G D * (forall i,ScopedEvaluation.grade D i<=ExplicitSourceRanks.context_literals w))%type}.
Proof.
 induction n as [|n IH];intros G w.
 - dependent elimination w. exists empty;split;intros i;inversion i.
 - dependent elimination w as [E.wf_extend G A a F].
   destruct(IH G (ctx_of F))as [D [faithful0 limit]].
   exists(extend D(tag F)a);split;[exact(under_binder _ _ _ _ _ F faithful0)|].
   intro i;dependent elimination i as [fzero|fsucc j];cbn[ScopedEvaluation.grade fin_match ExplicitSourceRanks.context_literals];
   unfold ExplicitSourceRanks.instance_literals,CertificateRankBounds.maximum;cbn[fold_right].
   + lia.
   + specialize(limit j). eapply Nat.le_trans;[exact limit|].
     eapply Nat.le_trans;[exact(context_cost _ _ _ _ F)|apply Nat.le_max_r].
Defined.

Section Input.
Variable p:nat.
Variable c:StructuralCodes.code.
Variable decode:ProofBinaryCodec.decode p=Some c.
Variable accept:ExplicitBinaryProofs.proof_check p=true.
Variable n:nat.
Variable G:Ctx nat n.
Variables t A:Term nat n.
Variable conclusion:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment(ExplicitRuleCodes.TypingJudgment G t A).
Local Definition checked:ExplicitProofChecker.check c=true.
Proof. unfold ExplicitBinaryProofs.proof_check in accept;rewrite decode in accept;exact accept. Qed.
Definition original:=ExplicitCompressedCompiler.accepted_derivation c checked n G t A conclusion.
Definition compressed:=ExplicitSourceCompression.compress_typing original.
Local Abbreviation input_size:=(ProofBinaryCodec.bitlength p).
Local Abbreviation marked_input:=(SourcePass.marked_source compressed).
Local Abbreviation CG:=(SortRenaming.relabel_context (ExplicitCompressedCompiler.source_rho c checked n G t A conclusion) G).
Local Abbreviation CA:=(SortRenaming.relabel (ExplicitCompressedCompiler.source_rho c checked n G t A conclusion) A).

Record linked := evidence {
 telescope:telescope n;
 grade:nat;
 formation:E.typ CG CA (𝓤 grade);
 certificate:judgment telescope (tag compressed)(tag formation) grade;
 root_is_input:ExplicitProofChecker.quote_typing original=c;
 sentinel_length:input_size=S(length(ProofBinaryCodec.binary c));
 grade_within_input:grade<=input_size;
 degree_within_input:Nat.max(head marked_input)(peak marked_input)<=input_size;
 same_subject:subject marked_input=tag compressed;
 written_head:TypingProgram.head_row(SixCode.rule_of certificate)(SixCode.registers certificate)=
  TypingProgram.typing(ArithmeticTreeCodes.numeral n)(SixCode.type_context telescope)(SixCode.grade_context telescope)
   (SixCode.certificate certificate)(SixCode.wire(subject marked_input))(SixCode.wire(tag formation))(ArithmeticTreeCodes.numeral grade)
}.
Theorem from_binary:linked.
Proof.
 pose proof(ProofBinaryCodec.decoded_size p c decode)as size.
 assert (cap:ExplicitSourceRanks.typing_literals compressed<=StructuralCodes.code_size c).
 { unfold compressed,ExplicitSourceCompression.compress_typing.
   eapply(proj1(proj2 ExplicitSourceRanks.compressed_literals));intro r.
   exact(ExplicitCompressedCompiler.original_rank_support c checked n G t A conclusion r). }
 destruct(telescope_for _ _ (ctx_of compressed))as [D [faithful0 types]].
 destruct(regular compressed)as [g F].
 pose(j:=Elaboration.lift_typing _ _ _ _ compressed D faithful0 g F).
 pose proof(SourcePass.marked_typing _ _ _ _ compressed D faithful0 g F)as marked_at.
 pose proof(SourcePass.literal_bound _ _ _ _ compressed)as degrees.
 assert (gr:g<=input_size).
 { pose proof(marked_grade _ marked_input _ _ _ _ types marked_at)as bound.
   pose proof(context_cost _ _ _ _ compressed);lia. }
 refine(evidence D g F j _ _ gr _ (SourcePass.marked_tag _ _ _ _ compressed) _).
 - exact(ExplicitCompressedCompiler.accepted_quote c checked n G t A conclusion).
 - rewrite <-(ProofBinaryCodec.decode_exact _ _ decode);apply ProofBinaryCodec.encoded_bitlength.
 - lia.
 - rewrite SourcePass.marked_tag;exact(SixCode.head_agreement _ _ _ _ _ j).
Defined.
End Input.
Print Assumptions marked_grade.
Print Assumptions from_binary.
