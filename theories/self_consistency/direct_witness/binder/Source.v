(** Recover the product, its two grades and both hereditary computations at
    any actual application in a successful original binary certificate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
 ProofBinaryCodec ElementaryArithmeticSyntax NormalizedSourceCoverage NormalizedPacketOperations
 NormalizedSourcePackets NormalizedTypeJudgments PositiveNormalizationReadback
 NormalizationReadbackScripts PositiveNormalizationCertificates NormalizedHereditarySubstitution NormalFormAlgebra.
From DirectWitness Require Import Observation.
Import ListNotations ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax NormalizedSourceCoverage.NormalizedSourceCoverage
 NormalizedPacketOperations.NormalizedPacketOperations NormalizedSourcePackets.NormalizedSourcePackets
 PositiveNormalizationReadback.PositiveNormalizationReadback
 PositiveNormalizationCertificates.PositiveNormalizationCertificates.
Module Aux := NormalizedTypeJudgments.NormalizedTypeJudgments.
Module NF := NormalFormAlgebra.NormalFormAlgebra.
Module Binary := ProofBinaryCodec.ProofBinaryCodec.

Inductive occurs : code -> code -> Prop :=
| here c : occurs c c
| below r cs child c : In child cs -> occurs child c -> occurs (node r cs) c.

Lemma checked_descendant root c : occurs root c -> forall fuel, check_tree fuel root=true ->
 exists k,check_tree k c=true.
Proof.
 induction 1 as [c|r cs ch c member path IH]; intros fuel checked.
 - exists fuel; assumption.
 - destruct fuel as [|fuel]; [discriminate|]. rewrite check_node in checked.
   apply children_spec in checked. apply (IH fuel).
   clear path IH. induction checked; [contradiction|].
   destruct member as [<-|member]; [apply H|auto].
Qed.

Definition query (bottom:bool) := if bottom then Published.A else Published.ProofTrace.
Lemma accepted_source bottom p w : accepts (query bottom) p w=true ->
 exists c, Binary.decode p=Some c /\ check c=true.
Proof.
 intro H. apply exact_eval in H. destruct bottom.
 - assert (B:Check.proof_of_bottom p=true).
   { apply (Published.A_exact (extend p (fun _=>0))); exists w; exact H. }
   unfold Check.proof_of_bottom in B. destruct (Binary.decode p) as [c|]; [|discriminate].
   exists c; split; [reflexivity|]. apply andb_true_iff in B; exact (proj1 B).
 - assert (B:Check.proof_check p=true).
   { apply (Published.proof_trace_exact (extend p (fun _=>0))); exists w; exact H. }
   unfold Check.proof_check in B. destruct (Binary.decode p) as [c|]; [|discriminate].
   exists c; auto.
Qed.

Definition observed {n} (G:Ctx nat n) A B f u :=
 exists D AN BN a b F U V C da db df du,
 inhabited (ContextData G D) /\
 checkN A da=true /\ readN A da=Some AN /\ checkN B db=true /\ readN B db=Some BN /\
 inhabited (Aux.typ D AN (𝓤 a)) /\ inhabited (Aux.typ (D & AN) BN (𝓤 b)) /\
 checkN f df=true /\ readN f df=Some F /\ inhabited (Aux.typ D F (Π AN BN)) /\
 checkN u du=true /\ readN u du=Some U /\ inhabited (Aux.typ D U AN) /\
 NF.apply_nf (S a) n F U=Some V /\ NF.subst_nf a 0 n BN U=Some C /\
 inhabited (Aux.typ D V C).

Lemma children_observed n (G:Ctx nat n) A B f u :
 Source.typ G f (Π A B) -> Source.typ G u A -> observed G A B f u.
Proof.
 intros op arg. pose proof (proj1 (proj2 source_coverage)) as coverage.
 destruct (coverage _ _ _ _ op) as [D [[ctx] [pf]]].
 destruct (align_typing _ _ _ _ _ ctx (coverage _ _ _ _ arg)) as [pu].
 destruct (product_view _ _ _ _ _ pf) as [[AN BN a b da db pfn pa pan pb pbn ca cb ra rb]].
 assert (same:normal_type pu=AN).
 { eapply (proj1 NormalizationReadbackScripts.script_unique); [apply type_readback|exact ra]. }
 pose proof (packet_typing pu) as pun. rewrite same in pun.
 destruct (typed_readback _ _ _ _ pfn) as [F [df [cf [rf [nf [tf]]]]]].
 destruct (typed_readback _ _ _ _ pun) as [U [du [cu [ru [nu [tu]]]]]].
 destruct (NormalizedHereditarySubstitution.normal_application a n D F U AN BN a b
  tf nf tu nu pan pbn (Nat.le_refl a)) as [V [C [spine [codomain tv]]]].
 exists D,AN,BN,a,b,F,U,V,C,da,db,df,du. repeat first [assumption | apply conj | constructor; assumption].
Qed.

Theorem from_trace bottom p w root n (G:Ctx nat n) A B f u ps :
 accepts (query bottom) p w=true -> Binary.decode p=Some root ->
 occurs root (node (RApplication G A B f u) ps) -> observed G A B f u.
Proof.
 intros trace decode path. destruct (accepted_source _ _ _ trace) as [c [ec checked]].
 rewrite decode in ec; injection ec as <-.
 destruct (checked_descendant _ _ path _ checked) as [[|k] H]; [discriminate|].
 rewrite check_node in H; apply children_spec in H.
 inversion H as [|j x js xs [claim1 ok1] rest]; subst.
 inversion rest as [|j y js' xs' [claim2 ok2] tail]; subst.
 apply check_tree_sound in ok1,ok2. rewrite claim1 in ok1; rewrite claim2 in ok2.
 apply raw_encoded in ok1,ok2. destruct ok1 as [op],ok2 as [arg].
 exact (children_observed _ _ _ _ _ _ op arg).
Qed.
Print Assumptions checked_descendant.
Print Assumptions accepted_source.
Print Assumptions from_trace.
