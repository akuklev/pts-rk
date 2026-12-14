(** Locate the actual signed subtree in a successful binary query. Each
    child consumes exactly one unit of the original raw checker fuel. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
 ExplicitProofReconstruction ProofBinaryCodec.
From DirectWitness Require Import Observation.
From DirectBinder Require Import Source.
From DirectCounted Require Import Readback Control.
Import ListNotations.
Module R := ExplicitRuleCodes.ExplicitRuleCodes.
Module C := ExplicitProofChecker.ExplicitProofChecker.
Module D := ExplicitProofReconstruction.ExplicitProofReconstruction.
Module B := ProofBinaryCodec.ProofBinaryCodec.

Fixpoint field (address:list nat) (root:StructuralCodes.code) : option StructuralCodes.code :=
 match address with
 | []=>Some root
 | i::rest=>match root with Pair _ (Pair _ cs)=>
   match R.decode_list cs with Some children=>
    match nth_error children i with Some child=>field rest child|None=>None end
   |None=>None end
  |_=>None end
 end.
Lemma selected k js ps i child : C.check_children(C.check_tree k) js ps=true ->
 nth_error ps i=Some child -> C.check_tree k child=true.
Proof.
 intros ok;apply C.children_spec in ok;revert i.
 induction ok as [|j p js ps [same yes] more IH];intros [|i] at_i;
 cbn in at_i;try discriminate;[congruence|eauto].
Qed.
Lemma subtree address : forall k c node, C.check_tree k c=true -> field address c=Some node ->
 C.check_tree (k-length address) node=true.
Proof.
 induction address as [|i rest IH];intros k c node good got.
 - cbn in got;injection got as <-;now rewrite Nat.sub_0_r.
 - destruct k as [|k];[discriminate|].
   destruct c as [tag|j [tag|r cs]];try discriminate.
   cbn [C.check_tree] in good;cbn [field] in got.
   destruct(R.decode_instance r)as [rule|];[|discriminate].
   destruct(R.decode_list cs)as [ps|];[|discriminate].
   apply andb_true_iff in good as [_ kids].
   destruct(nth_error ps i)as [child|]eqn:same;[|discriminate].
   exact(IH k child node (selected k _ _ _ _ kids same)got).
Qed.
Definition from_query bottom p w address c node {n} (G:Ctx nat n) l r A
 (accepted:accepts (Source.query bottom) p w=true)
 (decoded:B.decode p=Some c) (located:field address c=Some node)
 (label:C.claim node=R.encode_judgment(R.EqualityJudgment G l r A)) : Readback.span l r.
Proof.
 assert(good:C.check c=true).
 { destruct(Source.accepted_source _ _ _ accepted) as [c' [same ok]];congruence. }
 pose proof(subtree _ _ _ _ good located) as local.
 exact(Readback.source(D.recover_claim _ _ (D.recover_tree _ _ local)label)).
Defined.
Definition route := [0;0;1].
Definition number h j w (accepted:accepts Published.ProofTrace(Control.code h j)w=true) :
 @Readback.span 0 (Π (Binder.domain h) Control.family) (Π (𝓤 0) Control.family).
Proof.
 refine(from_query false (Control.code h j) w route (C.quote_typing(Control.twice h j))
   (C.quote_equality(Control.change h)) ε _ _ (𝓤 1) accepted (B.roundtrip _) _ _).
 - change (field route (C.quote_typing(Control.twice h j))=Some(C.quote_equality(Control.change h))).
   unfold route; cbn [Control.twice Control.once Control.converted C.quote_typing C.node field].
   repeat rewrite R.list_roundtrip;reflexivity.
 - reflexivity.
Defined.
Print Assumptions subtree.
Print Assumptions from_query.
Print Assumptions number.
