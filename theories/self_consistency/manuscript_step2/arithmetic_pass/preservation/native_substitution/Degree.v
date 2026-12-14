(** The actual degree pass has two affordable output keys from the incoming
    proof key and binder depth, even when processed children create new hits. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Bounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes CertificateSerialization.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptElaborationCost Require Import Weight.
From ManuscriptPricedSubstitution Require Certificate Endpoint InputPrice WrittenSize Window Nesting Pass.

Local Lemma node m l r i j : i<m -> j<m -> l<=Nesting.ceiling i -> r<=Nesting.ceiling j ->
 Pass.charge m l r<=Nesting.ceiling m.
Proof.
 destruct m as [|k];intros small1 small2 left right;[lia|].
 apply Nesting.quadratic;[eapply Nat.le_trans;[exact left|]|eapply Nat.le_trans;[exact right|]];
 apply Nesting.ceiling_mono;lia.
Qed.
Theorem budget n G s T g (p:@judgment n G s T g) : Pass.budget p<=Nesting.ceiling(Certificate.mass p).
Proof.
 induction p;cbn [Pass.budget].
 all: first [apply (node _ _ _ (Certificate.mass p1)(Certificate.mass p2))
             |apply (node _ _ _ (Certificate.mass p) 0)
             |apply (node _ _ _ 0 0)];try assumption;try apply Nat.le_0_l;cbn [Certificate.mass];lia.
Qed.
Theorem machine n G s T g (p:@judgment n G s T g) d z (depth:n<=z) (input:Endpoint.key p<=z) :
 let result:=subject(Pass.processed d p) in
 {q:judgment G result T g & {e:conv s result |
   full result=PassMachine.data(Pass.execution d p) /\
   Certificate.marks q=PassMachine.marks(Pass.execution d p) /\
   Certificate.mass q + cost e <= Nesting.ceiling (Certificate.mass p) /\
   Endpoint.key q<Bounds.tower 27 z /\
   ArithmeticTreeCodes.encode(encode_equality(proj1_sig e))<Bounds.tower 27 z}}.
Proof.
 intro result;destruct(Pass.machine _ _ _ _ _ p d) as [q [e [data [marks written]]]].
 pose proof(budget _ _ _ _ _ p) as bp.
 assert (mp:Certificate.mass p<=z) by (eapply Nat.le_trans;[apply InputPrice.mass_key|exact input]).
 assert (total:Certificate.mass q + cost e<=Nesting.ceiling(Certificate.mass p)) by lia.
 assert (large:Certificate.mass q + cost e<=Nesting.ceiling z).
 { eapply Nat.le_trans;[exact total|apply Nesting.ceiling_mono;exact mp]. }
 destruct(Nesting.slot _ _ _ depth large) as [space both].
 pose proof(Nat.le_trans _ _ _ (Nat.le_add_r (Certificate.mass q) (cost e)) both) as proof_price.
 pose proof(Nat.le_trans _ _ _ (Nat.le_add_l (cost e) (Certificate.mass q)) both) as edge_price.
 exists q,e;split;[exact data|];split;[exact marks|];split;[exact total|];split.
 - exact(Nat.lt_le_trans _ _ _ (WrittenSize.key_size _ _ _ _ _ q _ proof_price) space).
 - exact(Nat.lt_le_trans _ _ _ (Nesting.edge_key _ _ _ e _ edge_price) space).
Defined.
Print Assumptions budget.
Print Assumptions machine.
