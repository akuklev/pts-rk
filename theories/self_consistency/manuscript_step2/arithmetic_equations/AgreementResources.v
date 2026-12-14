(** Resources outside the numerical equation itself. Each certificate node
    installs a head and uses the original syntax requests of that instruction.
    Repeated children and repeated external requests are counted in full. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSerialization StructuralCodes
 ArithmeticTreeCodes ArithmeticCheckerProgram ElementaryArithmeticSyntax NormalizedHornProgramBounds.
From ManuscriptArithmeticEquations Require Import EquationProgram AgreementBounds.
Import ListNotations NativeProofCodes.NativeProofCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.

Definition install_and_requests k := 1 + length (syntax k Var).
Fixpoint step_requests {n} (p:StepCode n) : nat := match p with
| Contract _ _ _ => install_and_requests contract
| PiLeft q _ => install_and_requests (left pi)+step_requests q
| PiRight _ q => install_and_requests (right pi)+step_requests q
| LamLeft q _ => install_and_requests (left lambda)+step_requests q
| LamRight _ q => install_and_requests (right lambda)+step_requests q
| AppLeft q _ => install_and_requests (left app)+step_requests q
| AppRight _ q => install_and_requests (right app)+step_requests q end.
Fixpoint equality_requests {n} (e:EqualityCode n) : nat := match e with
| Refl _ => install_and_requests refl
| Reduce p => install_and_requests reduce+step_requests p
| Symmetry q => install_and_requests sym+equality_requests q
| Transitivity q r => install_and_requests trans+equality_requests q+equality_requests r end.

Local Lemma positive_size c : 0 < code_size c.
Proof. destruct c;cbn [code_size];lia. Qed.
Lemma step_request_size n (p:StepCode n) : step_requests p<=code_size (encode_step p).
Proof.
 induction p;cbn [step_requests install_and_requests syntax length encode_step code_size Nat.add];try lia.
 pose proof (positive_size (encode_term t));lia.
Qed.
Lemma equality_request_size n (e:EqualityCode n) : equality_requests e<=code_size (encode_equality e).
Proof.
 induction e;cbn [equality_requests install_and_requests syntax length encode_equality code_size Nat.add];
 try lia;pose proof (step_request_size _ s);lia.
Qed.
Theorem request_bits :
 (forall n (p:StepCode n),step_requests p<=certificate_bits (encode_step p)) /\
 (forall n (e:EqualityCode n),equality_requests e<=certificate_bits (encode_equality e)).
Proof. split;intros;[eapply Nat.le_trans;[apply step_request_size|apply size_bits]|eapply Nat.le_trans;[apply equality_request_size|apply size_bits]]. Qed.

Local Abbreviation tm := (fun n (s:Term nat n)=>ArithmeticTreeCodes.encode (encode_term s)).
Lemma scope_address D F n (s:Term nat n) :
 n<=D -> code_size (encode_term s)<=F ->
 call Scope [n;tm _ s]<=tree_cap (5+field_level D F).
Proof.
 intros N Sz;set (k:=field_level D F).
 assert (M:n<=tree_cap k) by (eapply Nat.le_trans;[|apply cap_index];unfold k,field_level;lia).
 assert (T:tm _ s<=tree_cap k) by (eapply Nat.le_trans;[apply tree_price|apply cap_mono;unfold k,field_level;lia]).
 unfold call;cbn [tuple];apply pair_cap;[eapply Nat.le_trans;[|apply cap_large];cbn [opcode_number];lia|].
 apply pair_cap;[eapply Nat.le_trans;[exact M|apply cap_mono;lia]|].
 apply pair_cap;[eapply Nat.le_trans;[exact T|apply cap_mono;lia]|lia].
Qed.
Lemma substitution_address D F n (b:Term nat (S n)) (u:Term nat n) :
 code_size (encode_term b)<=F -> code_size (encode_term u)<=F ->
 call Substitute [0;tm _ u;tm _ b;tm _ (subst b u)]<=tree_cap (5+field_level D F).
Proof.
 intros B U.
 pose proof (NormalizedHornProgramBounds.substitution_code n b u (NormalizedHornProgramBounds.magnitude F)
   (NormalizedHornProgramBounds.term_field _ b F B)
   (NormalizedHornProgramBounds.term_field _ u F U)) as Out.
 apply call_cap;[lia| | |].
 all: eapply Nat.le_trans;[apply tree_price|apply cap_mono];unfold field_level,endpoint_space,beta_space;lia.
Qed.
Print Assumptions request_bits.
Print Assumptions scope_address.
Print Assumptions substitution_address.
