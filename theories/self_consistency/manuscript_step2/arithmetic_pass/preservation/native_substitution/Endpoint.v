(** The firing application at its actual degree, with a price depending only
    on the depth and the written keys of the two processed children. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Bounds.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticTreeCodes ElementaryArithmeticSyntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation PassMachine.
From ManuscriptElaborationCost Require Import TaggedPrice.
From ManuscriptArithmeticTyping Require SixCode.
From ManuscriptPricedSubstitution Require Certificate Converted MachineHit Serialization InputPrice WrittenSize Window.

Definition key {n G s T g} (q:@judgment n G s T g) :=
 ArithmeticTreeCodes.encode(Serialization.written q).
Lemma checker_key n G s T g (q:@judgment n G s T g) v :
 ElementaryArithmeticSyntax.term_value v (SixCode.certificate q)=key q.
Proof. rewrite <-Serialization.literal_key;apply ArithmeticCheckerProgram.literal_value. Qed.

Local Lemma lambda_type n G s T g (q:@judgment n G s T g) :
 match s with abstraction _ _ => span T<=Certificate.mass q | _ => True end.
Proof. induction q;try exact I;[cbn [span Certificate.mass];lia|destruct t;try exact I;cbn [Certificate.mass];lia]. Qed.

Theorem contract n G A t a b C D u
 (op:@judgment n G(abstraction A t)(product a b C D)(rank a b))
 (arg:judgment G u C a) z (depth:n<=z) (left:key op<=z) (right:key arg<=z) :
 let hit:=PassMachine.link(rank a b)(full(abstraction A t))(Certificate.marks op)(full u)(Certificate.marks arg) in
 {q:judgment G (single t u) (single D u) b |
   data hit=full(single t u) /\ PassMachine.marks hit=Certificate.marks q /\
   Certificate.mass q<=Window.bill z /\ key q<Bounds.tower 18 z}.
Proof.
 intro hit;destruct(Converted.contract _ _ _ _ _ _ _ _ _ op arg) as [q [marks paid]].
 destruct(MachineHit.wires _ _ _ _ _ _ _ _ op _ arg) as [subject labels].
 exists q;split;[exact subject|];split;[rewrite marks;exact labels|].
 pose proof(InputPrice.mass_key _ _ _ _ _ op) as op_mass.
 pose proof(InputPrice.mass_key _ _ _ _ _ arg) as arg_mass.
 pose proof(lambda_type _ _ _ _ _ op) as product_mass.
 change (span(product a b C D)<=Certificate.mass op) in product_mass.
 change (Certificate.mass op<=key op) in op_mass.
 change (Certificate.mass arg<=key arg) in arg_mass.
 assert (scale:Converted.size op arg<=1+3*z) by (unfold Converted.size;lia).
 assert (budget:Certificate.mass q<=Window.bill z).
 { eapply Nat.le_trans;[exact paid|];unfold Window.bill.
   apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];exact scale. }
 split;[exact budget|];eapply Nat.lt_le_trans;[exact(WrittenSize.key_size _ _ _ _ _ q _ budget)|apply Window.key_room;exact depth].
Defined.
Print Assumptions checker_key.
Print Assumptions contract.
