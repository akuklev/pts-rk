(** Each mass summand is charged to its own field of the original key. *)
From Stdlib Require Import List Lia Arith.PeanoNat NArith.NArith NArith.Nnat PArith.Pnat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes NativeProofCodes CertificateSerialization.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation PassMachine.
From ManuscriptElaborationCost Require Weight TaggedPrice.
From ManuscriptPricedSubstitution Require Certificate Serialization.

Local Abbreviation enc := ArithmeticTreeCodes.encode.
Import NativeProofCodes.NativeProofCodes.

Local Lemma positive_price p : Pos.to_nat p <= enc (encode_positive p).
Proof.
 induction p;cbn [encode_positive ArithmeticTreeCodes.encode ArithmeticTreeCodes.tag_number];
 rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO;unfold ArithmeticTreeCodes.pair;nia.
Qed.

Lemma numeral n : n <= enc (encode_nat n).
Proof.
 unfold encode_nat;pose proof (Nat2N.id n) as value.
 destruct (N.of_nat n) as [|p];rewrite <-value;[apply Nat.le_refl|apply positive_price].
Qed.

Local Lemma pair_price x y a b (left:a<=enc x) (right:b<=enc y) :
 32+a+b<=enc (Pair x y).
Proof. cbn [ArithmeticTreeCodes.encode];unfold ArithmeticTreeCodes.pair;nia. Qed.

(** Peel only the exposed pairing syntax. An opaque field is paid by a
    previously proved price or by the matching structural induction hypothesis. *)
Local Ltac known c :=
 lazymatch c with
 | encode_nat ?i => constr:(numeral i)
 | _ => lazymatch goal with
        | h : _ <= enc c |- _ => constr:(h)
        | _ => constr:(Nat.le_refl (enc c))
        end
 end.
Local Ltac lower c leaf :=
 lazymatch c with
 | Pair ?x ?y => let a:=lower x leaf in let b:=lower y leaf in
                 constr:(pair_price x y _ _ a b)
 | _ => leaf c
 end.
Local Ltac fund leaf :=
 lazymatch goal with |- _ <= enc ?c =>
  let bound:=lower c leaf in pose proof bound;lia
 end.

Lemma term_price n (t:Term nat n) : Weight.term t<=enc (encode_term t).
Proof. induction t;cbn [Weight.term encode_term];fund known. Qed.

Lemma wire_price n (s:expr n) : TaggedPrice.span s<=enc (Serialization.wire s).
Proof.
 unfold Serialization.wire;induction s;cbn [TaggedPrice.span full tags encode_term];fund known.
Qed.

Local Ltac terms c :=
 lazymatch c with encode_term ?t=>constr:(term_price _ t) | _=>known c end.
Lemma step_price n (p:StepCode n) : Weight.step p<=enc (encode_step p).
Proof. induction p;cbn [Weight.step encode_step];fund terms. Qed.

Local Ltac steps c :=
 lazymatch c with encode_step ?p=>constr:(step_price _ p) | _=>terms c end.
Lemma equality_price n (e:EqualityCode n) : Weight.code e<=enc (encode_equality e).
Proof. induction e;cbn [Weight.code encode_equality];fund steps. Qed.

Local Ltac fields c :=
 lazymatch c with
 | Serialization.wire ?s=>constr:(wire_price _ s)
 | encode_equality ?e=>constr:(equality_price _ e)
 | _=>known c
 end.
Theorem mass_le_written n G s T g (p:@judgment n G s T g) :
 Certificate.mass p<=ArithmeticTreeCodes.encode (Serialization.written p).
Proof.
 induction p;cbn [Certificate.mass Serialization.written];unfold Serialization.node;
 cbn [fold_right];try unfold Weight.cost;fund fields.
Qed.
Definition mass_key := mass_le_written.
Print Assumptions mass_key.
