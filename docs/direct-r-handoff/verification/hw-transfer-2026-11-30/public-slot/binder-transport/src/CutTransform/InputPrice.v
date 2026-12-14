From Stdlib Require Import Lists.List Arith.PeanoNat NArith.Nnat PArith.Pnat NArith.NArith Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes ExplicitJudgments
 ExplicitRuleCodes ExplicitProofChecker ExplicitProofReconstruction ExplicitSourceRoundtrip.
From CutTransform Require Import OriginalCut WeightedCut CheckedCut.
Module InputPrice.
Import ListNotations.
Local Abbreviation enc:=ArithmeticTreeCodes.encode.
Local Abbreviation pair:=ArithmeticTreeCodes.pair.
Lemma pos_label p : Pos.to_nat p<=enc (encode_positive p).
Proof.
 induction p;cbn [encode_positive ArithmeticTreeCodes.encode ArithmeticTreeCodes.tag_number];
 rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;unfold pair;try reflexivity;nia.
Qed.
Lemma label n : n<=enc (encode_nat n).
Proof.
 unfold encode_nat;pose proof (Nat2N.id n) as E.
 destruct (N.of_nat n) as [|p];rewrite <-E;[apply Nat.le_refl|apply pos_label].
Qed.
Lemma left a b:enc a<enc (Pair a b).
Proof. apply ArithmeticTreeCodes.pair_bounds. Qed.
Lemma right a b:enc b<enc (Pair a b).
Proof. apply ArithmeticTreeCodes.pair_bounds. Qed.
Lemma child r ps p:In p ps->enc p<enc (C.node r ps).
Proof. intro hyp;unfold C.node;eapply Nat.lt_trans;[|apply right];eapply Nat.lt_trans;[|apply right].
 induction ps;[contradiction|cbn [K.encode_list];destruct hyp as [<-|hyp];[apply left|eapply Nat.lt_trans;[apply IHps,hyp|apply right]]].
Qed.
Lemma grade n G i p:i<enc (C.quote_typing (@E.typ_sort n G i p)).
Proof.
 eapply Nat.le_lt_trans;[apply label|].
 change (enc (encode_nat i)<enc (C.node (K.RSort G i) [C.quote_context p])).
 unfold C.node;eapply Nat.lt_trans;[|apply left]. cbn [K.conclusion K.encode_judgment encode_term].
 eapply Nat.lt_trans;[|apply right];eapply Nat.lt_trans;[|apply right];eapply Nat.lt_trans;[|apply right];eapply Nat.lt_trans;[|apply left];apply right.
Qed.
Lemma context_bound n G t A (p:@E.typ n G t A):hw (ctx_of p)<=ht p.
Proof. induction p;cbn [ctx_of hw ht];lia. Qed.
Lemma empty_small:1<=enc (C.quote_context E.wf_empty).
Proof. change (1<=enc (C.node K.REmpty []));unfold C.node;pose proof (right (K.encode_judgment (K.conclusion K.REmpty)) (Pair (K.encode_instance K.REmpty) (K.encode_list [])));cbn [K.encode_list] in *.
   pose proof (ArithmeticTreeCodes.pair_bounds (enc (K.encode_instance K.REmpty)) (enc (Atom GEmpty)));cbn [ArithmeticTreeCodes.encode] in *;lia. Qed.
Local Opaque ArithmeticTreeCodes.encode C.node.
Lemma all_input :
 (forall n G (p:@E.wf n G),hw p<=enc (C.quote_context p)) /\
 (forall n G t A (p:@E.typ n G t A),ht p<=enc (C.quote_typing p)) /\
 (forall n G t u A (p:@E.equal n G t u A),he p<=enc (C.quote_equality p)).
Proof.
 apply E.certificate_induction;intros;cbn [ht hw he C.quote_context C.quote_typing C.quote_equality].
 { exact empty_small. }
 all: try match goal with i:nat,w:E.wf ?G |-context[C.node (K.RSort ?G ?lev) _]=>pose proof (grade _ G lev w) end.
 all: lazymatch goal with |-context[C.node ?r ?xs] =>
   lazymatch xs with
   | [?c0;?c1;?c2;?c3]=>
    pose proof (child r xs c0 (ltac:(left;reflexivity))) ; pose proof (child r xs c1 (ltac:(right;left;reflexivity))) ; pose proof (child r xs c2 (ltac:(right;right;left;reflexivity))) ; pose proof (child r xs c3 (ltac:(right;right;right;left;reflexivity))) ; idtac
   | [?c0;?c1;?c2]=>
    pose proof (child r xs c0 (ltac:(left;reflexivity))) ; pose proof (child r xs c1 (ltac:(right;left;reflexivity))) ; pose proof (child r xs c2 (ltac:(right;right;left;reflexivity))) ; idtac
   | [?c0;?c1]=>
    pose proof (child r xs c0 (ltac:(left;reflexivity))) ; pose proof (child r xs c1 (ltac:(right;left;reflexivity))) ; idtac
   | [?c0]=>
    pose proof (child r xs c0 (ltac:(left;reflexivity))) ; idtac
   end end;cbn [C.quote_typing] in *;lia.
Qed.
Lemma roundtrip c j (h:accepts c j):ExplicitSourceRoundtrip.quote_derivation j (read c j h)=c.
Proof. unfold read;rewrite ExplicitSourceRoundtrip.claim_quote;apply ExplicitSourceRoundtrip.reconstruction_quote. Qed.
End InputPrice.
Print Assumptions InputPrice.all_input.
