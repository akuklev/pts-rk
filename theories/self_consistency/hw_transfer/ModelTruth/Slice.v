(** Width-independent update and separation guards on the SAME table as the
    two relation gates. The object-membership payload comes from Appendix A. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic Certificates.
From Uniform Require Validation.
From UniformTarget Require Cut.
From ModelPacking Require Reflection.
From ModelTruth Require Algebra AlgebraSeed.
From AppendixA Require FiniteModel FiniteCodes.
Module Data := ModelData.Table.

Definition mem x a := row (V 5)(V 6)(V x)(V a).
Definition single := within 22 (V 1) (within 23 (V 0)
 (Both (witness 24 (V 1) (Algebra.update 22 23 24))
 (within 24 (V 1)(within 26 (V 1)(Arr (Both (Algebra.update 22 23 24)
                                               (Algebra.update 22 23 26))
                                         (Eq (V 24)(V 26))))))).
Definition comprehension := within 20 (V 2)(within 22 (V 1)(within 27 (V 0)
 (witness 28 (V 0)(within 23 (V 0)(within 24 (V 1)(Arr (Algebra.update 22 23 24)
  (Algebra.equivalent (mem 23 28)(Both (mem 23 27)(Algebra.incidence 20 24))))))))).
Definition guard := Both single comprehension.
Definition seed k s := set (set (AlgebraSeed.seed (Data.top k) s) 5 (Data.period k)) 6 (Data.membership k).
Definition bounded : Reflection.bounded guard.
Proof. unfold guard,single,comprehension,Algebra.update,Algebra.equivalent,mem,Algebra.incidence,row.
 repeat first [apply Reflection.b_all|apply Reflection.b_ex|apply Reflection.b_both|apply Reflection.b_arr|
   apply Reflection.b_eq|discriminate].
Defined.
Local Abbreviation count := AlgebraSeed.count.
Local Abbreviation pushed := AlgebraSeed.pushed.

Lemma unique k s : Validation.holds (seed k s) single.
Proof.
 set (d:=Data.top k). set (m:=count d s).
 change (forall e,e<=Nat.pred m -> forall x,x<=d ->
   (exists z,z<=Nat.pred m /\ exists q,q<=d /\ x+S d*e=z+S(Nat.pred m)*q) /\
   forall z,z<=Nat.pred m -> forall t,t<=Nat.pred m ->
      (exists q,q<=d /\ x+S d*e=z+S(Nat.pred m)*q) /\
      (exists q,q<=d /\ x+S d*e=t+S(Nat.pred m)*q) -> z=t).
 pose proof (proj1(AlgebraSeed.counts d s)) as pos. change(0<m) in pos.
 rewrite Nat.succ_pred_pos by lia. intros e env x obj.
 assert (ue:forall z,z<m -> ((exists q,q<=d /\ x+S d*e=z+m*q) <-> z=pushed d s e x))
   by (intros z bound;apply AlgebraSeed.update_iff;lia).
 split.
 - set (z:=pushed d s e x). assert (z<m) by (unfold z,AlgebraSeed.pushed;apply Nat.mod_upper_bound;lia).
   exists z;split;[lia|now apply ue].
 - intros z Z t T [l r]. apply ue in l,r;lia.
Qed.

Lemma member_at k v x a (cx:v 5=Data.period k)(ca:v 6=Data.membership k)
 (xf:x<>10)(af:a<>10)(xs:v x<Data.size k)(asize:v a<Data.size k) :
 Validation.holds v(mem x a) <-> FiniteCodes.member(v x)(v a).
Proof. unfold mem;rewrite Validation.row_iff;try discriminate.
 - cbn [value];rewrite cx,ca. exact(Data.read k Data.memberb (v x)(v a) xs asize).
 - intros q;cbn [value];unfold set;now rewrite(proj2(Nat.eqb_neq _ _)xf).
 - intros q;cbn [value];unfold set;now rewrite(proj2(Nat.eqb_neq _ _)af).
Qed.

Definition line k s r e a b x z :=
 set(set(set(set(set(set(seed k s)20 r)22 e)27 a)28 b)23 x)24 z.

Lemma subsets k s : Validation.holds (seed k s) comprehension.
Proof.
 set (d:=Data.top k). pose proof(AlgebraSeed.counts d s) as [nonempty positive].
 unfold comprehension. rewrite Reflection.all_eval by discriminate. intros r rs.
 apply (proj2(Reflection.all_eval _ 22 1 _ ltac:(discriminate))). intros e es.
 apply (proj2(Reflection.all_eval _ 27 0 _ ltac:(discriminate))). intros a cap.
 change (r<=Nat.pred(AlgebraSeed.relations d s)) in rs.
 change (e<=Nat.pred(count d s)) in es. change (a<=d) in cap.
 pose proof (proj1(Data.top_spec k a) cap) as valid.
 destruct(AlgebraSeed.slice k s r e (FiniteModel.box k a)) as [b slice].
 apply (proj2(Reflection.ex_eval _ 28 0 _ ltac:(discriminate))).
 exists (FiniteModel.val k b);split;[apply Data.top_spec,FiniteModel.bound|].
 apply (proj2(Reflection.all_eval _ 23 0 _ ltac:(discriminate))). intros x obj.
 apply (proj2(Reflection.all_eval _ 24 1 _ ltac:(discriminate))). intros z env.
 set(v:=line k s r e a (FiniteModel.val k b) x z).
 change (x<=d) in obj. change(z<=Nat.pred(count d s)) in env.
 change ((exists q,q<=d /\ x+S d*e=z+S(Nat.pred(count d s))*q) ->
 (Validation.holds v (mem 23 28) <->
  Validation.holds v (mem 23 27) /\ Validation.holds v (Algebra.incidence 20 24))).
 rewrite Nat.succ_pred_pos by lia. intro edge.
 pose proof(proj1(AlgebraSeed.update_iff d s e x z ltac:(lia) obj ltac:(lia))edge) as eqn.
 pose proof(proj1(Data.top_spec k x)obj) as validx.
 rewrite (member_at k v 23 28 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate) validx (FiniteModel.bound k b)),
         (member_at k v 23 27 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate) validx valid),
         (AlgebraSeed.incidence v d s 20 24 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate)
            ltac:(change(r<AlgebraSeed.relations d s);lia) ltac:(change(z<count d s);lia)).
 change (FiniteCodes.member x (FiniteModel.val k b) <-> FiniteCodes.member x a /\ FiniteCodes.member z r).
 rewrite eqn. specialize(slice (FiniteModel.box k x)). unfold FiniteModel.inc in slice.
 rewrite !FiniteModel.unbox in slice by assumption. exact slice.
Qed.

Theorem ground k s : proves (seed k s) (Both Algebra.laws guard).
Proof.
 apply both.
 - intros n G. replace (fm (names (seed k s)) Algebra.laws) with
      (@fm n (names (AlgebraSeed.seed (Data.top k) s)) Algebra.laws).
   + apply AlgebraSeed.ground.
   + apply Cut.fm_free. intros i free. unfold seed,names,set.
     destruct (i=?6) eqn:six,(i=?5) eqn:five;auto;
     first [apply Nat.eqb_eq in six;subst i;discriminate|apply Nat.eqb_eq in five;subst i;discriminate].
 - apply (proj1(Reflection.ground guard bounded _));split;[apply unique|apply subsets].
Qed.
Print Assumptions unique.
Print Assumptions subsets.
Print Assumptions ground.
