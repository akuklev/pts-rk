(** Local equations for actual Hw syntax. Both directions use the same
    stored truth row. The All clause reads the child row at x+size*e. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Syntax HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From Uniform Require Import Language GroundLogic Certificates.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ModelData Require Table.
From ModelTruth Require Assignment Table Fixed.
Module H := Hw.Syntax.
Module M := AppendixA.FiniteModel.
Module Sema := Hw.HSetoidSemantics.
Module Data := ModelData.Table.

Definition bank k := set (set (set (set (set (Fixed.seed k) 9 (Data.top k))
  11 (Data.period k)) 12 (Data.membership k)) 13 (Data.hierarchy k)) 14 (Data.size k).
Definition truth p e := row (V 3) (V 5) (N (Table.id p)) e.
Definition edge x y := row (V 11) (V 12) (N x) (N y).
Definition level x y := row (V 11) (V 13) (N x) (N y).
Definition result k e t := M.val k (Sema.hs_term_denote (M.model k) (Assignment.get k e) t).
Definition yes := Eq (N 0) (N 0).
Definition eqv a b := Both (Arr a b) (Arr b a).

(** A standard variable read includes all quotient/remainder steps. *)
Fixpoint digit k e i z := let D:=Data.size k in
 let u:=e mod D in let q:=e / D in
 Both (Le (Next (N u)) (V 14))
 (Both (Eq (N e) (Plus (N u) (Times (N q) (V 14))))
       (match i with 0 => Eq (N u) (N z) | S j => digit k q j z end)).
Lemma digit_ok k i : forall e, Validation.holds (bank k) (digit k e i (M.val k (Assignment.get k e i))).
Proof.
 induction i;intros e; cbn [digit Validation.holds value]; fold digit.
 all: pose proof (Assignment.radix k) as pos; set (D:=Data.size k) in *;
  pose proof (Nat.mod_upper_bound e D ltac:(lia));pose proof(Nat.div_mod e D ltac:(lia)).
 all: change (bank k 14) with D; fold D;split;[lia|split;[nia|]].
 - symmetry;apply M.unbox;assumption.
 - exact (IHi (e/D)).
Qed.

Fixpoint term_check k e t :=
 match t with
 | H.Var i => digit k e i (result k e t)
 | H.Fn1 0 s => Both (term_check k e s) (level (result k e s) (result k e t))
 | _ => Eq (N (result k e t)) (N 0)
 end.
Lemma term_ok k e t : Validation.holds (bank k) (term_check k e t).
Proof.
 induction t; cbn [term_check]; try reflexivity.
 - apply digit_ok.
 - destruct n;[|reflexivity]. split;[exact IHt|].
   apply Validation.row_iff; try discriminate; try solve [intros;reflexivity].
   apply (proj2 (Data.read k (Data.hierb k) _ _ (M.bound k _) (M.bound k _))).
   apply Nat.eqb_refl.
Qed.
Definition pre k e p :=
 match p with
 | H.Eq a b | H.Rel2 0 a b => Both (term_check k e a) (term_check k e b)
 | _ => yes end.
Definition rhs k e p :=
 match p with
 | H.Eq a b => Eq (N (result k e a)) (N (result k e b))
 | H.Rel2 0 a b => edge (result k e a) (result k e b)
 | H.Imp a b => Arr (truth a (N e)) (truth b (N e))
 | H.Not a => Not (truth a (N e))
 | H.All a => within 15 (V 9) (truth a (Plus (V 15) (Times (N e) (V 14))))
 | _ => Bot end.
Definition check k e p := Both (pre k e p) (eqv (truth p (N e)) (rhs k e p)).

Local Lemma bit k p v e (per:v 3=Table.period k) (bits:v 5=Table.truths k)
 (stable:forall j,value(set v 10 j)e=value v e)
 (space:Table.id p<=Table.window k) (fits:value v e<=Table.window k) :
 Validation.holds v (truth p e) <-> Table.den k (value v e) p.
Proof.
 unfold truth;rewrite Validation.row_iff;try discriminate; try solve [intros;reflexivity];auto.
 cbn [value];rewrite per,bits.
 pose proof (Table.ceiling (Table.window k)).
 rewrite (Data.read (Table.window k) (Table.truth k) (Table.id p) (value v e) ltac:(lia) ltac:(lia)).
 apply Table.actual.
Qed.

Lemma at_name k p e (space:Table.id p<=Table.window k) (fits:e<=Table.window k) :
 Validation.holds (bank k) (truth p (N e)) <-> Table.den k e p.
Proof. exact (bit k p (bank k) (N e) eq_refl eq_refl (fun _=>eq_refl) space fits). Qed.

Lemma rhs_ok k p d e (space:Table.room k d p<=Table.window k) (fits:e<Data.size k^d) :
 Validation.holds (bank k) (rhs k e p) <-> Table.den k e p.
Proof.
 destruct p as [a b|r a|[|r] a b|r a b c|p q|p|p].
 - split; [apply M.ext|intro eqn;exact (f_equal (M.val k) eqn)].
 - reflexivity.
 - unfold rhs,edge. rewrite Validation.row_iff;try discriminate;try solve [intros;reflexivity].
   change (Validation.entry (Data.period k) (Data.membership k) (result k e a) (result k e b) <-> Table.den k e (H.Rel2 0 a b)).
   rewrite (Data.read k Data.memberb (result k e a) (result k e b) (M.bound k _) (M.bound k _)). reflexivity.
 - reflexivity.
 - reflexivity.
 - cbn [rhs Validation.holds];cbn [Table.room] in space.
   pose proof (Table.here k d p);pose proof(Table.here k d q).
   rewrite (at_name k p e ltac:(lia) ltac:(lia)),(at_name k q e ltac:(lia) ltac:(lia)). reflexivity.
 - cbn [rhs Not Validation.holds];cbn [Table.room] in space. pose proof (Table.here k d p).
   rewrite (at_name k p e ltac:(lia) ltac:(lia)). reflexivity.
 - cbn [rhs]. rewrite Reflection.all_eval by discriminate. cbn [Table.room] in space.
   pose proof (Table.here k (S d) p) as child.
   assert (step:forall x,x<Data.size k ->
      (Validation.holds (set(bank k)15 x) (truth p (Plus (V 15) (Times (N e) (V 14)))) <->
       Table.den k (Assignment.push k (M.box k x) e) p)).
   { intros x X;rewrite (bit k p (set(bank k)15 x) (Plus (V 15) (Times (N e) (V 14))) eq_refl eq_refl ltac:(intros;reflexivity) ltac:(lia)).
     - unfold Assignment.push;rewrite M.unbox by exact X;reflexivity.
     - change (x+e*Data.size k <=Table.window k). cbn [Nat.pow] in child;nia. }
   split.
   + intros all x. set (j:=M.val k x). assert (in_range:j<Data.size k) by apply M.bound.
     assert (canon:M.box k j=x) by (apply M.ext,M.unbox,in_range).
     pose proof (proj1(step j in_range)(all j (proj2(Data.top_spec k j) in_range))) as read.
     rewrite canon in read. exact (proj1 (Sema.hs_formula_denote_ext (M.model k) (Assignment.get k (Assignment.push k x e)) (Sema.hs_extend (M.model k) x (Assignment.get k e)) p (Assignment.extend k x e)) read).
   + intros all j J; apply Data.top_spec in J;apply (proj2 (step j J)).
     apply (proj2 (Sema.hs_formula_denote_ext (M.model k) (Assignment.get k (Assignment.push k (M.box k j) e)) (Sema.hs_extend (M.model k) (M.box k j) (Assignment.get k e)) p (Assignment.extend k (M.box k j) e))), all.
Qed.

Lemma check_ok k d p e (space:Table.room k d p<=Table.window k) (fits:e<Data.size k^d) :
 Validation.holds (bank k) (check k e p).
Proof.
 split.
 - destruct p as [a b|r a|[|r] a b|r a b c|p q|p|p];cbn [pre]; try reflexivity;
   split; apply term_ok.
 - pose proof (Table.here k d p) as h.
   change ((Validation.holds (bank k) (truth p (N e)) -> Validation.holds (bank k) (rhs k e p)) /\
           (Validation.holds (bank k) (rhs k e p) -> Validation.holds (bank k) (truth p (N e)))).
   rewrite (at_name k p e ltac:(lia) ltac:(lia)),(rhs_ok k p d e space fits);tauto.
Qed.

Local Ltac bounds := repeat first [apply Reflection.b_both|apply Reflection.b_arr|apply Reflection.b_all|
  apply Reflection.b_ex|apply Reflection.b_bot|apply Reflection.b_eq|apply Reflection.b_le|discriminate].
Lemma digit_bounded k e i z : Reflection.bounded (digit k e i z).
Proof. revert e; induction i;intro e;cbn [digit];bounds;auto. Defined.
Lemma term_bounded k e t : Reflection.bounded (term_check k e t).
Proof. induction t; cbn [term_check]; try apply Reflection.b_eq;[apply digit_bounded|].
 destruct n;[|apply Reflection.b_eq]. apply Reflection.b_both;[assumption|unfold level,row;bounds].
Defined.
Definition check_bounded k e p : Reflection.bounded (check k e p).
Proof.
 apply Reflection.b_both.
 - destruct p as [a b|r a|[|r] a b|r a b c|p q|p|p];cbn [pre];try apply Reflection.b_eq;
   apply Reflection.b_both;apply term_bounded.
 - unfold eqv;assert (val:forall p a, Reflection.bounded (truth p a)) by (intros;unfold truth,row;bounds).
   assert (local:Reflection.bounded (rhs k e p)).
   { destruct p as [a b|r a|[|r] a b|r a b c|p q|p|p];cbn [rhs];unfold edge,row,Not;
       repeat first [apply val|apply Reflection.b_arr|apply Reflection.b_bot|apply Reflection.b_eq|
       apply Reflection.b_all|apply Reflection.b_ex|discriminate]. }
   apply Reflection.b_both;apply Reflection.b_arr;auto.
Defined.
Theorem ground k d p e (space:Table.room k d p<=Table.window k) (fits:e<Data.size k^d) :
 proves (bank k) (check k e p).
Proof. exact (proj1 (Reflection.ground _ (check_bounded k e p) _) (check_ok k d p e space fits)). Qed.
Print Assumptions rhs_ok.
Print Assumptions ground.
