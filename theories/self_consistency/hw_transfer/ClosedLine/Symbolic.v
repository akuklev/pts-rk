(** Inside R, unpacking the manifest on an authentic array selects a genuine
    old occurrence. All seven registers are independently quantified. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require SyntaxCodec Hilbert.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ClosedLine Require Wire Graph Manifest Checker.
Import ListNotations FirstOrder FunctionalSyntax.

Fixpoint listed start (d:Hilbert.proof_data Hw.Theories.axiom_tag) : stmt :=
 match d with []=>Bot | l::s=>
 let p:=Hilbert.claim l in let a:=Hw.Syntax.All p in
 Either(Both(Eq(V 2)(N start))(Both(Eq(V 3)(N(Wire.body p)))
     (Both(Eq(V 4)(N(Wire.body a)))(Both(Eq(V 5)(N(Wire.code(Wire.reason start))))
     (Eq(V 6)(N(Wire.code(SyntaxCodec.enc_line(Wire.line a start)))))))))
  (listed (S start) s) end.

Lemma listed_at start d v : Validation.holds v(listed start d) <->
 exists j p, nth_error(map Hilbert.claim d)j=Some p /\ v 2=start+j /\
 v 3=Wire.body p /\ v 4=Wire.body(Hw.Syntax.All p) /\ v 5=Wire.code(Wire.reason(v 2)) /\
 v 6=Wire.code(SyntaxCodec.enc_line(Wire.line(Hw.Syntax.All p)(v 2))).
Proof.
 revert start;induction d as [|a d IH];intro start.
 - split;[contradiction|intros [[|j] [p [bad _]]];discriminate].
 - cbn [listed Validation.holds value]. rewrite IH. split.
   + intros [[idx [b [c [r l]]]]|[j [p [row [idx rest]]]]].
     * exists 0,(Hilbert.claim a);rewrite idx;repeat split;auto;lia.
     * exists(S j),p;split;[exact row|];split;[lia|exact rest].
   + intros [[|j] [p [row [idx [b [c [r l]]]]]]].
     * cbn in row;injection row as <-. rewrite Nat.add_0_r in idx. left;rewrite <-idx;auto.
     * right;exists j,p;split;[exact row|];split;[lia|auto].
Qed.

Definition chart D slots d :=
 Arr(Both(Eq(V 0)(N(Manifest.pack D d)))(Eq(V 1)(N(length d))))
 (Both(Arr(Graph.manifest D slots)(listed 0 d))
      (Arr(listed 0 d)(Graph.manifest D slots))).
Lemma listed_bounded start d : Reflection.bounded(listed start d).
Proof. revert start;induction d;intro start;cbn [listed];repeat first
 [apply Reflection.b_either|apply Reflection.b_both|apply Reflection.b_eq|apply Reflection.b_bot|apply IHd]. Qed.
Lemma chart_bounded D slots d : Reflection.bounded(chart D slots d).
Proof. unfold chart;repeat first [apply listed_bounded|apply Graph.bounded|apply Reflection.b_arr|apply Reflection.b_both|apply Reflection.b_eq]. Qed.
Lemma chart_true D slots d v (room:length d<=slots)(paid:Manifest.fits D d):Validation.holds v(chart D slots d).
Proof.
 intros [arr cnt]. change (v 0=Manifest.pack D d) in arr. change(v 1=length d)in cnt.
 change ((Validation.holds v(Graph.manifest D slots)->Validation.holds v(listed 0 d)) /\
 (Validation.holds v(listed 0 d)->Validation.holds v(Graph.manifest D slots))).
 rewrite (Manifest.at_prefix _ _ _ _ room paid arr cnt),!listed_at. unfold Manifest.data.
 split;[intros [p [row [b [c [r l]]]]];exists(v 2),p;repeat split;auto|].
 intros [j [p [row [idx rest]]]]. cbn in idx;subst j;exists p;auto.
Qed.

(** Register 9 holds the common external bound. It never occurs in the
    matrix. The two existential division registers in Graph.digit are local. *)
Fixpoint close_from i count A :=
 match count with 0=>A|S t=>within i (V 9) (close_from(S i)t A) end.
Lemma close_ground i count A (fresh:i+count<=9)(P:forall v,proves v A):
 forall v,proves v(close_from i count A).
Proof. revert i fresh;induction count;intros i fresh v;cbn [close_from];[apply P|].
 apply bounded_intro;[lia|intros;apply IHcount;lia]. Qed.

Theorem closed_chart D slots d bound (room:length d<=slots)(paid:Manifest.fits D d):
 derives [] (fm(@names 0(fun _=>bound))(close_from 0 7(chart D slots d))).
Proof.
 apply close_ground;[lia|]. intro v;apply(proj1(Reflection.ground _ (chart_bounded D slots d) v)),chart_true;assumption.
Qed.

Lemma close_apply {n} G (v:nat->term n) i count A (fresh:i+count<=9)
 (h:derives G(fm v(close_from i count A)))(bounds:forall j,i<=j<i+count ->
 derives G(less_equal(v j)(v 9))) : derives G(fm v A).
Proof.
 revert i v fresh h bounds;induction count as [|c ih];intros;[exact h|].
 apply (ih (S i) v);[lia| |intros;apply bounds;lia].
 pose proof(all_read G v i (Arr(Le(V i)(V 9))(close_from(S i)c A)) (v i) h)as e.
 assert(E:forall j,set v i (v i) j=v j) by
  (intro j;unfold set;destruct(Nat.eqb_spec j i);congruence).
 rewrite (fm_ext _ v _ E)in e.
 apply (implication_elim _ _ _ _ e),bounds;lia.
Qed.
Print Assumptions closed_chart.
