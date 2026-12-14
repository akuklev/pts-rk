(** Static data may be paid at any height at which they fit. In particular
    increasing the source level never changes the required height offset. *)
From Stdlib Require Import Arith.PeanoNat Lists.List PArith.PArith Lia.
From Hw Require Syntax BinaryCodec SyntaxCodec.
From ModelTruth Require Table.
From FiniteReflection Require Reading Diagram Specialize.
From AppendixA Require Import FiniteCodes.
From Uniform Require Import FiniteTable.
From Pi1Limits Require Import FiniteCost.
From Pi1Limits Require FiniteCostDiagram.
Unset Implicit Arguments.
Module R:=FiniteCostDiagram.
Module T:=ModelTruth.Table.
Module H:=Hw.Syntax.

Fixpoint syntax_width d p :=
 let here:=Nat.max(T.id p)d in
 match p with
 | H.Imp a b=>Nat.max here (Nat.max(syntax_width d a)(syntax_width d b))
 | H.Not a=>Nat.max here (syntax_width d a)
 | H.All a=>Nat.max here (syntax_width(S d)a)
 | _=>here end.
Fixpoint guard_width d g :=
 match g with
 | Reading.leaf p=>syntax_width d p
 | Reading.fork l r=>Nat.max(guard_width d l)(guard_width d r)
 | Reading.bind a=>guard_width(S d)a end.
Definition static g p := let xs:=R.vocabulary g p in
 Nat.max(Nat.max (guard_width 0 g)(syntax_width 0 p))(Nat.max(R.highest xs)(length xs)).

Lemma room k h (carrier:D.size k<=tower h) :
 forall p d,syntax_width d p<=tower h -> T.room k d p<=tower(4+h).
Proof.
 assert(here:forall p d,T.id p<=tower h -> d<=tower h ->
    Nat.max(T.id p)(D.size k^d)<=tower(4+h)).
 { intros p d ok paid;apply Nat.max_lub;[eapply Nat.le_trans;[exact ok|apply tower_mono;lia]|].
   now apply power_height. }
 induction p;intros d ok;cbn [syntax_width] in ok;cbn [T.room];
   repeat first [solve [apply here;lia]|solve [apply IHp;lia]|solve [apply IHp1;lia]|solve [apply IHp2;lia]|apply Nat.max_lub].
Qed.
Lemma budget k h (carrier:D.size k<=tower h) :
 forall g d,guard_width d g<=tower h -> Diagram.budget k d g<=tower(4+h).
Proof.
 induction g;intros d ok;cbn [guard_width] in ok;cbn [Diagram.budget].
 - apply room;assumption.
 - apply Nat.max_lub;[apply IHg1|apply IHg2];lia.
 - apply IHg;assumption.
Qed.

Lemma width_paid k g p h (carrier:D.size k<=tower h)(fixed:static g p<=tower h):
 R.width k g p<=tower(4+h).
Proof.
 unfold static in fixed;unfold R.width,Specialize.size. apply Nat.max_lub.
 - apply Nat.max_lub;[apply budget|apply room];auto;lia.
 - eapply Nat.le_trans with(tower h);[lia|apply tower_mono;lia].
Qed.
Theorem tables_paid k g p h (carrier:D.size k<=tower h)(fixed:static g p<=tower h):
 let w:=R.width k g p in
 address w w<=tower(11+h) /\ R.period k g p<=tower(26+h) /\
 R.payload k g p<=tower(26+h).
Proof.
 intro w;pose proof(width_paid _ _ _ _ carrier fixed)as small;fold w in small.
 pose proof(bill_height _ _ small) as paid. split;[now apply address_height|].
 split;[exact(Nat.le_trans _ _ _ (Nat.le_max_l _ _) paid)|].
 eapply Nat.le_trans;[apply R.cost;unfold R.width;lia|exact paid].
Qed.
Definition overhead g p := 27+static g p.
Theorem additive x m g p :
 let k:=x+m in let cap:=tower(x+(m+overhead g p)) in
 R.period k g p<=cap /\ R.payload k g p<=cap /\
 address(R.width k g p)(R.width k g p)<=cap.
Proof.
 intros k cap;set(h:=Nat.max(S k)(static g p)).
 assert(c:D.size k<=tower h) by (apply tower_mono,Nat.le_max_l).
 assert(f:static g p<=tower h) by (eapply Nat.le_trans;[apply Nat.le_max_r|apply digit]).
 destruct(tables_paid _ _ _ _ c f)as [addr [per data]].
 assert(hi:tower(26+h)<=cap) by (unfold cap,overhead,h,k;apply tower_mono;lia).
 split;[lia|split;[lia|]]. eapply Nat.le_trans;[exact addr|].
 eapply Nat.le_trans;[apply tower_mono with(j:=26+h);lia|exact hi].
Qed.

Corollary at_carrier k g p (fixed:static g p<=D.size k) :
 let L:=R.width k g p in
 address L L<=tower(k+12) /\ R.period k g p<=tower(k+27) /\ R.payload k g p<=tower(k+27).
Proof.
 replace(k+12)with(11+S k)by lia;replace(k+27)with(26+S k)by lia.
 apply tables_paid;[reflexivity|exact fixed].
Qed.

Definition term_id t:=Pos.to_nat(BinaryCodec.tree_code(SyntaxCodec.enc_term t)).
Lemma term_address k d t w h (carrier:D.size k<=tower h)
 (code:term_id t<=tower h)(slots:d<=tower h)(word:w<D.size k^d):
 address(term_id t)w<=tower(11+h).
Proof.
 apply address_height.
 - eapply Nat.le_trans;[exact code|apply tower_mono;lia].
 - exact (Nat.le_trans _ _ _ (Nat.lt_le_incl _ _ word) (power_height _ _ _ carrier slots)).
Qed.
Print Assumptions additive.
Print Assumptions tables_paid.
Print Assumptions term_address.
Print Assumptions at_carrier.
