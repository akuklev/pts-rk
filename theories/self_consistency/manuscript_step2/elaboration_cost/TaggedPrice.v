(** The source equality spine determines the height. The payload consists of
    tagged syntax, including the intermediate witness selected by transitivity. *)
From PTSrk Require Import -(notations) Syntax Context.
From ManuscriptSourceDecoration Require Import SourceCut Regular SourceEquations Coherence Substitution TaggedEquality.
From ManuscriptElaborationCost Require Import Weight Operations.

Fixpoint span {n} (v:expr n) := match v with
| sort i => 32+i | variable _ => 1
| product a b A B => 32+a+b+span A+span B
| abstraction A t => 4+span A+span t
| application f u => 1+span f+span u end.
Lemma erasure_span n (v:expr n) : term (erase v)<=span v.
Proof. induction v;cbn [span erase];unfold universe,pi_code,tuple,abs,shift,index,sort_mark,pi_mark,dummy;
 cbn [term];rewrite ?term_ren;cbn [term];lia. Qed.

Fixpoint height {n G s t T} (e:@E.equal n G s t T) : nat := match e with
| E.equal_reflexive _ _ _ _ | E.equal_beta _ _ _ _ _ _ _ _ _ _ _ => 1
| E.equal_symmetric _ _ _ _ d | E.equal_conversion _ _ _ _ _ _ d _ => S (height d)
| E.equal_lambda _ _ _ _ _ _ _ _ _ d _ => S (height d)
| E.equal_transitive _ _ _ _ _ l r | E.equal_product _ _ _ _ _ _ _ l r
| E.equal_application _ _ _ _ _ _ _ l r => S (Nat.max (height l) (height r)) end.

Fixpoint payload {n G s t T} (e:@E.equal n G s t T) : nat := match e with
| E.equal_reflexive _ _ _ p => span (tag p)
| E.equal_symmetric _ _ _ _ d | E.equal_conversion _ _ _ _ _ _ d _ => payload d
| E.equal_lambda _ _ _ _ _ _ _ _ _ d _ => payload d
| E.equal_beta _ _ _ _ _ _ _ _ _ p q => Nat.max (span (tag p)) (span (tag q))
| E.equal_transitive _ _ _ _ _ l r =>
   Nat.max (span (tag (right (ends l)))) (Nat.max (payload l) (payload r))
| E.equal_product _ _ _ _ _ _ _ l r | E.equal_application _ _ _ _ _ _ _ l r =>
   Nat.max (payload l) (payload r) end.

Definition ceiling (k h:nat) := (128+8*k)^h.
Lemma ceiling_pos k h : 1<=ceiling k h.
Proof. unfold ceiling;pose proof (Nat.pow_nonzero (128+8*k) h ltac:(lia));lia. Qed.
Lemma ceiling_mono k h j : h<=j -> ceiling k h<=ceiling k j.
Proof. apply Nat.pow_le_mono_r;lia. Qed.
Lemma ceiling_step k h : ceiling k (S h)=(128+8*k)*ceiling k h.
Proof. reflexivity. Qed.

Ltac expose := cbn [tagged_equality E.equal_rect];repeat match goal with
 | |- context C [E.equal_rect _ _ _ _ _ _ _ _ _ ?n ?G ?s ?t ?T ?e] =>
 let result := context C[tagged_equality n G s t T e] in change result end.
Ltac prices := repeat first [rewrite move_price|strip_cast];measure.
Ltac use_child IH k :=
 multimatch goal with
 | |- context[cost (tagged_equality _ _ _ _ _ ?e _ _ _ _ ?p ?q ?cl ?cr)] =>
   let H:=fresh "child" in
   pose proof (IH _ _ _ _ p q cl cr k ltac:(lia) ltac:(lia) ltac:(lia)) as H end.

Theorem tagged_price n G s t T (e:@E.equal n G s t T) :
 forall L R X Y (p:E.typ L s X) (q:E.typ R t Y) CL CR k,
 payload e<=k -> span (tag p)<=k -> span (tag q)<=k ->
 cost (tagged_equality _ _ _ _ _ e _ _ _ _ p q CL CR)<=ceiling k (height e).
Proof.
 induction e;intros L R X Y p q CL CR k K P Q;cbn [payload height] in *.
 - expose. rewrite move_price. measure. pose proof (erasure_span _ (tag t0)). unfold ceiling;cbn [Nat.pow];lia.
 - expose. prices. use_child IHe k. rewrite ceiling_step. pose proof (ceiling_pos k (height e));nia.
 - expose. prices. use_child IHe1 k. use_child IHe2 k. rewrite ceiling_step.
   pose proof (ceiling_mono k _ _ (Nat.le_max_l (height e1) (height e2))).
   pose proof (ceiling_mono k _ _ (Nat.le_max_r (height e1) (height e2))).
   pose proof (ceiling_pos k (Nat.max (height e1) (height e2)));nia.
 - expose. prices. pose proof (erasure_span _ (tag t2));pose proof (erasure_span _ (tag t3)).
   unfold ceiling,dummy;cbn [Nat.pow term];lia.
 - expose.
   destruct (inspect _ _ _ _ p) as [al [bl [AD [BD [EL V]]]]],
            (inspect _ _ _ _ q) as [ar [br [AC [BC [ER W]]]]].
   cbn beta iota zeta.
   repeat match goal with
   | |- context[sort_indices ?n ?i ?j ?D] =>
     let h:=fresh "grade" in generalize (sort_indices n i j D); intro h; subst j
   end.
   cbv beta iota zeta delta [eq_rect_r eq_sym].
   repeat match goal with |- context C [@eq_rect _ _ _ ?v _ eq_refl] =>
     let g:=context C[v] in change g; cbv beta iota zeta end.
   repeat strip_cast. eapply Nat.le_trans;[apply pi_price|].
   rewrite V in P; rewrite W in Q;cbn [span] in P,Q.
   use_child IHe1 k. use_child IHe2 k.
   pose proof (erasure_span _ (tag AC));pose proof (erasure_span _ (tag BD)).
   pose proof (ceiling_mono k _ _ (Nat.le_max_l (height e1) (height e2))).
   pose proof (ceiling_mono k _ _ (Nat.le_max_r (height e1) (height e2))).
   pose proof (ceiling_pos k (Nat.max (height e1) (height e2))).
   rewrite ceiling_step. fold (@erase). nia.
 - expose.
   destruct (inspect _ _ _ _ p) as [BL [al [bl [AD [BD [SL [EL V]]]]]]],
            (inspect _ _ _ _ q) as [BR [ar [br [AC [BC [SR [ER W]]]]]]].
   cbn beta iota zeta. prices. rewrite V in P;rewrite W in Q;cbn [span] in P,Q.
   use_child IHe2 k. match goal with |- context[count ?d] => pose proof (count_cost _ _ _ d) end.
   rewrite ceiling_step;unfold dummy;cbn [term];nia.
 - expose.
   destruct (inspect _ _ _ _ p) as [AL [BL [FL [UL [EL V]]]]],
            (inspect _ _ _ _ q) as [AR [BR [FR [UR [ER W]]]]].
   cbn beta iota zeta. prices. rewrite V in P;rewrite W in Q;cbn [span] in P,Q.
   use_child IHe1 k. use_child IHe2 k.
   pose proof (erasure_span _ (tag UL));pose proof (erasure_span _ (tag FR)).
   match type of child with cost ?d <= _ => pose proof (count_cost _ _ _ d) end.
   match type of child0 with cost ?d <= _ => pose proof (count_cost _ _ _ d) end.
   pose proof (ceiling_mono k _ _ (Nat.le_max_l (height e1) (height e2))).
   pose proof (ceiling_mono k _ _ (Nat.le_max_r (height e1) (height e2))).
   pose proof (ceiling_pos k (Nat.max (height e1) (height e2))).
   rewrite ceiling_step; fold (@erase);nia.
 - expose. use_child IHe1 k. rewrite ceiling_step;nia.
Qed.

Corollary tagged_bits n G s t T (e:@E.equal n G s t T) L R X Y
 (p:E.typ L s X) (q:E.typ R t Y) CL CR :
 let k := Nat.max (payload e) (Nat.max (span (tag p)) (span (tag q))) in
 let z := ceiling k (height e) in
 bits (tagged_equality _ _ _ _ _ e _ _ _ _ p q CL CR)<=1+96*(n+2*z+1)*z.
Proof. cbv zeta; eapply Nat.le_trans;[apply written|].
 pose proof (tagged_price _ _ _ _ _ e _ _ _ _ p q CL CR
  (Nat.max (payload e) (Nat.max (span (tag p)) (span (tag q)))) ltac:(lia) ltac:(lia) ltac:(lia));nia. Qed.
Print Assumptions tagged_bits.
