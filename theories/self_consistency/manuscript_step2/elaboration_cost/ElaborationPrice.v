(** Sum the written lengths of the conversion certificates actually retained
    by the six-rule derivation. The source induction is uniform in every
    reconstructed classifier and faithful telescope. *)
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitSourceRanks ExplicitSourceSize.
From ManuscriptWeakHead Require Import ScopedEvaluation.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular SourceEquations Coherence
 Substitution TaggedEquality Elaboration.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice WrittenSource.
Import ExplicitSourceRanks.ExplicitSourceRanks ExplicitSourceSize.ExplicitSourceSize.

Fixpoint conversion_bits {n D s T a} (d:@judgment n D s T a) : nat :=
 match d with
 | intro_abs _ _ _ _ _ _ b => conversion_bits b
 | elim_app _ _ _ _ _ _ _ f u => conversion_bits f+conversion_bits u
 | convert d e => conversion_bits d+bits e
 | _ => 0 end.
Definition row_bound {n G s t T} (e:@E.equal n G s t T) :=
 let N:=equality_size e in let z:=ceiling (N*field_unit (equality_literals e) N) (height e) in
 1+96*(n+2*z+1)*z.
Fixpoint source_bound {n G s T} (p:@E.typ n G s T) : nat :=
 match p with
 | E.typ_lambda _ _ _ _ _ _ _ _ d => source_bound d
 | E.typ_application _ _ _ _ _ f u => source_bound f+source_bound u
 | E.typ_conversion _ _ _ _ _ d e => source_bound d+row_bound e
 | _ => 0 end.

Ltac expose_lifting :=
 cbn [lift_typing E.typ_rect];
 repeat match goal with |- context C [E.typ_rect _ _ _ _ _ _ _ ?n ?G ?s ?T ?p] =>
   let g:=context C[lift_typing n G s T p] in change g end.
Ltac discard_transports :=
 repeat first [
  multimatch goal with |- context C [conversion_bits (@eq_rect ?I ?i ?F ?d ?j ?p)] =>
   let h:=constr:(@cost_cast I F (fun x (v:F x)=>conversion_bits v) i j d p) in at_measure C h end |
  match goal with |- context [@eq_rect_r _ _ _ _ _ _] => unfold eq_rect_r end].
Ltac grade_transport :=
 repeat match goal with |- context[sort_indices ?n ?i ?j ?D] =>
   let h:=fresh in generalize (sort_indices n i j D); intro h; subst j end;
 cbv beta iota zeta delta [eq_rect_r eq_sym];
 repeat match goal with |- context C [@eq_rect _ _ _ ?v _ eq_refl] =>
  let g:=context C[v] in change g;cbv beta iota zeta end.

Theorem lift_conversion_budget n G s T (p:@E.typ n G s T) :
 forall D H g (F:E.typ G T (𝓤 g)),
 conversion_bits (lift_typing _ _ _ _ p D H g F)<=source_bound p.
Proof.
 induction p;intros D H g F;cbn [source_bound];expose_lifting.
 - destruct (inspect _ _ _ _ F) as [V v]. grade_transport.
   discard_transports;reflexivity.
 - destruct (H i g F) as [I V]. discard_transports;reflexivity.
 - destruct (inspect _ _ _ _ F) as [V v]. grade_transport.
   discard_transports;reflexivity.
 - destruct (compare _ _ _ _ (E.typ_product G A B a b p1 p2) _ _ F
       (corresponding_self _ G)) as [V v]. grade_transport.
   discard_transports;cbn [conversion_bits]. apply IHp3.
 - destruct (regular p1) as [c K].
   destruct (inspect _ _ _ _ K) as [a [b [AD [BD [RC V]]]]].
   cbn beta iota zeta. grade_transport.
   destruct (beta_tags _ _ _ _ _ _ BD p2 _ F) as [C W].
   grade_transport. discard_transports;cbn [conversion_bits];discard_transports.
   apply Nat.add_le_mono;[apply IHp1|apply IHp2].
 - grade_transport. discard_transports. cbn [conversion_bits].
   apply Nat.add_le_mono;[apply IHp|apply written_tagged_bits].
Qed.
Print Assumptions lift_conversion_budget.

From PTSrk.SelfConsistency Require Import ExplicitCompressedCompiler CertificateRankBounds.
Fixpoint source_height {n G s T} (p:@E.typ n G s T) := match p with
 | E.typ_lambda _ _ _ _ _ _ _ _ d => S (source_height d)
 | E.typ_application _ _ _ _ _ f u => S (Nat.max (source_height f) (source_height u))
 | E.typ_conversion _ _ _ _ _ d e => S (Nat.max (source_height d) (height e))
 | _ => 1 end.

Definition row_limit R N h :=
 let z:=ceiling (N*field_unit R N) h in 1+96*(N+2*z+1)*z.
Lemma row_limit_covers n G s t T (e:@E.equal n G s t T) R N h :
 n<=N -> equality_literals e<=R -> equality_size e<=N -> height e<=h ->
 row_bound e<=row_limit R N h.
Proof.
 intros Scope Ranks Size Height;unfold row_bound,row_limit.
 assert (F:field_unit (equality_literals e) (equality_size e)<=field_unit R N).
 { unfold field_unit. apply Nat.pow_le_mono_l.
   pose proof (Nat.mul_le_mono (32+2*equality_literals e) (32+2*R)
                (equality_size e) N ltac:(lia) Size);lia. }
 pose proof (Nat.mul_le_mono _ _ _ _ Size F) as inputs.
 assert (Z:ceiling (equality_size e*field_unit (equality_literals e) (equality_size e))
               (height e)<=ceiling (N*field_unit R N) h).
 { eapply Nat.le_trans;[apply ceiling_mono;exact Height|unfold ceiling;apply Nat.pow_le_mono_l;lia]. }
 nia.
Qed.

Lemma source_sum n G s T (p:@E.typ n G s T) : forall R N h,
 typing_literals p<=R -> typing_size p<=N -> source_height p<=h ->
 source_bound p<=typing_size p*row_limit R N h.
Proof.
 induction p;intros R N h L Sz D;cbn [source_bound typing_literals typing_size source_height] in *;
 unfold local_mass in *;local_fields;try lia;
 try specialize (IHp3 R N h ltac:(lia) ltac:(lia) ltac:(lia));
 try specialize (IHp1 R N h ltac:(lia) ltac:(lia) ltac:(lia));
 try specialize (IHp2 R N h ltac:(lia) ltac:(lia) ltac:(lia));
 try specialize (IHp R N h ltac:(lia) ltac:(lia) ltac:(lia));try nia.
 pose proof (ExplicitCompressedCompiler.typing_fields _ _ _ _ p).
 pose proof (ExplicitCompressedCompiler.context_scope_mass _ G).
 pose proof (row_limit_covers _ _ _ _ _ e R N h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));nia.
Qed.

Theorem lift_written_bits n G s T (p:@E.typ n G s T) D H g (F:E.typ G T (𝓤 g)) :
 conversion_bits (lift_typing _ _ _ _ p D H g F)<=
 typing_size p*row_limit (typing_literals p) (typing_size p) (source_height p).
Proof.
 eapply Nat.le_trans;[apply lift_conversion_budget|apply source_sum;lia].
Qed.
Print Assumptions lift_written_bits.
