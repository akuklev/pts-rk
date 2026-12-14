(** A view retains its principal classifier equation across a spine of original
    conversions. Charge the supplied equations and fields once, at their
    original typing nodes. Application additionally consumes two open_abs
    certificates when comparing the function types. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From ManuscriptSourceDecoration Require Import SourceCut SourceEquations Coherence.
From ManuscriptElaborationCost Require Import Weight Operations.

Definition raw {n} (s:Term nat n) := term (erase (untagged s)).
Definition opening {n} (B:Term nat (S n)) := 8 + 2 * raw B.
Definition app_fields {n} (A:Term nat n) (B:Term nat (S n)) (u:Term nat n) :=
 raw A+raw B+raw u+opening B.
Section Accounting.
Variable equality_fee : forall n G s t T, @E.equal n G s t T -> nat.
Fixpoint account {n G s T} (p:@E.typ n G s T) := match p with
| @E.typ_sort m _ _ _ => S (@raw m (𝓤 0))
| E.typ_variable G i _ => S (raw (Context.index G i))
| @E.typ_product m _ A _ a b F K =>
   S (@raw m (𝓤 (Nat.max (S a) b)) + raw A + account F+account K)
| E.typ_lambda _ A B _ _ _ F K P =>
   S (raw (Π A B)+raw A+raw B+account F+account K+account P)
| E.typ_application _ A B _ u F P =>
   S (raw (subst B u)+app_fields A B u+account F+account P)
| E.typ_conversion _ _ _ _ _ P e =>
   S (account P+equality_fee _ _ _ _ _ e) end.

End Accounting.
Definition supply := @account (fun n G s t T e=>cost (original_equation n G s t T e)).
Arguments supply {n G s T} p.

Definition funded_view {n} (G:Ctx nat n) (s T:Term nat n) (v:expr n) :
 view G s T v -> nat -> Prop :=
 match s as t return view G t T v -> nat -> Prop with
 | 𝓤 _ | var _ => fun V k => cost (fst V)<=k
 | Π A B => fun V k => let '(existT _ a (existT _ b (existT _ F (existT _ K (E,_))))) := V in
    cost E+raw A+supply F+supply K<=k
 | lam A t => fun V k =>
   let '(existT _ B (existT _ a (existT _ b (existT _ F (existT _ K (existT _ P (E,_))))))) := V in
    cost E+raw A+raw B+supply F+supply K+supply P<=k
 | app f u => fun V k => let '(existT _ A (existT _ B (existT _ F (existT _ P (E,_))))) := V in
    cost E+app_fields A B u+supply F+supply P<=k end.

Lemma convert_funded n G t A B v E V k : @funded_view n G t A v V k ->
 funded_view G t B v (convert_view _ _ _ _ _ _ E V) (S (k+cost E)).
Proof. destruct t; cbn [funded_view convert_view view] in *;
 repeat match goal with v:sigT _ |- _ => destruct v end;
 repeat match goal with v:(_*_)%type |- _ => destruct v end;
 cbn [fst]; rewrite trans_cost;lia. Qed.

Theorem inspect_price n G s T (p:@E.typ n G s T) :
 funded_view G s T (tag p) (inspect _ _ _ _ p) (supply p).
Proof. induction p;cbn [inspect E.typ_rect funded_view supply account fst];
 try apply convert_funded;try assumption; rewrite refl_cost;unfold raw;lia. Qed.

Fixpoint compare_height {n G s T} (p:@E.typ n G s T) := match p with
| E.typ_lambda _ _ _ _ _ _ _ _ P => S (compare_height P)
| E.typ_application _ _ _ _ _ F _ => S (compare_height F)
| E.typ_conversion _ _ _ _ _ P _ => S (compare_height P)
| _ => 1 end.
Definition envelope k h := (4000*(1+k)*(1+k))^h.
Lemma envelope_pos k h : 1<=envelope k h.
Proof. unfold envelope;pose proof (Nat.pow_nonzero (4000*(1+k)*(1+k)) h ltac:(nia));lia. Qed.
Lemma envelope_step k h : envelope k (S h)=4000*(1+k)*(1+k)*envelope k h.
Proof. reflexivity. Qed.

Definition aligned_at {n G D} (C:@corresponding n G D) k := forall i,cost (C i)<=k.
Lemma binder_alignment n G D A C k : @aligned_at n G D C k -> S (raw A)<=k ->
 aligned_at (extend_same _ G D A C) k.
Proof. intros H HA i;dependent elimination i as [fzero|fsucc i];cbn [extend_same].
 - rewrite refl_cost. change (S (raw (shift A))<=k). unfold raw,shift in *;rewrite untagged_ren,erase_ren,term_ren;lia.
 - change (cost (shifted _ _ _ (C i))<=k). rewrite shifted_price. apply H.
Qed.

Lemma absorb_lambda k z x y v : 1<=z -> x<=2+k+z -> y<=32+k -> v<=k ->
 S (x*y+v)<=4000*(1+k)*(1+k)*z.
Proof.
 intros Z X Y V;destruct z;[lia|].
 eapply Nat.le_trans with (m:=S ((2+k+S z)*(32+k)+k)).
 - apply le_n_S,Nat.add_le_mono;[apply Nat.mul_le_mono|];lia.
 - nia.
Qed.
Lemma absorb_application k z f u v : 1<=z ->
 f<=3000+100*z+202*k -> u<=1+k -> v<=k ->
 S (f*u+v)<=4000*(1+k)*(1+k)*z.
Proof.
 intros Z F U V;destruct z;[lia|].
 eapply Nat.le_trans with (m:=S ((3000+100*S z+202*k)*(1+k)+k)).
 - apply le_n_S,Nat.add_le_mono;[apply Nat.mul_le_mono|];lia.
 - nia.
Qed.

Ltac unroll_compare :=
 cbn [compare E.typ_rect];
 repeat match goal with |- context C [E.typ_rect _ _ _ _ _ _ _ ?n ?G ?s ?T ?p] =>
   let g:=context C[compare n G s T p] in change g end.
Ltac split_answer :=
 match goal with |- context[compare ?n ?G ?s ?T ?p ?D ?U ?q ?C] =>
  let eqn:=fresh "answer" in
  destruct (compare n G s T p D U q C) as [? ?] eqn:eqn end.
Ltac price_view p :=
 let H:=fresh "view_price" in pose proof (inspect_price _ _ _ _ p) as H.
Theorem compare_price n G s T (p:@E.typ n G s T) :
 forall D U (q:E.typ D s U) C k,
 supply p<=k -> supply q<=k -> aligned_at C k ->
 cost (fst (compare _ _ _ _ p _ _ q C))<=envelope k (compare_height p).
Proof.
 induction p;intros D U q C k H J M;cbn [supply account compare_height] in H |- *;
 price_view q;unroll_compare.
 - destruct (inspect _ _ _ _ q) as [V v];cbn [funded_view fst] in *.
   unfold envelope;cbn [Nat.pow];nia.
 - destruct (inspect _ _ _ _ q) as [V v];cbn [funded_view fst] in *.
   rewrite trans_cost. specialize (M i). unfold envelope;cbn [Nat.pow];nia.
 - destruct (inspect _ _ _ _ q) as [c [d [F [K [V v]]]]].
   cbn [funded_view] in view_price. cbn beta iota zeta.
   split_answer. split_answer. cbn beta iota zeta.
   repeat match goal with |- context[sort_indices ?n ?i ?j ?D] =>
     let h:=fresh "grade" in generalize (sort_indices n i j D);intro h;subst j end.
   cbv beta iota zeta delta [eq_rect_r eq_sym].
   repeat match goal with |- context C [@eq_rect _ _ _ ?v _ eq_refl] =>
     let g:=context C[v] in change g;cbv beta iota zeta end.
   cbn [fst]. unfold envelope;cbn [Nat.pow];nia.
 - destruct (inspect _ _ _ _ q) as [B' [c [d [F [K [P [V v]]]]]]].
   cbn [funded_view] in view_price. cbn beta iota zeta.
   pose proof (IHp3 _ _ P (extend_same _ _ _ _ C) k ltac:(lia) ltac:(lia)
                 (binder_alignment n G D A C k M ltac:(lia))) as child.
   split_answer. split_answer. cbn [fst] in *.
   repeat match goal with h:compare _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite h in child end.
   cbn [fst] in child. rewrite trans_cost.
   match goal with |- context[cost (pi_fields ?n ?a ?b ?A ?C ?B ?D ?l ?r)] =>
     pose proof (pi_price n a b A C B D l r) as pi end.
   rewrite refl_cost in pi;fold (@erase) (@untagged) in pi |- *;fold (@raw) in pi.
   unfold raw in H,view_price. rewrite envelope_step.
   pose proof (envelope_pos k (compare_height p3)) as positive.
   eapply Nat.le_trans;[apply le_n_S,Nat.add_le_mono_r;exact pi|].
   apply absorb_lambda;try lia. change (cost V<=k);lia.
 - destruct (inspect _ _ _ _ q) as [A' [B' [F [P [V v]]]]].
   cbn [funded_view] in view_price;unfold app_fields in H,view_price. cbn beta iota zeta.
   pose proof (IHp1 _ _ F C k ltac:(lia) ltac:(lia) M) as child.
   split_answer. split_answer.
   repeat match goal with h:compare _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite h in child end.
   cbn [fst] in child.
   match type of child with cost ?ff<=_ =>
    pose proof (codomain_price n 0 0 0 0 (untagged A) (untagged A')
                 (untagged B) (untagged B') ff) as projection;
    fold (@untagged);
    destruct (product_fields n 0 0 0 0 (untagged A) (untagged A')
                 (untagged B) (untagged B') ff) as [[[r1 r2] domain] body] eqn:fields
   end.
   cbn [snd] in projection;rewrite !open_abs_price in projection.
   change (cost (compose (instantiated n B B' u body) V)<=envelope k (S (compare_height p1))).
   rewrite trans_cost,envelope_step.
   pose proof (instantiated_price _ _ _ u body) as inst.
   eapply Nat.le_trans;[apply le_n_S,Nat.add_le_mono_r;exact inst|].
   apply absorb_application;[apply envelope_pos| | |change (cost V<=k);lia].
   + change (cost body<=3000+100*envelope k (compare_height p1)+202*k).
     match type of child with cost ?ff<=_ =>
      change (cost body<=3000+100*cost ff+100*(0+0+0+0+raw A+raw A'+raw B+raw B')+
              opening B+opening B') in projection end;lia.
   + change (1+raw u<=1+k);lia.
 - pose proof (IHp _ _ q C k ltac:(lia) J M) as child.
   split_answer. cbn [fst] in *.
   repeat match goal with h:compare _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite h in child end.
   cbn [fst] in child. measure. rewrite envelope_step.
   pose proof (envelope_pos k (compare_height p));nia.
Qed.

Corollary compare_bits n G s T (p:@E.typ n G s T) D U (q:E.typ D s U) C k :
 supply p<=k -> supply q<=k -> aligned_at C k ->
 let z:=envelope k (compare_height p) in
 bits (fst (compare _ _ _ _ p _ _ q C))<=1+96*(n+2*z+1)*z.
Proof. intros H J M;cbv zeta; eapply Nat.le_trans;[apply written|].
 pose proof (compare_price _ _ _ _ p _ _ q C k H J M);nia. Qed.
Print Assumptions compare_bits.

(** Holding both original typings fixed leaves the supplied alignment free.
    The variable branch writes that certificate into its answer. *)
Definition singleton := Context.cons ε (@𝓤 nat 0 0).
Definition newest : E.typ singleton (var fzero) (Context.index singleton fzero) :=
 E.typ_variable singleton fzero (E.wf_extend ε _ 0 (E.typ_sort ε 0 E.wf_empty)).
Fixpoint padded {n} (s:Term nat n) (k:nat) : equation s s :=
 match k with 0=>identical s | S j=>reverse (padded s j) end.
Lemma padded_cost n (s:Term nat n) k : cost (padded s k)=k+S (term s).
Proof. induction k;cbn [padded Nat.add];[apply refl_cost|rewrite sym_cost,IHk;reflexivity]. Qed.
Theorem variable_unbounded k : exists C:corresponding singleton singleton,
 k < cost (fst (compare _ _ _ _ newest _ _ newest C)).
Proof.
 exists (fun i=>padded (erase (untagged (Context.index singleton i))) k).
 change (k<cost (compose (padded (erase (untagged (Context.index singleton fzero))) k) (identical _))).
 rewrite trans_cost,padded_cost;lia.
Qed.
Print Assumptions variable_unbounded.
