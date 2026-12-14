From Equations Require Import Equations.
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes FiniteCodeFragments PositiveNormalizationSyntaxBounds ExplicitJudgments ExplicitProofChecker ExplicitRuleCodes.
From CutTransform Require Import OriginalCut WeightedCut WeightedSingle.
Module UCode.
Fixpoint d (c:code):nat:=match c with Atom _=>0|Pair l r=>S (Nat.max (d l) (d r)) end.
Fixpoint tm {n} (t:Term nat n):nat:=match t with
 |𝓤 i=>S i|var _=>1|Π a b|lam a b=>S (Nat.max (tm a) (tm b))
 |app a b=>S (Nat.max (tm a) (tm b)) end.
Fixpoint cm {n} (G:Ctx nat n):nat:=match G with ε=>1|G & A=>S (Nat.max (cm G) (tm A)) end.
Lemma tm_ren {n m} (f:Fin n->Fin m) t:tm (rename f t)=tm t.
Proof. revert m f;induction t;intros;cbn [rename tm];rewrite ?IHt1,?IHt2;reflexivity. Qed.
Lemma replace_tm {n} (t:Term nat n):forall m (s:Fin n->Term nat m) b,1<=b->(forall i,tm (s i)<=b)->tm (replace s t)<=tm t+b.
Proof.
 induction t as [n g|n A I B J|n i|n A I B J|n A I B J];intros m s b b1 h;cbn [replace tm];try lia.
 - pose proof (I _ s b b1 h);assert (hb:forall i,tm (transpose s i)<=b).
   { intro i;dependent elimination i as [fzero|fsucc j];[exact b1|change (tm (shift (s j))<=b);unfold shift;rewrite tm_ren;apply h]. }
   pose proof (J _ _ b b1 hb);lia.
 - specialize (h i);lia.
 - pose proof (I _ s b b1 h);assert (hb:forall i,tm (transpose s i)<=b).
   { intro i;dependent elimination i as [fzero|fsucc j];[exact b1|change (tm (shift (s j))<=b);unfold shift;rewrite tm_ren;apply h]. }
   pose proof (J _ _ b b1 hb);lia.
 - pose proof (I _ s b b1 h);pose proof (J _ s b b1 h);lia.
Qed.
Lemma tm_pos {n} (t:Term nat n):1<=tm t.
Proof. destruct t;cbn [tm];lia. Qed.
Lemma tm_sub {n} (t:Term nat (S n)) a:tm (subst t a)<=tm t+tm a.
Proof. apply replace_tm;[apply tm_pos|intro i;dependent elimination i as [fzero|fsucc j];[apply Nat.le_refl|apply tm_pos]]. Qed.
Lemma context_length {n} (G:Ctx nat n):n<=cm G.
Proof. induction G;cbn [cm];lia. Qed.
Lemma lookup_tm {n} (G:Ctx nat n) i:tm (G !! i)<=cm G.
Proof. induction G as [|k G I A];[dependent elimination i|]. dependent elimination i as [fzero|fsucc j].
 - change (tm (shift A)<=S (Nat.max (cm G) (tm A)));unfold shift;rewrite tm_ren;lia.
 - change (tm (shift (G !! j))<=S (Nat.max (cm G) (tm A)));unfold shift;rewrite tm_ren;specialize (I j);lia. Qed.
Lemma dsize c:d c<=code_size c.
Proof. induction c;cbn [code_size d];lia. Qed.
Lemma dn i:d (encode_nat i)<=2*i+1.
Proof. eapply Nat.le_trans;[apply dsize|apply PositiveNormalizationSyntaxBounds.nat_code_value_bound]. Qed.
Lemma dt {n} (t:Term nat n):d (encode_term t)<=4*n+8*(tm t+1).
Proof. induction t as [n g|n A I B J|n i|n A I B J|n A I B J];cbn [encode_term d tm];
 try pose proof (dn g);try (pose proof (dn (fin_number i));pose proof (fin_number_bound i));lia. Qed.
Module X:=ContextLookupCodes.ContextLookupCodes.
Lemma dg {n} (G:Ctx nat n):d (X.encode_ctx G)<=8*(n+cm G+1).
Proof. induction G;cbn [X.encode_ctx X.extend_code X.empty_code d cm];try pose proof (dt t);lia. Qed.
Definition cap k:=512^(S k).
Lemma cap_step k:cap (S k)=512*cap k.
Proof. unfold cap;rewrite Nat.pow_succ_r';reflexivity. Qed.
Lemma cap_big k:S k<=cap k.
Proof. induction k;[unfold cap;cbn;lia|rewrite cap_step;lia]. Qed.
Definition wg {n} (G:Ctx nat n) c k:=cm G<=cap k /\ d c<=cap k.
Definition tg {n} (G:Ctx nat n) (t A:Term nat n) c k:=wg G c k /\ tm t<=cap k /\ tm A<=cap k.
Definition eg {n} (G:Ctx nat n) (t u A:Term nat n) c k:=tg G t A c k /\ tm u<=cap k.


Local Ltac pull :=
 repeat match goal with H:_ /\ _ |- _=>destruct H end;
 cbn [tm cm] in *.
Local Ltac amount :=
 repeat first [progress cbn [tm cm] |
  match goal with |-context [d (encode_nat ?i)] => let h:=fresh in pose proof (dn i) as h; let z:=fresh in set (z:=d (encode_nat i)) in *;clearbody z end |
  match goal with |-context [d (encode_term ?t)] => let h:=fresh in pose proof (dt t) as h; let z:=fresh in set (z:=d (encode_term t)) in *;clearbody z end |
  match goal with |-context [d (X.encode_ctx ?D)] => let h:=fresh in pose proof (dg D) as h; let z:=fresh in set (z:=d (X.encode_ctx D)) in *;clearbody z end |
  match goal with |-context [tm (subst ?t ?u)] => let h:=fresh in pose proof (tm_sub t u) as h; let z:=fresh in set (z:=tm (subst t u)) in *;clearbody z end
 ];cbn [cm tm] in *.
Local Ltac finish := cbn [cm tm] in *;
 repeat match goal with H:context[tm (subst ?t ?u)] |- _ =>
  let hh:=fresh in pose proof (tm_sub t u) as hh;let z:=fresh in set (z:=tm (subst t u)) in *;clearbody z end;
 cbn [tm cm] in *;lia.
Lemma fork a b pad budget:a+S pad<=budget -> b+S pad<=budget -> S (Nat.max a b)+pad<=budget.
Proof. lia. Qed.
Local Ltac leaves :=
 lazymatch goal with
 | |- S (Nat.max _ _)+_<=_ =>apply fork;leaves
 | _ =>amount;finish end.
Local Ltac costs := repeat split;
 first [match goal with |- ?a <= ?b => rewrite <-(Nat.add_0_r a) at 1 end;leaves|finish].
Local Opaque cap.
Lemma all_codes :
 (forall n G (p:@E.wf n G) k,hw p<=k->wg G (C.quote_context p) k) /\
 (forall n G t A (p:@E.typ n G t A) k,ht p<=k->tg G t A (C.quote_typing p) k) /\
 (forall n G t u A (p:@E.equal n G t u A) k,he p<=k->eg G t u A (C.quote_equality p) k).
Proof.
 apply E.certificate_induction.
 - idtac "case". intros   [|k] hk;cbn [hw ht he] in hk;[lia|].
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A a p Hp [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G i p Hp [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G i p Hp [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   pose proof (lookup_tm G i);pose proof (fin_number_bound i).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A B a b p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A B t a b p Hp q Hq z Hz [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   specialize (Hz k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A B t u p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G t A B a p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G t A p Hp [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G t u A p Hp [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G t u v A p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A B t u a b p Hp q Hq z Hz v Hv [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   specialize (Hz k ltac:(lia)).
   specialize (Hv k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A AA B BB a b p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A AA B t u a b p Hp q Hq z Hz [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   specialize (Hz k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G A B t tt u uu p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
 - idtac "case". intros n G t u A B a p Hp q Hq [|k] hk;cbn [hw ht he] in hk;[lia|].
   specialize (Hp k ltac:(lia)).
   specialize (Hq k ltac:(lia)).
   unfold eg,tg,wg in *;pull;pose proof (cap_big k);rewrite cap_step.
   pose proof (context_length G).
   cbn [C.quote_context C.quote_typing C.quote_equality C.node K.encode_instance K.encode_judgment K.conclusion K.encode_list K.fields d].
   costs.
Qed.
End UCode.
Print Assumptions UCode.all_codes.
