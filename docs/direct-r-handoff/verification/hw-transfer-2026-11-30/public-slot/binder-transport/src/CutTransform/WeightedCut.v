From Equations Require Import Equations.
From Stdlib Require Import Lia Arith.PeanoNat.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From CutTransform Require Import OriginalCut.
Fixpoint hw {n G} (p:@E.wf n G):nat:=
 match p with E.wf_empty=>1|E.wf_extend _ _ _ q=>S (ht q) end
with ht {n G t A} (p:@E.typ n G t A):nat:=
 match p with
 |E.typ_sort _ i q=>S (Nat.max i (hw q))|E.typ_variable _ _ q=>S (hw q)
 |E.typ_product _ _ _ _ _ p q|E.typ_application _ _ _ _ _ p q=>S (Nat.max (ht p) (ht q))
 |E.typ_lambda _ _ _ _ _ _ p q r=>S (Nat.max (ht p) (Nat.max (ht q) (ht r)))
 |E.typ_conversion _ _ _ _ _ p q=>S (Nat.max (ht p) (he q)) end
with he {n G t v A} (p:@E.equal n G t v A):nat:=
 match p with
 |E.equal_reflexive _ _ _ p=>S (ht p)
 |E.equal_symmetric _ _ _ _ p=>S (he p)
 |E.equal_transitive _ _ _ _ _ p q|E.equal_product _ _ _ _ _ _ _ p q
 |E.equal_application _ _ _ _ _ _ _ p q|E.equal_conversion _ _ _ _ _ _ p q=>S (Nat.max (he p) (he q))
 |E.equal_beta _ _ _ _ _ _ _ p q r s=>S (Nat.max (ht p) (Nat.max (ht q) (Nat.max (ht r) (ht s))))
 |E.equal_lambda _ _ _ _ _ _ _ _ p q r=>S (Nat.max (he p) (Nat.max (he q) (ht r))) end.
Lemma layer1 r z a a0 (pos:0<r) (ha:a0<=z+r*a): S a0 <= z+r*S a.
Proof. repeat rewrite Nat.mul_succ_r;repeat match goal with |-context[Nat.max ?a ?b]=>destruct (Nat.max_spec a b) as [[? ->]|[? ->]] end;nia. Qed.
Lemma layer2 r z a a0 b b0 (pos:0<r) (ha:a0<=z+r*a) (hb:b0<=z+r*b): S (Nat.max a0 b0) <= z+r*S (Nat.max a b).
Proof. repeat rewrite Nat.mul_succ_r;repeat match goal with |-context[Nat.max ?a ?b]=>destruct (Nat.max_spec a b) as [[? ->]|[? ->]] end;nia. Qed.
Lemma layer3 r z a a0 b b0 c c0 (pos:0<r) (ha:a0<=z+r*a) (hb:b0<=z+r*b) (hc:c0<=z+r*c): S (Nat.max a0 (Nat.max b0 c0)) <= z+r*S (Nat.max a (Nat.max b c)).
Proof. repeat rewrite Nat.mul_succ_r;repeat match goal with |-context[Nat.max ?a ?b]=>destruct (Nat.max_spec a b) as [[? ->]|[? ->]] end;nia. Qed.
Lemma layer4 r z a a0 b b0 c c0 d d0 (pos:0<r) (ha:a0<=z+r*a) (hb:b0<=z+r*b) (hc:c0<=z+r*c) (hd:d0<=z+r*d): S (Nat.max a0 (Nat.max b0 (Nat.max c0 d0))) <= z+r*S (Nat.max a (Nat.max b (Nat.max c d))).
Proof. repeat rewrite Nat.mul_succ_r;repeat match goal with |-context[Nat.max ?a ?b]=>destruct (Nat.max_spec a b) as [[? ->]|[? ->]] end;nia. Qed.
Section Map.
Variable Env:forall {n m},Ctx nat n->Ctx nat m->(Fin n->Term nat m)->Type.
Fixpoint charge {n m G D s} (F:@Frames (@Env) n m G D s):nat:=
 match F with base _ _ _ _ w _ =>hw w|lift _ _ _ _ _ f=>charge f end.
Variable up:forall n m (G:Ctx nat n) (D:Ctx nat m) s A,
 Env G D s -> Env (G & A) (D & replace s A) (transpose s).
Variable rate:nat.
Variable pos:0<rate.
Variable fetch: forall n m (G:Ctx nat n) (D:Ctx nat m) s, Env G D s -> forall wd:E.wf D,
 forall i,{p:E.typ D (s i) (replace s (G !! i)) | ht p<=hw wd+rate}.
Local Definition W n G (p:@E.wf n G):=forall m D s (F:@Frames (@Env) n m G D s),{v:E.wf D|hw v<=charge F+rate*hw p}.
Local Definition T n G t A (p:@E.typ n G t A):=forall m D s (F:@Frames (@Env) n m G D s),
 {v:E.typ D (replace s t) (replace s A)|ht v<=charge F+rate*ht p}.
Local Definition Q n G t v A (p:@E.equal n G t v A):=forall m D s (F:@Frames (@Env) n m G D s),
 {w:E.equal D (replace s t) (replace s v) (replace s A)|he w<=charge F+rate*he p}.

Local Ltac arith_finish :=
 cbn [hw ht he charge replace] in *; try fold replace in *; repeat rewrite Nat.mul_succ_r;
 repeat match goal with |-context[Nat.max ?a ?b]=>destruct (Nat.max_spec a b) as [[? ->]|[? ->]] end; pose proof pos as positive_rate;nia.
Definition bounded_t n G t A (src:@E.typ n G t A):T _ _ _ _ src.
Proof. revert n G t A src;apply (ty_rect' W T Q).
 - unfold W,T,Q; intros   m D s F; dependent elimination F; match goal with w:E.wf _ |- _=>exists w;arith_finish end.
 - unfold W,T,Q; intros n G A a p Hp m D s F; dependent elimination F;[match goal with w:E.wf _ |- _=>exists w;arith_finish end|match goal with f:Frames _ _ _ _ |- _=>destruct (Hp _ _ _ f) as [ip hp] end;exists (E.wf_extend _ _ _ ip);arith_finish].
 - unfold W,T,Q; intros n G i p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; exists (E.typ_sort _ _ ip);eapply layer2;[exact pos|apply Nat.le_trans with (m:=rate*i);[replace i with (1*i) at 1 by lia;apply Nat.mul_le_mono_r;lia|lia]|exact bp].
 - unfold W,T,Q; intros n G i p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (fetch _ _ _ _ _ (current (@Env) up F) ip i) as [o bo];exists o;arith_finish.
 - unfold W,T,Q; intros n G A B a b p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; exists (E.typ_product _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G A B t a b p Hp q Hq z Hz m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; destruct (Hz _ _ _ (lift _ _ _ _ _ F)) as [iz bz]; exists (E.typ_lambda _ _ _ _ _ _ ip iq iz);eapply layer3;[exact pos|exact bp|exact bq|exact bz].
 - unfold W,T,Q; intros n G A B t u p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.typ_application _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G t A B a p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.typ_conversion _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G t A p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; exists (E.equal_reflexive _ _ _ ip);eapply layer1;[exact pos|exact bp].
 - unfold W,T,Q; intros n G t u A p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; exists (E.equal_symmetric _ _ _ _ ip);eapply layer1;[exact pos|exact bp].
 - unfold W,T,Q; intros n G t u v A p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.equal_transitive _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G A B t u a b p Hp q Hq z Hz v Hv m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; destruct (Hz _ _ _ (lift _ _ _ _ _ F)) as [iz bz]; destruct (Hv _ _ _ F) as [iv bv]; exists (E.equal_beta _ _ _ _ _ _ _ ip iq iz iv);eapply layer4;[exact pos|exact bp|exact bq|exact bz|exact bv].
 - unfold W,T,Q; intros n G A AA B BB a b p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; exists (E.equal_product _ _ _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G A AA B t u a b p Hp q Hq z Hz m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; destruct (Hz _ _ _ (lift _ _ _ _ _ F)) as [iz bz]; exists (E.equal_lambda _ _ _ _ _ _ _ _ ip iq iz);eapply layer3;[exact pos|exact bp|exact bq|exact bz].
 - unfold W,T,Q; intros n G A B t tt u uu p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.equal_application _ _ _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G t u A B a p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.equal_conversion _ _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].

Defined.
Definition bounded_e n G t v A (src:@E.equal n G t v A):Q _ _ _ _ _ src.
Proof. revert n G t v A src;apply (eq_rect' W T Q).
 - unfold W,T,Q; intros   m D s F; dependent elimination F; match goal with w:E.wf _ |- _=>exists w;arith_finish end.
 - unfold W,T,Q; intros n G A a p Hp m D s F; dependent elimination F;[match goal with w:E.wf _ |- _=>exists w;arith_finish end|match goal with f:Frames _ _ _ _ |- _=>destruct (Hp _ _ _ f) as [ip hp] end;exists (E.wf_extend _ _ _ ip);arith_finish].
 - unfold W,T,Q; intros n G i p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; exists (E.typ_sort _ _ ip);eapply layer2;[exact pos|apply Nat.le_trans with (m:=rate*i);[replace i with (1*i) at 1 by lia;apply Nat.mul_le_mono_r;lia|lia]|exact bp].
 - unfold W,T,Q; intros n G i p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (fetch _ _ _ _ _ (current (@Env) up F) ip i) as [o bo];exists o;arith_finish.
 - unfold W,T,Q; intros n G A B a b p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; exists (E.typ_product _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G A B t a b p Hp q Hq z Hz m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; destruct (Hz _ _ _ (lift _ _ _ _ _ F)) as [iz bz]; exists (E.typ_lambda _ _ _ _ _ _ ip iq iz);eapply layer3;[exact pos|exact bp|exact bq|exact bz].
 - unfold W,T,Q; intros n G A B t u p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.typ_application _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G t A B a p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.typ_conversion _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G t A p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; exists (E.equal_reflexive _ _ _ ip);eapply layer1;[exact pos|exact bp].
 - unfold W,T,Q; intros n G t u A p Hp m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; exists (E.equal_symmetric _ _ _ _ ip);eapply layer1;[exact pos|exact bp].
 - unfold W,T,Q; intros n G t u v A p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.equal_transitive _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G A B t u a b p Hp q Hq z Hz v Hv m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; destruct (Hz _ _ _ (lift _ _ _ _ _ F)) as [iz bz]; destruct (Hv _ _ _ F) as [iv bv]; exists (E.equal_beta _ _ _ _ _ _ _ ip iq iz iv);eapply layer4;[exact pos|exact bp|exact bq|exact bz|exact bv].
 - unfold W,T,Q; intros n G A AA B BB a b p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; exists (E.equal_product _ _ _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G A AA B t u a b p Hp q Hq z Hz m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ (lift _ _ _ _ _ F)) as [iq bq]; destruct (Hz _ _ _ (lift _ _ _ _ _ F)) as [iz bz]; exists (E.equal_lambda _ _ _ _ _ _ _ _ ip iq iz);eapply layer3;[exact pos|exact bp|exact bq|exact bz].
 - unfold W,T,Q; intros n G A B t tt u uu p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.equal_application _ _ _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].
 - unfold W,T,Q; intros n G t u A B a p Hp q Hq m D s F; cbn [replace];repeat rewrite replace_subst; destruct (Hp _ _ _ F) as [ip bp]; destruct (Hq _ _ _ F) as [iq bq]; exists (E.equal_conversion _ _ _ _ _ _ ip iq);eapply layer2;[exact pos|exact bp|exact bq].

Defined.
End Map.
