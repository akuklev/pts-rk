(** Eliminate the reconstructed middle witness from the input bound. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular SourceEquations Coherence Substitution TaggedEquality.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice.

Lemma span_rename m (s:expr m) : forall n (f:Fin m->Fin n),span (ren f s)=span s.
Proof. induction s;intros;cbn [span ren];congruence. Qed.
Lemma span_substitute m (s:expr m) : forall n (f:Fin m->expr n) k,
 1<=k -> (forall i,span (f i)<=k) -> span (sub f s)<=span s*k.
Proof.
 induction s;intros j rho k K H;cbn [sub span];
 try specialize (IHs1 _ rho k K H);
 try specialize (IHs2 _ rho k K H);
 try (specialize (IHs2 _ (lift rho) k K);assert (L:forall i,span (lift rho i)<=k) by
  (intro i;dependent elimination i as [fzero|fsucc i];cbn [lift fin_match span];[exact K|rewrite span_rename;apply H]); specialize (IHs2 L));
 try match goal with i:Fin _ |- _ => specialize (H i) end;nia.
Qed.
Lemma span_single n (s:expr (S n)) (u:expr n) : span (single s u)<=span s*(1+span u).
Proof. apply span_substitute;[lia|intro i;dependent elimination i as [fzero|fsucc i];cbn [fin_match span];lia]. Qed.

Definition changed_tag n G A A' a t T e F p :
 tag (@change n G A A' a t T e F p)=tag p :=
 eq_sym (snd (compare _ _ _ _ p _ _ (change e F p)
 (extend_comparison _ G G A A' (corresponding_self _ G) (original_equation _ _ _ _ _ e)))).

(** Every charged field below occurs in the original equality or a supplied
    typing premise. A beta leaf pays once for the written substitution. *)
Fixpoint source_fields {n G s t T} (e:@E.equal n G s t T) := match e with
| E.equal_reflexive _ _ _ p => span (tag p)
| E.equal_symmetric _ _ _ _ d | E.equal_conversion _ _ _ _ _ _ d _ => source_fields d
| E.equal_transitive _ _ _ _ _ l r => Nat.max (source_fields l) (source_fields r)
| E.equal_beta _ _ _ _ _ _ _ F _ P Q =>
  8+span (tag F)+span (tag P)+span (tag Q)+span (tag P)*(1+span (tag Q))
| E.equal_product _ _ _ _ _ a b l r => 32+a+b+source_fields l+source_fields r
| E.equal_lambda _ _ _ _ _ _ _ _ l r _ => 4+source_fields l+source_fields r
| E.equal_application _ _ _ _ _ _ _ l r => 1+source_fields l+source_fields r end.

Theorem endpoint_price n G s t T (e:@E.equal n G s t T) :
 span (tag (left (ends e)))<=source_fields e /\
 span (tag (right (ends e)))<=source_fields e /\ payload e<=source_fields e.
Proof.
 induction e;cbn [ends left right tag span payload source_fields] in *;try lia.
 - pose proof (snd (beta_tags _ _ _ _ _ _ t2 t3 _ (cut_t t3 t2))) as V.
   rewrite <-V. pose proof (span_single _ (tag t2) (tag t3));lia.
 - rewrite changed_tag;lia.
 - rewrite changed_tag;lia.
 - destruct (apart (proof (classifier (ends e1)))) as [[a F][b K]].
   cbn [left right tag span];lia.
Qed.

Corollary source_tagged_bits n G s t T (e:@E.equal n G s t T) L R X Y
 (p:E.typ L s X) (q:E.typ R t Y) CL CR :
 let z := ceiling (source_fields e) (height e) in
 bits (tagged_equality _ _ _ _ _ e _ _ _ _ p q CL CR)<=1+96*(n+2*z+1)*z.
Proof.
 cbv zeta; eapply Nat.le_trans;[apply written|].
 destruct (endpoint_price _ _ _ _ _ e) as [Lprice [Rprice inputs]].
 rewrite (snd (compare _ _ _ _ (left (ends e)) _ _ p CL)) in Lprice.
 rewrite (snd (compare _ _ _ _ (right (ends e)) _ _ q CR)) in Rprice.
 pose proof (tagged_price _ _ _ _ _ e _ _ _ _ p q CL CR (source_fields e) inputs Lprice Rprice);nia.
Qed.
Print Assumptions source_tagged_bits.
