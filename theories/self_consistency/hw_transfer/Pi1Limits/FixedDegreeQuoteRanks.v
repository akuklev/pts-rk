(** Give each written product the two ranks of its *native* formation
    premises. The native functional PTS determines these uniquely,
    including in open terms and after substitution. *)
From Equations Require Import Equations.
From PTSrk Require Export Syntax Context Typing Ranks Inversions DefEq Reduction Preservation AbstractRewriting.
From PTSrk.NormalizationComplexity Require Export Morphisms.
From ManuscriptWeakHead Require Export TaggedSyntax ScopedEvaluation OriginalEndpoint.

From PTSrk.NormalizationComplexity Require Safety.

Definition ty n (G:Ctx nat n) t T := @Typing.typ nat RankSorts n G t T.
Inductive tagged : forall {n}, Ctx nat n -> Term nat n -> expr n -> Prop :=
| universe_tag {n} (G:Ctx nat n) i : tagged G (𝓤 i) (sort i)
| name_tag {n} (G:Ctx nat n) i : tagged G (var i) (variable i)
| product_tag {n} (G:Ctx nat n) A B a b S T :
    ty _ G A (𝓤 a) -> ty _ (G & A) B (𝓤 b) ->
    tagged G A S -> tagged (G & A) B T -> tagged G (Π A B) (product a b S T)
| lambda_tag {n} (G:Ctx nat n) A t S u :
    tagged G A S -> tagged (G & A) t u -> tagged G (lam A t) (abstraction S u)
| application_tag {n} (G:Ctx nat n) f t F u :
    tagged G f F -> tagged G t u -> tagged G (app f t) (application F u).
Derive Signature for tagged.

Lemma original n G t s (h:@tagged n G t s) : forget s=t.
Proof. induction h;cbn [forget];congruence. Qed.

Theorem choose n G t T (p:ty n G t T) : exists s, tagged G t s.
Proof.
 induction p.
 - exists (sort ℓ);constructor.
 - destruct IHp1 as [A left], IHp2 as [B right]. eexists; econstructor;eassumption.
 - exists(variable i);constructor.
 - destruct IHp1 as [A left], IHp2 as [b right]. eexists; econstructor;eassumption.
 - destruct IHp1 as [f left], IHp2 as [a right]. eexists; econstructor;eassumption.
 - exact IHp1.
Qed.

Lemma same_rank n G t a b (p:ty n G t (𝓤 a))(q:ty n G t (𝓤 b)) : a=b.
Proof. apply (@equiv_𝓤_inversion nat n a b);eapply uniqueness_of_typing;eassumption. Qed.

Theorem unique n G t s (p:@tagged n G t s) : forall u, tagged G t u -> s=u.
Proof.
 induction p;intros y h;dependent elimination h;try reflexivity;
 f_equal;first [eapply same_rank;eassumption|auto].
Qed.

Lemma renamed n G t s (p:@tagged n G t s) : forall m D (f:Fin n->Fin m),
 TypedRen G D f -> tagged D (rename f t) (ren f s).
Proof.
 induction p;intros m D k names;cbn [rename ren];constructor;
 first [exact (typing_rename _ _ _ _ _ names ltac:(eassumption))|
        eapply typing_rename;[apply typed_ren_lift,names|eassumption]|
        eauto using typed_ren_lift].
 exact (typing_rename _ _ _ _ _ (typed_ren_lift G D k A names) H0).
Qed.

Lemma lifted m n (G:Ctx nat m)(D:Ctx nat n) (f:Fin m->Term nat n)(v:Fin m->expr n) A :
 (forall i,tagged D (f i)(v i)) ->
 forall i, tagged (D & replace f A) (transpose f i) (lift v i).
Proof.
 intros names i;dependent elimination i as [fzero|fsucc i];[constructor|].
 eapply renamed;[apply names|apply typed_ren_shift].
Qed.

Theorem substituted n G t s (p:@tagged n G t s) : forall m D (f:Fin n->Term nat m) v,
 TypedSub G D f -> (forall i,tagged D (f i)(v i)) -> tagged D (replace f t)(sub v s).
Proof.
 induction p;intros m D k v names tags;cbn [replace sub];try apply tags;constructor;
 first [exact (typing_replace _ _ _ ltac:(eassumption) _ _ _ names)|
        eapply typing_replace;[eassumption|apply typed_sub_lift,names]|
        eauto using typed_sub_lift,lifted].
 all:try exact (typing_replace _ _ _ H0 _ _ _ (typed_sub_lift G D k A names)).
 exact (typing_replace _ _ _ H _ _ _ names).
Qed.

Lemma beta_sub n (G:Ctx nat n) A (u:Term nat n) (b:Term nat(S n)) x y :
 ty n G u A -> tagged G u x -> tagged (G & A) b y -> tagged G (b ◁ u) (single y x).
Proof.
 intros arg tag body;eapply substituted;[exact body| |].
 - exact (Safety.typed_sub_single G u A arg).
 - intros i;dependent elimination i;[exact tag|constructor].
Qed.

Lemma unchanged n (s:expr n) : ren (fun i=>i) s = s.
Proof.
 induction s;cbn [ren];try reflexivity;f_equal;try assumption;
   rewrite <- IHs2 at 2;apply ren_ext;intro i;dependent elimination i;reflexivity.
Qed.

Lemma change_domain n (G:Ctx nat n) A A' (t:Term nat(S n)) s a :
 @wf nat RankSorts n G -> ty n G A (𝓤 a) -> A →ᵝ A' ->
 tagged (G & A) t s -> tagged (G & A') t s.
Proof.
 intros wg ann step old.
 pose proof (renamed _ _ _ _ old _ _ (fun i=>i)
    (typed_ren_context_last G A A' a wg ann (rtc_in _ _ _ step))) as h.
 now rewrite rename_id, unchanged in h.
Qed.
Print Assumptions unique.
Print Assumptions beta_sub.
