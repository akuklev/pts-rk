(** A closed algebra for the raw Church tree must use a carrier at U0.
    Substitution of a normal element of such a carrier cannot create a
    beta redex. Consequently a unary operation can identify two distinct
    elements only if it is constant on the carrier. *)
From Stdlib Require Import Arith.PeanoNat Lia Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions AbstractRewriting DefEq Reduction.
From PTSrk.NormalizationComplexity Require Import Normalization Greedy.
From PTSrk.Combinatory Require Import NativeCanonicity.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
Import Core CommonCodes Structural NativeCanonicity.NativeCanonicity.

Definition inert {n} (t:Term nat n) := forall A b,t<>lam A b.

Lemma reduct t T : Typed ε t T ->
 exists u, t =ᵝ u /\ Normal u /\ Typed ε u T.
Proof.
 intros H;destruct (normalization_in_TOWER t T H) as [u [_ [red [N [U _]]]]].
 exists u;split;[apply def_equiv_prop;exists u;split;[exact red|reflexivity]|auto].
Qed.

Lemma carrier A : Typed ε A (𝓤 0) -> exists h,A =ᵝ 𝓤 h.
Proof.
 intros H;destruct(reduct _ _ H) as [u [E [N U]]].
 dependent elimination u as [𝓤 r|Π X B|var i|lam X b|app f x].
 - now exists r.
 - apply Π_inversion in U as [a [b [c [R [_ [_ V]]]]]].
   apply equiv_𝓤_inversion in V;change (c=Nat.max(S a)b) in R;lia.
 - dependent elimination i.
 - apply λ_inversion in U as [r [B [_ [_ V]]]].
   exfalso;eapply product_not_sort;symmetry;exact V.
 - apply app_inversion in U as [A0 [B [F _]]]. exfalso.
   eapply (normal_nonlambda_not_function f ε A0 B);[intros i;dependent elimination i| | |exact F].
   + intros v S;apply(N(app v x));constructor;exact S.
   + intros X b eq;subst;apply(N(subst b x));constructor.
Qed.

Lemma element A x : Typed ε A (𝓤 0) -> Typed ε x A -> inert x.
Proof.
 intros H T B b eq;subst x. apply λ_inversion in T as [r [C [_ [_ E]]]].
 destruct (carrier A H) as [h F]. eapply product_not_sort;transitivity A;[symmetry|];eassumption.
Qed.

Lemma inert_rename {m n} (f:Fin m->Fin n)(x:Term nat m) :
 inert x -> inert(rename f x).
Proof. destruct x;unfold inert;cbn;intros;try discriminate;exfalso;eapply H;reflexivity. Qed.

Lemma normal_test {n} (t:Term nat n) : Normal t -> normalb t=true.
Proof.
 induction t;intro N;cbn [normalb];auto.
 all: repeat rewrite andb_true_iff;repeat split.
 all: try solve [apply IHt1;intros u H;eapply N; solve [constructor;exact H]].
 all: try solve [apply IHt2;intros u H;eapply N; solve [constructor;exact H]].
 destruct t1;try reflexivity;exfalso;eapply N;apply step_beta.
Qed.
Lemma renamed_test {m} (t:Term nat m) : forall n (f:Fin m->Fin n),
 normalb(rename f t)=normalb t.
Proof. induction t;intros;cbn;try reflexivity;try now rewrite IHt1,IHt2.
 rewrite IHt1,IHt2;destruct t1;reflexivity. Qed.

Lemma replaced_test {m} (t:Term nat m) : forall n (f:Fin m->Term nat n),
 (forall i,normalb(f i)=true /\ inert(f i)) -> normalb(replace f t)=normalb t.
Proof.
 induction t;intros n' f' V;cbn.
 - reflexivity.
 - rewrite IHt1,IHt2;auto. intros i;dependent elimination i;cbn.
   + split;[reflexivity|intros A b;discriminate].
   + unfold shift;rewrite renamed_test;split;[apply V|apply inert_rename,V].
 - apply V.
 - rewrite IHt1,IHt2;auto. intros i;dependent elimination i;cbn.
   + split;[reflexivity|intros A b;discriminate].
   + unfold shift;rewrite renamed_test;split;[apply V|apply inert_rename,V].
 - rewrite IHt1,IHt2;auto. destruct t1;try reflexivity;cbn.
   destruct (f' f) eqn:E;try reflexivity;exfalso;eapply (proj2(V f));exact E.
Qed.
Lemma normal_replace {m n} (t:Term nat m) (f:Fin m->Term nat n) :
 Normal t -> (forall i,Normal(f i) /\ inert(f i)) -> Normal(replace f t).
Proof.
 intros N V;unfold Normal;apply normalb_sound;rewrite replaced_test;[apply normal_test,N|].
 intro i;split;[apply normal_test|];apply V.
Qed.

Lemma shift_injective {n}(a b:Term nat n) : shift a=shift b -> a=b.
Proof. intro H;apply (f_equal (fun t=>subst t (𝓤 0))) in H;now rewrite !substitute_shift in H. Qed.

(** Equality of substituted syntax forces equality at every used slot. *)
Lemma context_kernel {m} (t:Term nat m) : forall n k (f g:Fin m->Term nat n)(p q:Fin m->Term nat k),
 (forall i,f i=g i -> p i=q i) -> replace f t=replace g t -> replace p t=replace q t.
Proof.
 induction t;intros n' k f' g p q K E;cbn in *;try reflexivity.
 - injection E as D B;f_equal;[eapply IHt1;eauto|].
   eapply IHt2;[|exact B]. intros i;dependent elimination i;cbn;[reflexivity|].
   intro eq;f_equal;apply K,shift_injective,eq.
 - apply K,E.
 - injection E as D B;f_equal;[eapply IHt1;eauto|].
   eapply IHt2;[|exact B]. intros i;dependent elimination i;cbn;[reflexivity|].
   intro eq;f_equal;apply K,shift_injective,eq.
 - injection E as D B;f_equal;[eapply IHt1|eapply IHt2];eauto.
Qed.

Theorem collision A f x y : Typed ε A (𝓤 0) -> Typed ε f (Arrow A A) ->
 Typed ε x A -> Typed ε y A -> ~x =ᵝ y -> app f x =ᵝ app f y ->
 forall z w:closed_term,app f z =ᵝ app f w.
Proof.
 intros H F X Y distinct hit z w.
 destruct(reduct _ _ F) as [nf [E [N T]]].
 assert (lambda:exists D b,nf=lam D b).
 { destruct nf;try solve [exfalso;eapply (normal_nonlambda_not_function _ ε A (shift A));
      [intros i;dependent elimination i|exact N|intros D b;discriminate|exact T]].
   eexists; eexists; reflexivity. }
 destruct lambda as [D [b ->]].
 assert (body:Normal b) by (intros u R;apply(N(lam D u));constructor;assumption).
 assert (expand:forall v:closed_term,app f v =ᵝ subst b v).
 { intro v;transitivity (app(lam D b)v);[apply beta_app;[exact E|reflexivity]|apply beta_contract]. }
 destruct(reduct _ _ X) as [x' [Ex [Nx Tx]]];destruct(reduct _ _ Y) as [y' [Ey [Ny Ty]]].
 assert (bn:forall a:closed_term, Normal a -> inert a -> Normal(subst b a)).
 { intros a Na Ia;apply normal_replace;[exact body|]. intros i;dependent elimination i as [fzero|fsucc j];[split;assumption|dependent elimination j]. }
 assert (same:subst b x'=subst b y').
 { apply normal_equiv_equal;[apply bn;auto;eapply element;eassumption|apply bn;auto;eapply element;eassumption|].
   transitivity (app f x');[symmetry;apply expand|]. transitivity (app f x);[apply beta_app;[reflexivity|symmetry;exact Ex]|].
   transitivity (app f y);[exact hit|]. transitivity (app f y');[apply beta_app;[reflexivity|exact Ey]|apply expand]. }
 transitivity (subst b z);[apply expand|]. transitivity (subst b w);[|symmetry;apply expand].
 assert (literal:subst b z=subst b w).
 { eapply context_kernel;[|exact same]. intros i;dependent elimination i as [fzero|fsucc j];[|dependent elimination j].
   cbn;intro eq;exfalso;apply distinct;transitivity x';[exact Ex|rewrite eq;symmetry;exact Ey]. }
 rewrite literal;reflexivity.
Qed.
Print Assumptions carrier.
Print Assumptions collision.
