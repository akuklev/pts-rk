(** Agreement on the unmodified binary fields supplied by Target.instance.
    The guard can be constructed for any successful query before deciding
    whether the parsed source is a proof of the required judgment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Machine Observation Run.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Dictionary.
From DirectLoops Require Import Bound Slice.
From DirectSymbolic Require Import Compare Laws Words.
Import Core CommonCodes Structural FiniteTables ListNotations.
Fixpoint value (xs:list bool) := match xs with []=>0 |b::r=>
 (if b then 2^(length r) else 0)+value r end.
Lemma fold_value xs : forall a,fold_left digit_value xs a=a*(2^length xs)+value xs.
Proof.
 induction xs as [|b xs IH];intro a;[cbn;lia|].
 cbn [fold_left];rewrite IH;unfold digit_value;destruct b;cbn [length value Nat.pow];nia.
Qed.
Lemma ceiling xs : value xs < 2^length xs.
Proof. induction xs as [|b xs IH];[cbn;lia|];destruct b;cbn [value length Nat.pow];lia. Qed.
Lemma digits_correct n : value(digits n)=n.
Proof. pose proof (digits_value n) as H;rewrite fold_value in H;lia. Qed.
Definition canonical (xs:list bool) := xs=[] \/ exists r,xs=true::r.
Lemma starts p : forall r,exists s,digits_pos p r=true::s.
Proof. induction p;intros;cbn;eauto. Qed.
Lemma standard n : canonical(digits n).
Proof. unfold digits;destruct(N.of_nat n);[left;reflexivity|right;apply starts]. Qed.
Lemma shorter_value xs ys : canonical ys -> length xs<length ys -> value xs<value ys.
Proof.
 intros [->|[r ->]] len;[cbn in len;lia|].
 pose proof(ceiling xs). assert(2^length xs<=2^length r) by (apply Nat.pow_le_mono_r;cbn in len;lia).
 cbn [value];lia.
Qed.
Definition spec (s:order)(xs ys:list bool) := match s with
 |shorter=>length xs<length ys |longer=>length ys<length xs
 |same_le=>length xs=length ys /\ value xs<=value ys
 |same_gt=>length xs=length ys /\ value ys<value xs end.
Lemma ordered xs : forall ys,spec(compare_words xs ys)xs ys.
Proof.
 induction xs as [|a xs IH];intros [|b ys];try (cbn;lia).
 specialize(IH ys). cbn [compare_words];destruct(compare_words xs ys);
 cbn [spec] in IH;cbn [advance];destruct a,b;cbn [spec length value Bool.eqb];
 try destruct IH as [L V];try rewrite L in *;pose proof(ceiling xs);pose proof(ceiling ys);try rewrite L in *;lia.
Qed.
Definition guard p w := answer(digits p)(digits w).
Theorem exact p w : guard p w =ᵝ if Nat.leb p w then Top else Bottom.
Proof.
 unfold guard;etransitivity;[apply correct|].
 pose proof(ordered(digits p)(digits w)) as H.
 destruct(compare_words(digits p)(digits w));cbn [spec] in H;
 [apply (shorter_value _ _ (standard w)) in H|apply(shorter_value _ _ (standard p)) in H|destruct H as [_ H]|destruct H as [_ H]];
 rewrite !digits_correct in H;destruct(Nat.leb_spec0 p w);cbn;try reflexivity;lia.
Qed.
Definition quant (A:closed_term) := Π Run.cell(Arrow(Shape.G V0)(lift_closed A)).
Lemma specialize_word f t A (F:Typed ε f(quant A)) :
 Typed ε (app(app f(Run.quote t))(Shape.provide t)) A.
Proof.
 pose proof(tApp F (Run.quote_typed t)) as X.
 unfold Shape.G in X;rewrite subst_arrow,subst_app,!subst_closed,subst_V0,!lift_closed_zero in X.
 exact(arrow_application _ _ _ _ _ X (Shape.provided t)).
Qed.
Lemma rank p w : Typed ε (guard p w)(𝓤 1).
Proof.
 apply specialize_word. apply (specialize_word _ _ (quant(𝓤 1)) Compare.ranked).
Qed.
Theorem real_call op p w (H:accepts(Bound.test op)p w=true) : Typed ε top_proof (guard p w).
Proof.
 apply Bound.input_bound in H. eapply tConv;[apply top_inhabited|apply rank|].
 symmetry;pose proof(exact p w) as E;rewrite (proj2(Nat.leb_le p w) H) in E;exact E.
Qed.
Theorem over_bound p w : w<p -> guard p w =ᵝ Bottom.
Proof. intro H;pose proof(exact p w) as E;rewrite (proj2(Nat.leb_gt p w) H) in E;exact E. Qed.
Print Assumptions exact.
Print Assumptions rank.
Print Assumptions real_call.
Print Assumptions over_bound.
