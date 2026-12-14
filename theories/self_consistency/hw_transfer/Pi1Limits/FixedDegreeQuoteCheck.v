(** A standard witness selector must return data even though original
    typing lives in Prop. Check finite decorated derivation trees at their
    prescribed judgment, and keep the reconstructed proof in Type. *)
From Stdlib Require Import Arith.PeanoNat Logic.Eqdep_dec.
From Pi1Limits Require Import FixedDegreeQuoteCodec.
Import StructuralCodes NativeProofCodes.NativeProofCodes.

Definition install {n D s A g} (j:@judgment n D s A g) t B h : option(judgment D t B h).
Proof.
 destruct (expr_dec s t) as [->|];[|exact None].
 destruct (expr_dec A B) as [->|];[|exact None].
 destruct (Nat.eq_dec g h) as [->|];[exact(Some j)|exact None].
Defined.
Lemma install_ok n D s A g (j:@judgment n D s A g) : found(install j s A g).
Proof.
 unfold install;destruct expr_dec;[|contradiction];destruct expr_dec;[|contradiction];
 destruct Nat.eq_dec;[|contradiction].
 rewrite (UIP_dec (@expr_dec n) e eq_refl),(UIP_dec (@expr_dec n) e0 eq_refl),(UIP_dec Nat.eq_dec e1 eq_refl).
 eexists;reflexivity.
Qed.

Definition header {n} a b (A:expr n) (B:expr(S n)) :=
 Pair (encode_nat a)(Pair(encode_nat b)(Pair(write A)(write B))).

Fixpoint tree {n D s T g} (j:@judgment n D s T g) : code :=
 match j with
 | ax_sort _ i => Pair(Atom CSort)(encode_nat i)
 | ax_var _ i => Pair(Atom CVar)(encode_nat(fin_number i))
 | ax_product _ a b A B => Pair(Atom CProduct)(header a b A B)
 | intro_abs _ a b A s B body => Pair(Atom CAbstraction)(Pair(header a b A B)(Pair(write s)(tree body)))
 | elim_app _ a b A B f u op arg => Pair(Atom CApplication)(Pair(header a b A B)
             (Pair(Pair(write f)(write u))(Pair(tree op)(tree arg))))
 | @convert _ _ t A B g old eqn => Pair(Atom CConversion)(Pair(write A)(Pair(encode_equality(proj1_sig eqn))(tree old)))
 end.

Definition fields {X} n (c:code) (k:forall a b,expr n -> expr(S n) -> option X) :=
 match c with
 | Pair a (Pair b (Pair A B)) =>
    a <- decode_nat a ;; b <- decode_nat b ;; A <- read A n ;; B <- read B (S n) ;; k a b A B
 | _ => None
 end.
Lemma fields_ok {X} n a b A B k :
 @fields X n (header a b A B) k = k a b A B.
Proof. unfold fields,header;rewrite !nat_roundtrip,!roundtrip;reflexivity. Qed.

Fixpoint check (c:code) n (D:telescope n) s T g : option(judgment D s T g) :=
 match c with
 | Pair(Atom CSort)i => i <- decode_nat i ;; install (ax_sort D i) s T g
 | Pair(Atom CVar)i => i <- decode_nat i ;; j <- decode_fin n i ;; install (ax_var D j) s T g
 | Pair(Atom CProduct)h => fields n h (fun a b A B => install (ax_product D a b A B) s T g)
 | Pair(Atom CAbstraction)(Pair h (Pair t child)) => fields n h (fun a b A B =>
   t <- read t (S n) ;; p <- check child (S n)(extend D A a)t B b ;;
   install (intro_abs D a b A t B p) s T g)
 | Pair(Atom CApplication)(Pair h (Pair(Pair f u)(Pair op arg))) => fields n h (fun a b A B =>
   f <- read f n ;; u <- read u n ;;
   p <- check op n D f (product a b A B)(rank a b) ;; q <- check arg n D u A a ;;
   install (elim_app D a b A B f u p q) s T g)
 | Pair(Atom CConversion)(Pair A (Pair e old)) =>
   A <- read A n ;; e <- decode_equality e n ;; eqn <- edge e A T ;;
   p <- check old n D s A g ;; Some(convert p eqn)
 | _ => None
 end.

Lemma complete n D s T g (j:@judgment n D s T g) : found(check(tree j)n D s T g).
Proof.
 induction j;cbn [tree check];rewrite ?nat_roundtrip,?fields_ok,?roundtrip,?equality_roundtrip;cbn [bind].
 - rewrite fin_roundtrip;apply install_ok.
 - apply install_ok.
 - apply install_ok.
 - destruct IHj as [p ->];apply install_ok.
 - destruct IHj1 as [p ->], IHj2 as [q ->];apply install_ok.
 - destruct (edge_ok _ _ _ c) as [eqn ->], IHj as [p ->];eexists;reflexivity.
Qed.
Print Assumptions complete.
