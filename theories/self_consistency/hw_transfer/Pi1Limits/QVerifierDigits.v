(** A proof is a single integer pairing its radix with a string of digits.
    The least significant digit is line zero. The terminal quotient is one.
    Each digit commits the assertion, rule number, rule arguments and pointers. *)
From Stdlib Require Import Lists.List NArith.NArith Lia.
From Pi1Limits Require Import QVerifierPrefix.
Import ListNotations.
Local Open Scope N_scope.
Unset Implicit Arguments.

Record entry := Entry { assertion:N; instruction:nat; arguments:list N; references:list N }.
Definition vector := fold_right pairing 0.
Definition reason e := pairing (N.of_nat(instruction e))
                        (pairing (vector(arguments e)) (vector(references e))).
Definition digit_of e := pairing (assertion e) (reason e).
Lemma vector_inj xs ys : vector xs=vector ys -> xs=ys.
Proof.
 revert ys;induction xs as [|a xs IH];intros [|b ys];try reflexivity;
 cbn [vector fold_right];intro eqn.
 - unfold pairing in eqn;nia.
 - unfold pairing in eqn;nia.
 - apply pairing_injective in eqn as [-> rest];f_equal;apply IH,rest.
Qed.
Lemma digit_inj e f : digit_of e=digit_of f -> e=f.
Proof.
 destruct e as [a i u v], f as [b j x y];intro eqn.
 apply pairing_injective in eqn as [aa rr];apply pairing_injective in rr as [ii vv].
 apply pairing_injective in vv as [uu vv];cbn in *.
 apply Nat2N.inj in ii;apply vector_inj in uu,vv;now subst.
Qed.

Definition radix es := N.succ (fold_right (fun e d=>N.max (digit_of e) d) 1 es).
Fixpoint digits d es := match es with
 | [] => 1 | e::rest => digits d rest*d+digit_of e end.
Definition packed es := pairing (radix es) (digits (radix es) es).
Definition fits d es := Forall (fun e => digit_of e<d) es.
Lemma radix_fits es : fits (radix es) es /\ 1<radix es.
Proof.
 unfold fits,radix;induction es as [|e es [IH room]];[split;[constructor|reflexivity]|].
 cbn [fold_right];pose proof(N.le_max_l (digit_of e)
 (fold_right (fun x d=>N.max(digit_of x)d) 1 es)).
 pose proof(N.le_max_r (digit_of e) (fold_right (fun x d=>N.max(digit_of x)d) 1 es)).
 split;[constructor;[lia|eapply Forall_impl;[|exact IH];cbn;intros;lia]|lia].
Qed.
Lemma next_digit d e es (room:digit_of e<d) :
 digits d (e::es) mod d=digit_of e /\ digits d (e::es)/d=digits d es.
Proof.
 cbn [digits];rewrite N.add_comm;split.
 - rewrite N.mod_add by lia;apply N.mod_small,room.
 - rewrite N.div_add by lia;rewrite N.div_small by lia;lia.
Qed.
Lemma digits_positive d es : 1<d -> 0<digits d es.
Proof. induction es;cbn [digits];intros;nia. Qed.
Lemma decode_unique d xs ys : 1<d -> fits d xs -> fits d ys ->
 digits d xs=digits d ys -> xs=ys.
Proof.
 revert ys;induction xs as [|e xs IH];intros [|f ys] room fx fy same;try reflexivity.
 - cbn [digits] in same;pose proof(digits_positive d ys room);nia.
 - cbn [digits] in same;pose proof(digits_positive d xs room);nia.
 - inversion fx;inversion fy;subst.
   destruct(next_digit d e xs ltac:(assumption)) as [m q].
   destruct(next_digit d f ys ltac:(assumption)) as [m' q'].
   rewrite same,m' in m;rewrite same,q' in q;apply digit_inj in m.
   f_equal;[symmetry;exact m|apply IH;auto].
Qed.
Theorem packed_injective xs ys : packed xs=packed ys -> xs=ys.
Proof.
 intro H;apply pairing_injective in H as [rad word].
 destruct(radix_fits xs) as [fx room];destruct(radix_fits ys) as [fy _].
 rewrite <-rad in fy,word;apply(decode_unique (radix xs));assumption.
Qed.

(** Polynomial in the largest external tape parameter. The initial quotient
    of the run is itself a remainder of the supplied trace dividend. *)
Theorem trace_bound radix0 word dividend modulus q B :
 q*modulus+word=dividend -> dividend<=B -> radix0<=B ->
 pairing radix0 word <= (2*B)*(2*B)+B+1.
Proof. unfold pairing;intros;nia. Qed.

Print Assumptions packed_injective.
Print Assumptions trace_bound.
