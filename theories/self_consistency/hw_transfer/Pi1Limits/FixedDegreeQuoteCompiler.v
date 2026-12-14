(** The standard search is outside EA and depends only on the two original
    closed terms. Its single result fixes every wire, key and grade before
    an EA receiver or input diagram is chosen. *)
From Stdlib Require Import Arith.PeanoNat Logic.ConstructiveEpsilon.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require ProofBinaryCodec.
From Pi1Limits Require Import FixedDegreeQuoteCodec FixedDegreeQuoteCheck FixedDegreeQuoteTyping.
From Pi1Limits Require Import FixedDegreeQuote FixedDegreeQuoteNumeral.
Import StructuralCodes.

Definition finish {s A g} (j:judgment empty s A g) (t T:Term nat 0) : option(argument t T).
Proof.
 destruct (term_dec (OriginalEndpoint.forget s)t) as [subject|];[|exact None].
 destruct (term_dec (OriginalEndpoint.forget A)T) as [classifier|];[|exact None].
 exact(Some(Build_argument t T s A g subject classifier j)).
Defined.

Definition trial t T i : option(argument t T) :=
 c <- ProofBinaryCodec.ProofBinaryCodec.decode i ;;
 match c with
 | Pair s (Pair A (Pair g body)) =>
   s <- FixedDegreeQuoteCodec.read s 0 ;; A <- FixedDegreeQuoteCodec.read A 0 ;;
   g <- decode_nat g ;; row <- FixedDegreeQuoteCheck.check body 0 empty s A g ;;
   finish row t T
 | _ => None
 end.

Lemma total t T (p:@Typing.typ nat RankSorts 0 ε t T) : exists i,found(trial t T i).
Proof.
 destruct (closed_argument t T p) as [[s A g subject classifier row]].
 exists (ProofBinaryCodec.ProofBinaryCodec.encode(Pair(FixedDegreeQuoteCodec.write s)(Pair(FixedDegreeQuoteCodec.write A)(Pair(encode_nat g)(tree row))))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind].
 rewrite !FixedDegreeQuoteCodec.roundtrip,nat_roundtrip;cbn [bind].
 destruct (FixedDegreeQuoteCheck.complete _ _ _ _ _ row) as [j ->];cbn [bind];unfold finish.
 destruct term_dec;[|contradiction];destruct term_dec;[eexists;reflexivity|contradiction].
Qed.

Definition found_dec {X}(o:option X) : {found o}+{~found o}.
Proof. destruct o;[left;eexists;reflexivity|right;intros [? bad];discriminate]. Defined.
Definition value_of {X}(o:option X) (h:found o) : X.
Proof. destruct o as [v|];[exact v|exfalso;destruct h as [v bad];discriminate]. Defined.

Definition select t T (p:@Typing.typ nat RankSorts 0 ε t T) : argument t T :=
 let i := constructive_indefinite_ground_description_nat
    (fun i=>found(trial t T i)) (fun i=>found_dec(trial t T i)) (total t T p) in
 value_of (trial t T (proj1_sig i))(proj2_sig i).

(** The old source key and cap share the literal subject and labelled wires.
    All four widths can be chosen independently after selecting the constants. *)
Definition compile t T (p:@Typing.typ nat RankSorts 0 ε t T) :
 sigT (fun a:argument t T => sigT (fun size:nat => forall G b,
   derives G(Bank.models b) -> widths G b (numeral size) ->
   derives G(packet (six _ _ a)(stamp(six _ _ a)) b))).
Proof.
 pose (a:=select t T p);exists a;apply at_degree,Nat.le_refl.
Defined.

Print Assumptions select.
Print Assumptions compile.
