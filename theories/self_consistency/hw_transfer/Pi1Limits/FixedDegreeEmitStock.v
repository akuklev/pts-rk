(** Select one common decoration of the actual functional R domain for
    zero and successor. Both operators have their original native types. *)
From Stdlib Require Import Logic.ConstructiveEpsilon Arith.PeanoNat.
From PTSrk Require Import -(notations) Context.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations.
From Pi1Limits Require Import FixedDegreeQuoteCompiler FixedDegreeQuoteCheck FixedDegreeQuoteCodec
 FixedDegreeQuoteTyping FixedDegreeQuoteRanks.
Import StructuralCodes.

Record stock : Type := Stock {
 dom:expr 0; z:expr 0; s:expr 0;
 dom_source:forget dom=Codes.Domain;zero_source:forget z=Codes.zero;succ_source:forget s=Codes.successor;
 zero_row:judgment empty z dom 3;
 succ_row:judgment empty s (product 3 3 dom (ren fsucc dom)) 4 }.

Lemma available : inhabited stock.
Proof.
 destruct (choose _ _ _ _ Foundations.domain_formation) as [A ann].
 destruct (choose _ _ _ _ Foundations.zero_typed) as [v zv].
 destruct (choose _ _ _ _ Foundations.successor_typed) as [f sf].
 assert(emp:aligned ε empty) by (intros i;inversion i).
 pose proof (FixedDegreeQuoteRanks.renamed _ _ _ _ ann _ _ fsucc (typed_ren_shift _ Codes.Domain)) as up.
 pose proof (Typing.weakening Ranks.RankSorts _ _ Codes.Domain Foundations.domain_formation) as wu.
 pose (pr:=product_tag ε _ _ 3 3 A (ren fsucc A) Foundations.domain_formation wu ann up).
 destruct (elaborate _ _ _ _ Foundations.zero_typed _ wf_empty emp _ _ _ zv ann Foundations.domain_formation) as [j].
 destruct (elaborate _ _ _ _ Foundations.successor_typed _ wf_empty emp _ _ 4 sf pr
    (typ_Π 3 3 4 Foundations.domain_formation wu eq_refl)) as [q].
 constructor;exact(Stock A v f (original _ _ _ _ ann)(original _ _ _ _ zv)(original _ _ _ _ sf)j q).
Qed.

Definition assemble A v f (j:judgment empty v A 3)(q:judgment empty f (product 3 3 A (ren fsucc A))4) : option stock.
Proof.
 destruct (term_dec (forget A) Codes.Domain) as [e|];[|exact None].
 destruct (term_dec (forget v) Codes.zero) as [h|];[|exact None].
 destruct (term_dec (forget f) Codes.successor) as [k|];[|exact None].
 exact(Some(Stock A v f e h k j q)).
Defined.
Definition trial i :=
 c <- ProofBinaryCodec.ProofBinaryCodec.decode i ;;
 match c with
 | Pair A (Pair v (Pair f (Pair j q))) =>
   A <- read A 0 ;; v <- read v 0 ;; f <- read f 0 ;;
   j <- FixedDegreeQuoteCheck.check j 0 empty v A 3 ;;
   q <- FixedDegreeQuoteCheck.check q 0 empty f (product 3 3 A (ren fsucc A))4 ;;
   assemble A v f j q
 | _ => None end.

Lemma total : exists i,found(trial i).
Proof.
 destruct available as [[A v f e h k j q]].
 exists(ProofBinaryCodec.ProofBinaryCodec.encode(Pair(write A)(Pair(write v)(Pair(write f)(Pair(tree j)(tree q)))))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind].
 rewrite !roundtrip;cbn [bind].
 destruct (complete _ _ _ _ _ j) as [j' ->],(complete _ _ _ _ _ q) as [q' ->].
 cbn [bind];unfold assemble;destruct term_dec;[|contradiction];destruct term_dec;[|contradiction];
 destruct term_dec;[eexists;reflexivity|contradiction].
Qed.
Definition constants : stock :=
 let i:=constructive_indefinite_ground_description_nat _ (fun i=>found_dec(trial i)) total in
 value_of (trial(proj1_sig i))(proj2_sig i).
Print Assumptions constants.
