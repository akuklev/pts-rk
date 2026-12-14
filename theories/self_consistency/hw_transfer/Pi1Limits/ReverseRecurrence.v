(** Constructive full-matrix readback conditional on three syntactic TH
    deductions. No arithmetic graph accuracy or semantic oracle is supplied. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HNativeFullNatSyntax
 HFullNatGraphs HFullNatGraphLaws HFiniteMarginSemantics FullNATInterpretation.
From AppendixA Require FiniteModel.
From CutTransfer Require Ground Transfer.
From EqualityPatterns Require Ordinals FiniteTruth Countertuple.
From FiniteArithmetic Require Atoms GraphTable ZeroGraphs Boundary Quantifiers.
From Pi1Reflection Require Predicate StandardPart.
From Pi1Reification Require Levels.
From Pi1Comparison Require StreamTest.
From Pi1Limits Require ReverseFiniteNames ReverseFiniteSteps ReverseSmallArithmetic ReverseFiniteLayers.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Module F:=FiniteModel.

Section Proofs.
Variables (ha:Provable TH hfg_add_successor_statement)
          (hm:Provable TH hfg_mul_successor_statement)
          (he:Provable TH hfg_exp_successor_statement).
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation fits := (ReverseFiniteNames.fits k).
Local Abbreviation slot := (GraphTable.slot k).
Local Abbreviation named := (GraphTable.named k).

Lemma before i b (nb:name b (S i)): name(slot i)i /\ hss_successor M (slot i) b.
Proof.
 assert(ni:name(slot i)i) by (apply named;pose proof(fits _ _ nb);lia).
 split;[exact ni|apply(proj2(ZeroGraphs.successor_names k _ _ _ _ ni nb (fits _ _ nb)));reflexivity].
Qed.

Theorem add x y a (na:name a x) : forall b c,name b y ->
 (hfg_add M a b c <-> name c (x+y)).
Proof.
 induction y as [|i ih];intros b c nb.
 - exact(ReverseSmallArithmetic.add k x 0 a b c ltac:(lia) na nb).
 - destruct(before _ _ nb)as [ni succ].
   rewrite(ReverseFiniteSteps.add k ha a (slot i)b c succ),Nat.add_succ_r.
   split.
   + intros [r [prev next]]. exact(ReverseFiniteNames.successor_name k r c _ (proj1(ih _ _ ni)prev)next).
   + intro nc;destruct(before _ _ nc) as [nr next].
     exists(slot(x+i));split;[apply(proj2(ih _ _ ni));exact nr|exact next].
Qed.

Theorem product x y a (na:name a x):forall b c,name b y ->
 (hfg_mul M a b c <-> name c (x*y)).
Proof.
 induction y as [|i ih];intros b c nb.
 - rewrite Nat.mul_0_r. unfold hfg_mul;rewrite hns_mul_exact_syntax,ReverseFiniteLayers.product.
   unfold hns_mul_lift;split.
   + intros [_ [_ [_ [[empty _]|[_ (j & r & step & more)]]]]];[exact(ReverseFiniteNames.empty_name k c empty)|].
     exfalso;exact(proj2(ZeroGraphs.empty_named k b 0 nb)eq_refl j
       (hss_successor_member M (F.base_model k) j b step)).
   + intro nc;split;[exact(ReverseSmallArithmetic.natural k a x na)|].
     split;[exact(ReverseSmallArithmetic.natural k b 0 nb)|]. split;[exact(ReverseSmallArithmetic.natural k c 0 nc)|].
     left;split;[exact(proj2(ZeroGraphs.empty_named k c 0 nc)eq_refl)|right;exact(proj2(ZeroGraphs.empty_named k b 0 nb)eq_refl)].
 - destruct(before _ _ nb)as [ni succ].
   rewrite(ReverseFiniteSteps.product k hm a (slot i)b c succ),Nat.mul_succ_r.
   split.
   + intros [r [prev sum]]. exact(proj1(add (x*i) x r (proj1(ih _ _ ni)prev) a c na)sum).
   + intro nc. assert(nr:name(slot(x*i))(x*i))by(apply named;pose proof(fits _ _ nc);lia).
     exists(slot(x*i));split;[apply(proj2(ih _ _ ni));exact nr|apply(proj2(add _ _ _ nr a c na));exact nc].
Qed.

Theorem power x :forall b c,name b x -> (hfg_exp M b c <-> name c (2^x)).
Proof.
 induction x as [|i ih];intros b c nb.
 - unfold hfg_exp;rewrite hns_exp_exact_syntax. exact(ReverseSmallArithmetic.power k 5 0 b c ltac:(lia) ltac:(lia) nb).
 - destruct(before _ _ nb)as [ni succ]. rewrite(ReverseFiniteSteps.power k he (slot i)b c succ).
   replace (2^S i) with (2^i+2^i) by (rewrite Nat.pow_succ_r';lia).
   split.
   + intros [r [prev sum]]. pose proof(proj1(ih _ _ ni)prev) as nr;exact(proj1(add _ _ r nr r c nr)sum).
   + intro nc. assert(nr:name(slot(2^i))(2^i))by(apply named;pose proof(fits _ _ nc);lia).
     exists(slot(2^i));split;[apply(proj2(ih _ _ ni));exact nr|apply(proj2(add _ _ _ nr _ c nr));exact nc].
Qed.

Theorem tested : GraphTable.test k=true.
Proof.
 assert(rows:forall x y z o,x<=k->y<=k->z<=k->GraphTable.row k o x y z=true).
 { intros x y z o hx hy hz. unfold GraphTable.row. apply Bool.eqb_true_iff.
   apply Bool.eq_true_iff_eq. rewrite GraphTable.exact,Nat.eqb_eq.
   change (hs_template_denote M(GraphTable.args o(slot x)(slot y)(slot z))(GraphTable.template o) <->
      GraphTable.value o x y=z).
   assert(output:forall v,name(slot z)v <-> v=z).
   { intro v;unfold Atoms.names;rewrite (named z hz);split;[intro eq;apply Ordinals.ordinal_inj;now symmetry|intros ->;reflexivity]. }
   destruct o;[apply (iff_trans(add x y _ (named x hx) _ _ (named y hy)))|
               apply (iff_trans(product x y _ (named x hx) _ _ (named y hy)))|
               apply (iff_trans(power x _ _ (named x hx)))];apply output. }
 unfold GraphTable.test,GraphTable.through;apply forallb_forall;intros x hx;
 apply forallb_forall;intros y hy;apply forallb_forall;intros z hz;apply forallb_forall;intros o _.
 apply in_seq in hx,hy,hz;apply rows;lia.
Qed.
End Level.

Theorem accurate k m q (bd:bounded q)(wf:formula_wf TPred q=true): Quantifiers.accurate k m q.
Proof. exact(Boundary.checked k m q (tested k) bd wf). Qed.

Theorem tuple m b xs q (bd:bounded q)(wf:formula_wf TPred q=true)(sc:scoped(length xs)q=true)
 (term:Transfer.closed_at(Transfer.classifier(Ground.sentence xs q)m b)):
 predicate_arithmetic_denote(Ground.assignment xs)q.
Proof.
 destruct(Predicate.characteristic q (Ground.assignment xs))eqn:value;[now apply(proj1(Predicate.correct q bd _))|].
 exfalso. apply(Quantifiers.from_row m xs q (accurate _ m q bd wf) sc);[|exact(@FiniteTruth.every_level _ m b term _)].
 intro yes;apply(proj2(Predicate.correct q bd _)) in yes;congruence.
Qed.

Theorem truth phi (ok:pi1_pred_sentenceb phi=true) m b
 (term:Transfer.closed_at(Transfer.classifier phi m b)):Levels.truth phi.
Proof.
 destruct(hfm_accepted_decompose phi ok)as (n & q & pos & -> & bd & wf & sc).
 assert(all:forall v,predicate_arithmetic_denote v q).
 { intro v;pose(xs:=map(fun i=>N.to_nat(v i))(seq 0 n)).
   assert(len:length xs=n)by(unfold xs;rewrite length_map,length_seq;reflexivity).
   apply(proj1(StandardPart.standard q v)),(proj1(StreamTest.digitize n v _ (StandardPart.scope _ _ sc))).
   apply(proj2(StandardPart.standard q _)).
   apply(tuple m b xs q bd wf);[now rewrite len|unfold Ground.sentence;now rewrite len]. }
 unfold Levels.truth. clear -all;induction n;intro v;[apply all|intro x;apply IHn].
Qed.
End Proofs.
Print Assumptions tested.
Print Assumptions accurate.
Print Assumptions truth.
