(** Separate the two proved numerical searches in the EA-diagram criterion
    from the open search whose input is an arbitrary diagram inhabitant. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool NArith.NArith.
From Hw Require Import Theories Syntax Hilbert ProofCode EAInterpretation HSetSemantics.
From Pi1Reification Require Enumeration.
From CutTransfer Require Transfer.
From Pi1Limits Require FiniteCostReadCriterion.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition diagram := FiniteCostReadCriterion.diagram.
Definition stage_test index margin stage word :=
 match Enumeration.decode index with
 | Some phi=>implb (pi1_pred_sentenceb phi)
  (check_code_for TEA (Imp(diagram phi margin stage)(ea_superexp_translation phi))word)
 | None=>true end.
Definition image_test index source margin stage word :=
 match Enumeration.decode index with
 | Some phi=>implb (pi1_pred_sentenceb phi && check_code_for TEA(ea_superexp_translation phi)source)
  (check_code_for TEA(diagram phi margin stage)word)
 | None=>true end.
Definition stages := forall index margin stage,exists word,stage_test index margin stage word=true.
Definition images := forall index source,exists margin stage word,image_test index source margin stage word=true.

Theorem stage_total (classic:h_classical):stages.
Proof.
 intros idx m b;unfold stage_test;destruct(Enumeration.decode idx)as[p|];[|now exists N0].
 destruct(pi1_pred_sentenceb p)eqn:ok;[|now exists N0].
 exact(@code_checker_complete TEA _ (FiniteCostReadCriterion.at_stage classic p ok m b)).
Qed.
Theorem image_total (classic:h_classical):images.
Proof.
 intros idx src;unfold image_test;destruct(Enumeration.decode idx)as[p|];[|now exists 0,0,N0].
 destruct(pi1_pred_sentenceb p && check_code_for TEA(ea_superexp_translation p)src)eqn:both;
 [|now exists 0,0,N0].
 apply andb_true_iff in both as[ok checked].
 destruct(proj1(FiniteCostReadCriterion.cut_exact classic p ok)(@code_checker_sound TEA _ src checked))
  as[m[b pr]];exists m,b;exact(@code_checker_complete TEA _ pr).
Qed.
Theorem at_stage (build:stages) p (ok:pi1_pred_sentenceb p=true) m b:
 Provable TEA(Imp(diagram p m b)(ea_superexp_translation p)).
Proof.
 destruct(build(Enumeration.code p)m b)as[w test].
 unfold stage_test in test;rewrite Enumeration.decode_own,ok in test.
 exact(@code_checker_sound TEA _ w test).
Qed.
Theorem exact_cut (down:stages)(up:images) p (ok:pi1_pred_sentenceb p=true):
 Provable TEA(ea_superexp_translation p)<->exists m b,Provable TEA(diagram p m b).
Proof.
 split.
 - intro pr;destruct(@code_checker_complete TEA _ pr)as[src checked].
   destruct(up(Enumeration.code p)src)as[m[b[w test]]].
   unfold image_test in test;rewrite Enumeration.decode_own,ok,checked in test.
   exists m,b;exact(@code_checker_sound TEA _ w test).
 - intros[m[b pr]];exact(D_MP(at_stage down p ok m b)pr).
Qed.
Theorem criterion (down:stages)(up:images) p (ok:pi1_pred_sentenceb p=true):
 (forall m b,Transfer.closed_at(Transfer.classifier p m b)->Provable TEA(ea_superexp_translation p))<->
 (forall m b,Transfer.closed_at(Transfer.classifier p m b)->exists j k,Provable TEA(diagram p j k)).
Proof. split;intros extract m b term;apply(exact_cut down up p ok),(extract m b),term. Qed.
Print Assumptions stage_total.
Print Assumptions image_total.
Print Assumptions criterion.
