(** Standard truth and finite instances of the actual full-NAT translation. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics
 HSetoidSemantics HFiniteMarginSemantics FullNATInterpretation.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Countertuple Ordinals.
From FiniteArithmetic Require GraphTable.
From FiniteReflection Require Specialize.
From CutTransfer Require Ground Transfer Prefix.
From Pi1Reification Require Levels.
From Pi1Stages Require Names Instances.
From Pi1Limits Require ReverseGround.
Import FirstOrder.
Unset Implicit Arguments.
Local Open Scope nat_scope.

(** Expand both the original typing witness and the standard truth predicate. *)
Theorem from_term phi (accept:pi1_pred_sentenceb phi=true) m b (t:Term nat 0)
 (typed:@typ nat RankSorts 0 ε t (Transfer.classifier phi m b)):
 forall rho,predicate_arithmetic_denote rho phi.
Proof. exact(ReverseGround.truth phi accept m b (exist _ t typed)). Qed.

Lemma translated_scope n q m (sc:scoped n q=true):
 scoped 0 (full_nat_translation m (hfm_prefix n q))=true.
Proof.
 apply full_nat_translation_scoped. rewrite(proj2(hfm_prefix_shape n q)0),Nat.add_0_r. exact sc.
Qed.

Theorem at_level phi (accept:pi1_pred_sentenceb phi=true)(standard:Levels.truth phi) m k:
 Levels.level phi m k.
Proof.
 destruct(hfm_accepted_decompose phi accept)as(n & q & pos & -> & bd & wf & sc).
 pose(base:=fun _:nat=>FiniteModel.base k).
 apply(proj2(hfm_h_ext_scoped (FiniteModel.model k) _ 0 _ base
   (translated_scope n q m sc) ltac:(intros;lia))).
 destruct(Nat.le_gt_cases m k)as[inside|outside].
 - apply(Instances.close_prefix k m n q (ReverseGround.accurate k m q bd wf) (fun _=>0) base).
   + intros;lia.
   + intros;reflexivity.
   + apply standard.
 - destruct n;[lia|]. intros a admitted. destruct(Names.decode k m _ admitted)as[i [room _]]. lia.
Qed.

Theorem cofinal phi (accept:pi1_pred_sentenceb phi=true) m:
 (forall lower,exists k,lower<=k /\ Levels.level phi m k) <-> Levels.truth phi.
Proof.
 split;[|intros standard lower;exists lower;split;[lia|apply at_level;assumption]].
 intro levels. destruct(hfm_accepted_decompose phi accept)as(n & q & _ & -> & bd & wf & sc).
 apply Levels.all_inputs;[exact sc|]. intros xs len.
 destruct(levels (Ground.largest xs+m))as(k & large & den).
 pose(v:=fun i=>nth i xs 0). pose(rho:=fun i=>GraphTable.slot k(v i)).
 assert(room:forall i,v i+m<=k)by(intro i;unfold v;pose proof(Ground.fits xs i);lia).
 assert(names:forall i,FiniteArithmetic.Atoms.names k(rho i)(v i))
   by(intro i;apply GraphTable.named;specialize(room i);lia).
 apply(proj1(ReverseGround.accurate k m q bd wf v rho room names)).
 pose(base:=fun i=>rho(n+i)). apply(Countertuple.open_prefix k m q n base rho);[reflexivity| |].
 - intros i _ env same. apply(Ordinals.ordinal_in_domain k m env (v i)
     ltac:(specialize(room i);lia) (room i)). rewrite same;apply FiniteModel.ext,names.
 - exact(proj1(hfm_h_ext_scoped (FiniteModel.model k) _ 0 _ base
     (translated_scope n q m sc) ltac:(intros;lia))den).
Qed.

Definition finite_witness phi (accept:pi1_pred_sentenceb phi=true)(standard:Levels.truth phi) k m b :
 Transfer.closed_at(sentence_translation(Specialize.instance_at k(Prefix.stage b)(full_nat_translation m phi))) :=
 Instances.witness_at k m b phi (at_level phi accept standard m k).

Print Assumptions from_term.
Print Assumptions cofinal.
Print Assumptions finite_witness.
