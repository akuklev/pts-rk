(** From an ordinary EA proof to actual positive PTS specializations. Each
    finite H quantifier is handled at its literal carrier and cutoff. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From Hw Require Import Theories Syntax Hilbert HInterpretation HFiniteMarginSemantics
 HSetoidSemantics FullNATInterpretation EAInterpretation ArithmeticSemantics.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From FiniteArithmetic Require Quantifiers Atoms GraphTable Boundary.
From FiniteReflection Require Diagram Specialize.
From CutTransfer Require Transfer Prefix.
From EqualityPatterns Require Standard.
From Pi1Reflection Require StandardPart.
From Pi1Stages Require Names.
Import FirstOrder.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Module F := AppendixA.FiniteModel.

Lemma close_prefix k m n q (exact_matrix:Quantifiers.accurate k m q) :
 forall v rho, (forall i,v i+m<=k) -> (forall i,Atoms.names k(rho i)(v i)) ->
 predicate_arithmetic_denote(fun i=>N.of_nat(v i))(hfm_prefix n q) ->
 hs_formula_denote(F.model k)rho(full_nat_translation m(hfm_prefix n q)).
Proof.
 induction n as [|n ih];intros v rho fit named arithmetic.
 - exact(proj2(exact_matrix v rho fit named)arithmetic).
 - intros a admitted.
   destruct(Names.decode k m _ admitted)as [i [bound same]].
   pose(v':=fun j=>match j with 0=>i|S t=>v t end).
   apply(ih v' (hs_extend (F.model k)a rho)).
   + intros [|j];[exact bound|apply fit].
   + intros [|j];[exact same|apply named].
   + specialize(arithmetic(N.of_nat i)).
     rewrite <-ea_superexp_translation_standard in arithmetic|-*.
     exact(proj1(formula_denote_ext (extend_valuation (N.of_nat i)(fun j=>N.of_nat(v j)))(fun j=>N.of_nat(v' j)) _ ltac:(intros [|j];reflexivity))arithmetic).
Qed.

Theorem at_level k m n q (positive:0<n)(sc:scoped n q=true)
 (agreement:Quantifiers.accurate k m q)
 (source:Provable TEA(StandardPart.flat(hfm_prefix n q))):
 Diagram.T.den k 0(full_nat_translation m(hfm_prefix n q)).
Proof.
 pose(base:=fun _:nat=>F.base k).
 assert(wf:scoped 0(full_nat_translation m(hfm_prefix n q))=true).
 { apply full_nat_translation_scoped;rewrite(proj2(hfm_prefix_shape n q) 0),Nat.add_0_r;exact sc. }
 apply(proj2(hfm_h_ext_scoped (F.model k) _ 0 _ base wf (fun i h=>False_rect _ (Nat.nlt_0_r i h)))).
 destruct(Nat.le_gt_cases m k)as [fits|out].
 - apply(close_prefix k m n q agreement (fun _=>0) base);[intros;lia|intros;reflexivity|].
   apply(proj1(StandardPart.standard _ _)),Standard.sound,source.
 - destruct n;[lia|]. intros a admitted;destruct(Names.decode k m _ admitted)as [i [space _]];lia.
Qed.

Definition witness_at k m b phi (truth:Diagram.T.den k 0(full_nat_translation m phi)):
 Transfer.closed_at(sentence_translation(Specialize.instance_at k(Prefix.stage b)(full_nat_translation m phi))).
Proof.
 apply DirectRTheorem7.Theorem7.effective_deduction.
 exact(proj1(Diagram.report k _ _ 0 0 0 nil (Nat.le_max_r _ _) ltac:(cbn;lia)) truth).
Defined.

Definition full phi (ok:pi1_pred_sentenceb phi=true)
 (source:Provable TEA(StandardPart.flat phi)) k m b (graphs:GraphTable.test k=true):
 Transfer.closed_at(sentence_translation(Specialize.instance_at k(Prefix.stage b)(full_nat_translation m phi))).
Proof.
 apply witness_at.
 destruct(hfm_accepted_decompose phi ok)as (n & q & pos & -> & bounds & wf & sc).
 apply(at_level k m n q pos sc (Boundary.checked k m q graphs bounds wf) source).
Defined.

Definition order_bounded n q (pos:0<n)(sc:scoped n q=true)(core:Quantifiers.core q)
 (source:Provable TEA(StandardPart.flat(hfm_prefix n q))) k m b :=
 witness_at k m b _ (at_level k m n q pos sc (Quantifiers.correspondence k m q core) source).

Print Assumptions at_level.
Print Assumptions full.
Print Assumptions order_bounded.
