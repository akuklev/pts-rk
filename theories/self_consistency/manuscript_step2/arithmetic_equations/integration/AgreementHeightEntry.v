(** Start the original tagger and the arithmetic degree pass on exactly the
    same pair, with at most the original proof height in sampled stages. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker ExplicitBinaryProofs
 ExplicitCompressedCompiler ProofBinaryCodec ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticNumeralDeductions ArithmeticSourceModelWitnesses
 ArithmeticCallSyntax ArithmeticBoundedDigitSubstitution ArithmeticLogicalDeductions.
From ManuscriptWeakHead Require Import ActiveLabels PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence SourcePass.
From ManuscriptArithmeticDecoration Require Import OriginalRows SubjectTags Storage RuleStorage.
From ManuscriptArithmeticPass Require Import PassRows RawViews PassInduction TotalPass PassFunding TowerSampling TowerFunding TowerExecution.
From ManuscriptArithmeticEquations Require Import AgreementScope AgreementBounds AgreementNames AgreementOriginalInputs.
From AgreementIntegration Require Import AgreementSourcePass AgreementTowerEntry AgreementPassLayer AgreementPassHeight.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Local Ltac pick h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Local Ltac component i h:=lazymatch i with 0=>exact(and_left _ _ _ h)|S ?j=>let r:=constr:(and_right _ _ _ h) in component j r end.
Local Ltac tail_at i h:=lazymatch i with 0=>exact h|S ?j=>let r:=constr:(and_right _ _ _ h) in tail_at j r end.
Lemma models_ren p f:rename_formula f(pass_models p)=pass_models (act(rn f)p).
Proof. unfold pass_models,old;cbn [rename_formula];rewrite PassRows.table_ren,!ArithmeticCheckerFacts.model_rename;reflexivity. Qed.
Section Quoted.
Variables (n B:nat)(t:marked n).
Let j:=stages t.
Let s:=encode_term(full(subject t)).
Let h:=encode_term(labels t).
Context (sw:n+code_size s<=B)(sl:n+code_size h<=B).
Definition task p:=TowerExecution.result p (numeral n)(literal s)(literal h).
Lemma task_ren p f:rename_formula f(task p)=task(act(rn f)p).
Proof. unfold task;rewrite result_ren,ArithmeticCallSyntax.numeral_rename,!literal_ren;reflexivity. Qed.
Definition setup_inputs p:=And(pass_models p)(And(Le(scope_width B)(seed p))(Le(numeral j)(height p))).
Lemma setup_ren p f:rename_formula f(setup_inputs p)=setup_inputs(act(rn f)p).
Proof. unfold setup_inputs,scope_width;cbn [rename_formula];rewrite models_ren,!ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma from_sample G p z start L (F:derives G(room p z start))(X:derives G(setup_inputs p))
 (sched:derives G(schedule(with_ledger p z L)))(samples0:derives G(samples stride z L(height p))):derives G(task p).
Proof.
 assert(last:derives G(Le(numeral j)(height p))) by pick X.
 eapply(with_sample stride _ _ _ _ _ _ samples0 last);intros J f m a cost digit _;rewrite task_ren.
 pose proof(m _ X)as X1;rewrite setup_ren in X1.
 pose proof(m _ F)as F1;rewrite room_ren in F1.
 pose proof(m _ sched)as S1;rewrite schedule_ren in S1.
 eapply(open_original J a);intros K g v y Y _;rewrite task_ren.
 pose proof(v _ X1)as X2;rewrite setup_ren in X2.
 pose proof(v _ F1)as F2;rewrite room_ren in F2.
 pose proof(v _ S1)as S2;rewrite schedule_ren in S2.
 pose proof(v _ digit)as D;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in D.
 rewrite !ArithmeticCallSyntax.numeral_rename in D.
 pose(q:=act(rn g)(act(rn f)(with_ledger p z L))).
 pose (base:=and_left _ _ _ X2).
 assert(bg:derives K(background q)) by (unfold background;apply and_intro;[component 0 base|apply and_intro;[component 1 base|apply and_intro;[component 2 base|apply and_intro;[component 3 base|apply and_intro;[component 4 base|apply and_intro;[tail_at 5 base|exact S2]]]]]]).
 unfold task. eapply (TowerExecution.deliver K q _ _ _ _ _ Y).
 - component 1 base.
 - eapply ArithmeticOrderDeductions.transitive;[exact(v _ cost)|tail_at 7 F2].
 - apply (run_marked n t B j sw sl (Nat.le_refl j)).
   unfold position;apply and_intro;[exact bg|apply and_intro;[pick X2|apply and_intro;[pick X2|]]].
   apply and_intro;[eapply ArithmeticOrderDeductions.transitive;[exact(v _ cost)|component 4 F2]|].
   apply and_intro;assumption.
Defined.
Theorem from_tower G p z start (F:derives G(room p z start))(X:derives G(setup_inputs p)):derives G(task p).
Proof.
 eapply ex_elim;[exact (TowerFunding.construct _ _ _ _ F)|].
 unfold shift_formula;rewrite task_ren.
 match goal with |- derives (?A::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A) end.
 pose proof(m _ X)as X1;rewrite setup_ren in X1.
 pose proof(m _ F)as F1;rewrite room_ren in F1.
 eapply from_sample;[exact F1|exact X1|eapply and_right,and_right,ArithmeticLogicalDeductions.here|
 eapply and_left,and_right,ArithmeticLogicalDeductions.here].
Defined.
End Quoted.

Theorem from_original J q z start H b c n (G:Ctx nat n) s T
 (parsed:ProofBinaryCodec.decode b=Some c)(valid:ExplicitBinaryProofs.proof_check b=true)
 (claim:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment G s T)) :
 let p:=ExplicitCompressedCompiler.accepted_derivation c (AgreementSourcePass.accepted b c parsed valid) n G s T claim in
 let B:=ProofBinaryCodec.bitlength b in let Q:=numeral(tree_cap B) in
 derives J(pass_models q)->derives J(room q z start)->derives J(SubjectTags.model (Storage.ceiling Q) H)->
 derives J(Le(scope_width B)(seed q))->derives J(Le(numeral(stages(marked_source p)))(height q))->
 (RuleStorage.ready J Q H (literal c) (literal (OriginalRows.wire p))(literal(OriginalRows.labels_of p)) *
 derives J(TowerExecution.result q (numeral n)(literal(OriginalRows.wire p))(literal(OriginalRows.labels_of p))))%type.
Proof.
 intros p B Q models funds tagger space layers.
 pose proof(ExplicitCompressedCompiler.accepted_quote c (AgreementSourcePass.accepted b c parsed valid) n G s T claim) as eqc.
 change (ExplicitProofChecker.quote_typing p=c) in eqc.
 assert(small:code_size c<=B)by(unfold B;pose proof(ProofBinaryCodec.decoded_size b c parsed);lia).
 split.
 - pose proof(fit_order _ _ _ (fit_literal J B c small))as paid.
   rewrite <-eqc in paid |- * at 1;exact (OriginalRows.quoted _ _ _ _ p J _ H tagger paid).
 - destruct(input_sizes _ _ _ _ p)as [sw sl];rewrite eqc in sw,sl.
   unfold OriginalRows.wire in sw|-*;rewrite <- (marked_tag _ _ _ _ p) in sw |- *.
   apply (from_tower n B (marked_source p) ltac:(lia) ltac:(unfold OriginalRows.labels_of in sl;lia) J q z start funds).
   unfold setup_inputs;apply and_intro;[exact models|apply and_intro;[exact space|]].
   exact layers.
Defined.
Print Assumptions from_original.
