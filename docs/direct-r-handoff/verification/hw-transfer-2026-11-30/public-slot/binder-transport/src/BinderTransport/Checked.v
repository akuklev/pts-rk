From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes ProofBinaryCodec
  ElementaryArithmeticSyntax ElementaryArithmetic.
From CutTransform Require Import OriginalCut CheckedCut WeightedCut FastCode InputPrice Serial NumeralCut Ground.
From BinderTransport Require Import Transport.
Local Abbreviation enc:=ArithmeticTreeCodes.encode.

Definition height (r e p:code):=S (enc r) + S (S (enc e)) * enc p.
Definition ceiling r e p:=Serial.serial (FastCode.UCode.cap (height r e p)).
Definition receipt c j r e p:=accepts c j /\ enc c<=ceiling r e p /\ ProofBinaryCodec.encode c<=ceiling r e p.
Lemma pay c r e p (h:FastCode.UCode.d c<=FastCode.UCode.cap (height r e p)):
    enc c<=ceiling r e p /\ ProofBinaryCodec.encode c<=ceiling r e p.
Proof.
  split; eapply Nat.le_trans; [apply Serial.raw|apply Serial.mono,h|apply Serial.binary|apply Serial.mono,h].
Qed.

Lemma input_t n G t T c (h:accepts c (@K.TypingJudgment n G t T)):
    ht (read c _ h)<=enc c.
Proof.
  pose (p:=read c _ h:E.typ G t T).
  pose proof (InputPrice.roundtrip _ _ h) as eq. change (C.quote_typing p=c) in eq.
  rewrite <-eq at 2. apply (proj1 (proj2 InputPrice.all_input)).
Qed.
Lemma input_e n G x y T c (h:accepts c (@K.EqualityJudgment n G x y T)):
    he (read c _ h)<=enc c.
Proof.
  pose (p:=read c _ h:E.equal G x y T).
  pose proof (InputPrice.roundtrip _ _ h) as eq. change (C.quote_equality p=c) in eq.
  rewrite <-eq at 2. apply (proj2 (proj2 InputPrice.all_input)).
Qed.

Section Source.
Context {n m} {G:Ctx nat n} {A R:Term nat n} {a rgrade}
        (xs:suffix (S n) m) (r e p:code)
        (hr:accepts r (K.TypingJudgment G R (𝓤 rgrade)))
        (heq:accepts e (K.EqualityJudgment G A R (𝓤 a))).
Local Definition formation:=read _ _ hr:E.typ G R (𝓤 rgrade).
Local Definition edge:=read _ _ heq:E.equal G A R (𝓤 a).
Local Definition right:=E.wf_extend _ _ _ formation.
Local Definition back:=E.equal_symmetric _ _ _ _ edge.
Local Lemma budget x: x<=enc p -> hw right+rate back*x<=height r e p.
Proof.
  unfold height,right,back,rate. cbn [hw he].
  pose proof (input_t _ _ _ _ _ hr). pose proof (input_e _ _ _ _ _ _ heq).
  unfold formation,edge. nia.
Qed.

Definition typing_code {t T} (hp:accepts p (K.TypingJudgment (extend xs (G & A)) t T)):=
  C.quote_typing (proj1_sig (move_t right back xs (read _ _ hp))).
Theorem typing_ok t T hp:receipt (@typing_code t T hp) (K.TypingJudgment (extend xs (G & R)) t T) r e p.
Proof.
  split; [apply C.typing_quotation_checked|apply pay].
  pose (out:=move_t right back xs (read _ _ hp)).
  assert (small:ht (proj1_sig out)<=height r e p).
  { eapply Nat.le_trans; [exact (proj2_sig out)|apply budget,input_t]. }
  exact (proj2 (proj1 (proj1 (proj2 FastCode.UCode.all_codes) _ _ _ _ _ _ small))).
Qed.

Definition equality_code {t u T} (hp:accepts p (K.EqualityJudgment (extend xs (G & A)) t u T)):=
  C.quote_equality (proj1_sig (move_e right back xs (read _ _ hp))).
Theorem equality_ok t u T hp:receipt (@equality_code t u T hp) (K.EqualityJudgment (extend xs (G & R)) t u T) r e p.
Proof.
  pose (out:=move_e right back xs (read _ _ hp)). split.
  - destruct (proj2 (proj2 C.quotation_complete) _ _ _ _ _ (proj1_sig out)) as [claim ok].
    split; [exact claim|apply ok; reflexivity].
  - apply pay. assert (small:he (proj1_sig out)<=height r e p).
    { eapply Nat.le_trans; [exact (proj2_sig out)|apply budget,input_e]. }
    exact (proj2 (proj1 (proj1 (proj2 (proj2 FastCode.UCode.all_codes) _ _ _ _ _ _ _ small)))).
Qed.
End Source.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
       ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition limit r e p:=
  let h:=Add (Succ r) (Mul (Succ (Succ e)) p) in
  Exp (Mul (numeral 32) (Exp (Mul (numeral 2) (Exp (Mul (numeral 9) (Succ h)))))).
Lemma price_value v r e p:term_value v (limit r e p)=Serial.serial (FastCode.UCode.cap
    (S (term_value v r)+S (S (term_value v e))*term_value v p)).
Proof.
  unfold limit. cbn [term_value]. rewrite !numeral_value.
  unfold Serial.serial, FastCode.UCode.cap.
  replace 512 with (2^9) by reflexivity. replace 4 with (2^2) by reflexivity.
  rewrite !Nat.pow_mul_r. reflexivity.
Qed.
Definition assertion c j r e p:=And (NumeralCut.assertion c j)
  (And (Le (numeral (enc c)) (limit (numeral (enc r)) (numeral (enc e)) (numeral (enc p))))
       (Le (numeral (ProofBinaryCodec.encode c)) (limit (numeral (enc r)) (numeral (enc e)) (numeral (enc p))))).
Lemma ground_le k r e p
    (h:k<=Serial.serial (FastCode.UCode.cap (S r+S (S e)*p))):
    derives [] (Le (numeral k) (limit (numeral r) (numeral e) (numeral p))).
Proof.
  pose (v:=fun i=>match i with 0=>k|1=>r|2=>e|_=>p end).
  assert (ok:term_value v (Var 0)<=term_value v (limit (Var 1) (Var 2) (Var 3))).
  { rewrite price_value. exact h. }
  exact (Ground.le_yes [] v (Var 0) (limit (Var 1) (Var 2) (Var 3)) ok).
Defined.
Local Opaque Serial.serial FastCode.UCode.cap ArithmeticTreeCodes.encode ProofBinaryCodec.encode.
Local Opaque NumeralCut.assertion limit.
Definition ground c j r e p (ok:receipt c j r e p):derives [] (assertion c j r e p).
Proof.
  destruct ok as [tree [raw binary]]. apply and_intro; [exact (NumeralCut.ground_tree c j tree)|apply and_intro].
  - exact (ground_le (enc c) (enc r) (enc e) (enc p) raw).
  - exact (ground_le (ProofBinaryCodec.encode c) (enc r) (enc e) (enc p) binary).
Defined.
Print Assumptions typing_ok.
Print Assumptions equality_ok.
Print Assumptions ground.
