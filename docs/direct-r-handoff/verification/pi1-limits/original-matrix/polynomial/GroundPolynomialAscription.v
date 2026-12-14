(** Independent statement at the original arithmetic syntax and PTS typing
    judgment. The cap and polynomial are fixed before all three inputs. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Limits Require GroundBinderPolynomialBound GroundBinderWindowPolynomial GroundBinderPoly
 GroundBinderWindow GroundDegreeShape GroundDegreeMarks GroundProofMatrix GroundProofCostPolynomial.
Import DirectRKernel.Core Structural NegativeLogic Codes FirstOrder.
Unset Implicit Arguments.

Definition body g q : formula 3 :=
 let top:=variable(fsucc(fsucc fzero)) in let period:=variable(fsucc fzero) in let data:=variable fzero in
 implication(Reading.test top period data zero g)(Reading.read top period data zero q).

Theorem original_monomial phi margin stage :
 let B:=body (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi) in
 exists (c:nat) (P:GroundProofCostPolynomial.poly), forall top period data:nat,
 ~GroundProofMatrix.truth B (fin_match data (fin_match period (fin_match top (fun _:Fin 0=>0)))) ->
 let M:=Nat.max top (Nat.max period data) in let N:=GroundProofCostPolynomial.run P M in
 exists t:Term nat 0,
 @typ nat RankSorts 0 ε t (Neg(sentence_translation(universal(universal(universal B))))) /\
 GroundDegreeShape.stamp t<=c /\ nodes t<=N /\
 N<=GroundProofCostPolynomial.run P 1*(S M)^GroundProofCostPolynomial.degree P /\
 exists l,GroundDegreeMarks.labels ε t l /\ GroundDegreeMarks.lambda_max l<=S(c+c) /\
 code_size(encode_term(full(subject l)))+code_size(encode_term(PassMachine.labels l))
 <=2*(32+4*S(c+c)+2*N)*N.
Proof. exact(GroundBinderPolynomialBound.original phi margin stage). Qed.

Theorem term_and_labels phi margin stage :
 let B:=body (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi) in
 exists (c:nat) (P:GroundProofCostPolynomial.poly), forall top period data:nat,
 ~GroundProofMatrix.truth B (fin_match data (fin_match period (fin_match top (fun _:Fin 0=>0)))) ->
 let M:=Nat.max top (Nat.max period data) in
 let A:=GroundProofCostPolynomial.run P 1*(S M)^GroundProofCostPolynomial.degree P in
 exists (t:Term nat 0) l,
 @typ nat RankSorts 0 ε t (Neg(sentence_translation(universal(universal(universal B))))) /\
 GroundDegreeShape.stamp t<=c /\ nodes t<=A /\ GroundDegreeMarks.labels ε t l /\
 GroundDegreeMarks.lambda_max l<=S(c+c) /\
 code_size(encode_term(full(subject l)))+code_size(encode_term(PassMachine.labels l))
 <=2*(32+4*S(c+c)+2*A)*A.
Proof.
 intros B; destruct(original_monomial phi margin stage) as[c[P provide]].
 exists c,P; intros top period data bad M A.
 destruct(provide top period data bad)as[t[ty[stamp[size[mon[l[typed[rank wire]]]]]]]].
 exists t,l;split;[exact ty|];split;[exact stamp|].
 split;[exact(Nat.le_trans _ _ _ size mon)|];split;[exact typed|];split;[exact rank|].
 eapply Nat.le_trans;[exact wire|]. apply Nat.mul_le_mono;[|exact mon].
 apply Nat.mul_le_mono_l,Nat.add_le_mono_l,Nat.mul_le_mono_l,mon.
Qed.

Print Assumptions GroundBinderWindowPolynomial.priced.
Print Assumptions GroundBinderPoly.compile.
Print Assumptions GroundBinderPolynomialBound.matrix.
Print Assumptions GroundBinderPolynomialBound.original.
Print Assumptions original_monomial.
Print Assumptions term_and_labels.
