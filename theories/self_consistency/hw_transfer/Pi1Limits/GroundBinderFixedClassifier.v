(** Keep the very same tagged target and its grade for all the refuters of a
    diagram. Only the subject, its six-rule derivation and the table allocation
    depend on the counterexample. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ElementaryArithmetic.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels OriginalEndpoint.
From ManuscriptElaborationCost Require Import TaggedPrice.
From ManuscriptPricedSubstitution Require Import Certificate Serialization WrittenSize.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Limits Require Import FixedDegreeQuoteRoom GroundDegreeReceipt.
From Pi1Limits Require FixedDegreeQuote FixedDegreeQuoteRanks GroundDegreeMarks
 GroundDegreeElaboration GroundDegreeSkeleton GroundDegreeShape GroundDegreeWireSize
 GroundBinderPolynomialBound GroundBinderCanonical GroundProofMatrix GroundProofDiagram GroundProofCostPolynomial
 GroundDegreeCases.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition written_at (t:Term nat 0) (V:expr 0) g d N :=
 exists s (j:judgment empty s V g),
 OriginalEndpoint.forget s=t /\ GroundDegreeMarks.labels ε t (ActiveLabels.select j) /\
 FixedDegreeQuote.stamp j<=d /\ GroundDegreeSkeleton.levels j<=d /\
 GroundDegreeSkeleton.instructions j<=2*N /\
 ArithmeticTreeCodes.encode(Serialization.written j)<GroundDegreeReceipt.key_limit d N (GroundDegreeSkeleton.hidden j) /\
 exists room,inhabited(forall G b,ElementaryArithmetic.ElementaryArithmetic.derives G(Bank.models b)->widths G b(ArithmeticTreeCodes.ArithmeticTreeCodes.numeral room)->ElementaryArithmetic.ElementaryArithmetic.derives G(FixedDegreeQuote.packet j d b)).

Lemma at_classifier t T V g c N
 (classifier:FixedDegreeQuoteRanks.tagged ε T V)(formed:Typed ε T (𝓤 g))
 (p:Typed ε t T)(static:GroundDegreeShape.stamp t<=c)(size:nodes t<=N):
 written_at t V g (S(c+c)) N.
Proof.
 destruct(FixedDegreeQuoteRanks.choose _ _ _ _ p)as[s tag].
 pose proof(FixedDegreeQuoteRanks.original _ _ _ _ tag)as visible.
 destruct(GroundDegreeElaboration.marked_row _ _ _ _ p empty (@wf_empty nat RankSorts)
   (fun i=>match i with end) s V g tag classifier formed)as[row [marks cap]].
 destruct(GroundDegreeSkeleton.compact _ _ _ _ _ row)as[j [keep [levels count]]].
 exists s,j;rewrite <-keep in marks;split;[exact visible|];split;[exact marks|].
 set(d:=S(c+c)).
 pose proof(proj2(GroundDegreeShape.raw _ _ static p))as interior.
 assert(lit:Rank.RankEstimate.maxRankLiteral t<=d)by(unfold d;pose proof(GroundDegreeShape.bounds t);lia).
 assert(level:GroundDegreeSkeleton.levels j<=d)by(rewrite levels;exact(cap d interior lit)).
 assert(degree:FixedDegreeQuote.stamp j<=d).
 { unfold FixedDegreeQuote.stamp;rewrite GroundDegreeReceipt.same_degree;eapply GroundDegreeMarks.label_bound;
   [exact marks|apply GroundDegreeMarks.inside_live;exact interior]. }
 rewrite visible in count;assert(small:GroundDegreeSkeleton.instructions j<=2*N)by lia.
 split;[exact degree|];split;[exact level|];split;[exact small|];split.
 - pose proof(GroundDegreeReceipt.syntax_span _ _ _ _ marks d interior lit)as ss;rewrite selected_subject in ss.
   unfold GroundDegreeReceipt.key_limit;apply WrittenSize.key_size;eapply Nat.le_trans;[apply GroundDegreeSkeleton.mass_bound|].
   apply Nat.mul_le_mono;[exact small|];unfold GroundDegreeSkeleton.field_limit.
   pose proof(Nat.mul_le_mono_l _ _ (32+2*d) size);lia.
 - destruct(FixedDegreeQuote.at_degree j d degree)as[room write];exists room;constructor;exact write.
Qed.

Theorem original phi margin stage:
 let s:=Reading.close(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi) in
 let K:=sentence_translation s in let g:=S(GroundDegreeCases.level s) in
 exists V cap (P:GroundProofCostPolynomial.poly),FixedDegreeQuoteRanks.tagged ε (Neg K) V /\
 forall top period data,
 ~GroundProofMatrix.truth(GroundBinderCanonical.matrix phi margin stage)(GroundProofDiagram.coords top period data) ->
 let N:=GroundProofCostPolynomial.run P(Nat.max top(Nat.max period data)) in
 exists t,Typed ε t(Neg K) /\ nodes t<=N /\ written_at t V g (S(cap+cap)) N.
Proof.
 intros s K g.
 assert(formed:Typed ε (Neg K)(𝓤 g)).
 { apply NegativeLogic.neg_formation,GroundDegreeCases.formation;intro i;inversion i. }
 destruct(FixedDegreeQuoteRanks.choose _ _ _ _ formed)as[V classifier].
 destruct(GroundBinderPolynomialBound.original phi margin stage)as[c [P produce]].
 exists V,c,P;split;[exact classifier|];intros top period data bad N.
 destruct(produce _ _ _ bad)as[t [ty [bound [size more]]]].
 exists t;split;[exact ty|];split;[exact size|];exact(at_classifier t (Neg K)V g c N classifier formed ty bound size).
Qed.
Print Assumptions original.
