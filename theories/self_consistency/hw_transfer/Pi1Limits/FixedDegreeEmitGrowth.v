(** Any fixed polynomial circuit updating a vector of physical term codes
    has a common elementary envelope for an object-arithmetic iteration. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticPolynomialTermEnvelope ArithmeticAffineIterationEnvelope
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReplacementCodeBudget ArithmeticExponentLaws
 ArithmeticBoundedWorkerLogarithm ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From Pi1Limits Require Export FixedDegreeQuoteRoom.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Local Abbreviation st:=subst_term.
Definition rate k:=ArithmeticPolynomialTermEnvelope.affine_rate k.
Definition logsize k base i:=ArithmeticAffineIterationEnvelope.value (rate k) base i.
Definition size k base i:=Exp(logsize k base i).
Definition fits k base i x:=envelope (logsize k base i) x.
Definition small_base G base:=derives G(Le(numeral 5)base).
Lemma begin G k base x (p:derives G(envelope base x)):derives G(fits k base Zero x).
Proof. apply (ArithmeticCallEnvelope.enlarge _ base);[apply ArithmeticAffineIterationEnvelope.initial|exact p]. Defined.
Lemma next_cell t k base i G sigma d
 (poly:ArithmeticBoundedWorkerLogarithm.degree t=Some d)
 (ht:ArithmeticPolynomialTermEnvelope.depth t<=k) (small:small_base G base)
 (inputs:forall j,derives G(fits k base i(sigma j))):
 derives G(fits k base (Succ i)(st sigma t)).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.step|].
 eapply ArithmeticCallEnvelope.enlarge;[eapply ArithmeticPolynomialTermEnvelope.level_gain|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticPolynomialTermEnvelope.depth_monotone,ht|].
 apply (ArithmeticPolynomialTermEnvelope.expression _ d);[exact poly| |exact inputs].
 eapply transitive;[exact small|apply ArithmeticReplacementCodeBudget.input_lower].
Defined.
Lemma see G k b i x (p:derives G(fits k b i x)):derives G(Le x (size k b i)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact p]. Defined.
Lemma mono G k b i j (p:derives G(Le i j)):derives G(Le(size k b i)(size k b j)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticAffineIterationEnvelope.monotone,p. Defined.
Definition bill h k b i := ArithmeticTermTowerBounds.iterate h (size k b i).
Lemma cost t k base n G sigma (inputs:forall j,derives G(Le(sigma j)(size k base n))):
 derives G(Le(st sigma t)(bill (ArithmeticTermTowerBounds.height t) k base n)).
Proof. apply ArithmeticTermTowerBounds.expression_bound,inputs. Defined.
Print Assumptions next_cell.
