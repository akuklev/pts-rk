(** Price both a full dependent cut and its particular selected Church
    endpoint. The erased cut is generated from the source Code rows.
    Functionality identifies its output with the result in another table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews ErasureFunction TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
From ManuscriptFixedSubstitute Require Endpoint Prices.
From AgreementIntegration Require AgreementRebase.
From ManuscriptPassCertificateCost Require Double Composition Hit.
From ManuscriptPricedCuts Require Cut.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation Q:=Double.ceiling.
Local Opaque ArithmeticTermTowerBounds.iterate.

Theorem erased G V H W R X K U P n m k u w B b T t d h
 (source:derives G(raw W R))(joint:derives G(six V H W R))
 (original:derives G(raw U P))(selected:derives G(six X K U P))
 (cutoff:le G k n)(operand:derives G(erases V H n u w))(family:derives G(erases V H(Succ n)B b))
 (cut:derives G(sub W R k u B T))(at_result:derives G(erases X K m T t))
 (arg:le G w(Q d))(body:le G b(Q h)):le G t(Q(Double.score d h)).
Proof.
 pose(z:=Add(Add V W)(Add X U)).
 pose(before:=ArithmeticAdditionCancellation.extend_right G(Add V W)(Add X U)).
 pose(after:=ArithmeticDigitBounds.extend_left G(Add V W)(Add X U)).
 eapply(Endpoint.construct G z V H W R n k u w B b T _);[| |exact source|exact joint|exact cutoff|exact operand|exact family|exact cut|].
 - exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)before).
 - exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _)before).
 - intros J f M L y mv raw1 six1 _ erased_cut coded.
   pose proof(mv _ original)as o;rewrite model_rename in o.
   pose proof(mv _ selected)as j;rewrite model_ren in j.
   pose proof(mv _ at_result)as result;rewrite erases_ren in result.
   pose(rfit:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G X U)after).
   pose(sfit:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G X U)after).
   pose(claim:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ o raw1
    (transitive _ _ _ _ (mv _ rfit)(ArithmeticTermTowerBounds.increasing Prices.raw J(rn f z)))
    j six1(transitive _ _ _ _ (mv _ sfit)(ArithmeticTermTowerBounds.increasing Prices.six J(rn f z)))result).
   eapply left_equality;[exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ six1 raw1 coded claim)|].
   exact(Cut.accepted J _ M _ _ _ y (rn f d)(rn f h)raw1 erased_cut(mv _ arg)(mv _ body)).
Qed.

Theorem paired G V H W R X K U P n m k u w B b T t d h
 (source:derives G(raw W R))(joint:derives G(six V H W R))
 (original:derives G(raw U P))(selected:derives G(six X K U P))
 (cutoff:le G k n)(operand:derives G(erases V H n u w))(family:derives G(erases V H(Succ n)B b))
 (cut:derives G(sub W R k u B T))(at_result:derives G(erases X K m T t))
 (arg:le G u(Q d))(body:le G B(Q h))(erased_arg:le G w(Q d))(erased_body:le G b(Q h)):
 derives G(And(Le T(Q(Double.score d h)))(Le t(Q(Double.score d h)))).
Proof. exact(and_intro _ _ _ (Cut.accepted _ _ _ _ _ _ _ _ _ source cut arg body)
 (erased G V H W R X K U P n m k u w B b T t d h source joint original selected cutoff operand family cut at_result erased_arg erased_body)). Qed.

Theorem application G V H W R X K U P n m u w B b T t base i j A D f old p q
 (source:derives G(raw W R))(joint:derives G(six V H W R))
 (original:derives G(raw U P))(selected:derives G(six X K U P))
 (operand:derives G(erases V H n u w))(family:derives G(erases V H(Succ n)B b))
 (cut:derives G(sub W R Zero u B T))(at_result:derives G(erases X K m T t))
 (arg:derives G(Composition.ticket base q u))(body:derives G(Composition.ticket base p B))
 (erased_arg:derives G(Composition.ticket base q w))(erased_body:derives G(Composition.ticket base p b)):
 let c:=Hit.whole i j A D f old p q in derives G(And(Composition.ticket base c T)(Composition.ticket base c t)).
Proof.
 pose(found:=paired G V H W R X K U P n m Zero u w B b T t _ _ source joint original selected
  (zero G n)operand family cut at_result arg body erased_arg erased_body).
 pose(pay:=Double.mono _ _ _(Composition.combine G base i j A D f old p q)).
 exact(and_intro _ _ _ (transitive _ _ _ _(and_left _ _ _ found)pay)(transitive _ _ _ _(and_right _ _ _ found)pay)).
Qed.
Print Assumptions erased.
Print Assumptions paired.
Print Assumptions application.
