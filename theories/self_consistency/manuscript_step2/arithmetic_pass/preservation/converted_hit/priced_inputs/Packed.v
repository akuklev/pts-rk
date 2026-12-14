(** Open the particular forward proof stored in the subject result.
    The price follows that witness through reversal and table allocation. *)
From ManuscriptPricedInputs Require Private Receive.
From ManuscriptPricedSubject Require Result.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptPricedJoin Require Key.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).

Lemma open_operand G S M n v o u d Z (packet:derives G(Result.result S M n v o u(Q d)))
 (use:forall J f,moves G J f->forall w e,
 derives J(erases(rn f S)(rn f M)(rn f n)(rn f v)(rn f o))->
 derives J(erases(rn f S)(rn f M)(rn f n)(rn f u)w)->
 derives J(Edge.tree(rn f S)(rn f M)(rn f n)e(rn f o)w)->
 le J e(Q(rn f d))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply Result.read;[exact packet|];intros J f m w old new path.
 eapply Endpoint.open_answer;[exact path|];intros I g q e bill edge.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(q _ old)as co;pose proof(q _ new)as cu;rewrite erases_ren in co,cu.
 repeat rewrite ArithmeticEquality.rename_term_comp in co.
 repeat rewrite ArithmeticEquality.rename_term_comp in cu.
 unfold SignedRows.row in edge;repeat rewrite ArithmeticEquality.rename_term_comp in edge.
 change(le I e(Q(rn g(rn f d))))in bill;rewrite ArithmeticEquality.rename_term_comp in bill.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m q)(rn g w)e co cu edge bill).
Qed.

Definition consume G n u B T b v D Y o t eb d Z :=
 forall J f,moves G J f->forall U P X K w e,
 derives J(raw U P)->derives J(six X K U P)->
 derives J(Cuts.side X K U P(rn f n)(rn f u)(rn f B)(rn f T)w(rn f b))->
 derives J(Cuts.side X K U P(rn f n)(rn f v)(rn f D)(rn f Y)(rn f o)(rn f t))->
 derives J(Edge.tree X K(Succ(rn f n))(rn f eb)(rn f b)(rn f t))->
 derives J(Edge.tree X K(rn f n)(unary ESym e)w(rn f o))->
 le J (unary ESym e)(Key.cap 5(rn f d))->derives J(rename_formula f Z).

Theorem construct G W R V H A L S M F N C I n u B T b v D Y o t eb d Z
 (fm:derives G(raw W R))(fs:derives G(six V H W R))
 (am:derives G(raw A L))(asix:derives G(six S M A L))(pm:derives G(raw F N))(cm:derives G(raw C I))
 (cb:derives G(erases V H(Succ n)B b))(cd:derives G(erases V H(Succ n)D t))
 (body:derives G(Edge.tree V H(Succ n)eb b t))
 (packet:derives G(Result.result S M n v o u(Q d)))
 (pcut:derives G(Receive.cut F N u B T))(ccut:derives G(Receive.cut C I v D Y))
 (use:consume G n u B T b v D Y o t eb d Z):derives G Z.
Proof.
 eapply(open_operand G S M n v o u d Z packet);intros J f m w eu co cu arg bill.
 pose proof(m _ fm)as fm';pose proof(m _ am)as am';pose proof(m _ pm)as pm';pose proof(m _ cm)as cm'.
 rewrite model_rename in fm',am',pm',cm'.
 pose proof(m _ fs)as fs';pose proof(m _ asix)as asix';rewrite model_ren in fs',asix'.
 pose proof(m _ cb)as cb';pose proof(m _ cd)as cd';rewrite erases_ren in cb',cd'.
 pose proof(m _ body)as body';unfold Edge.tree in body';rewrite fact_rename in body'.
 pose proof(m _ pcut)as pc;pose proof(m _ ccut)as cc;unfold Receive.cut in pc,cc;rewrite fact_rename in pc,cc.
 eapply(Private.construct J(rn f W)(rn f R)(rn f V)(rn f H)(rn f A)(rn f L)(rn f S)(rn f M)
  (rn f F)(rn f N)(rn f C)(rn f I)(rn f n)(rn f u)(rn f B)(rn f T)w(rn f b)
  (rn f v)(rn f D)(rn f Y)(rn f o)(rn f t)(rn f eb)eu(rn f d)_
  fm' fs' am' asix' pm' cm' cb' cd' body' co cu arg pc cc bill).
 intros J' g q U P X K orig six0 left right bodies back paid.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite ArithmeticEquality.rename_term_comp in left.
 repeat rewrite ArithmeticEquality.rename_term_comp in right.
 repeat rewrite ArithmeticEquality.rename_term_comp in bodies.
 repeat rewrite ArithmeticEquality.rename_term_comp in back.
 rewrite ArithmeticEquality.rename_term_comp in paid.
 exact(use J' _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m q)
  U P X K(rn g w)(rn g eu)orig six0 left right bodies back paid).
Qed.
Print Assumptions construct.
