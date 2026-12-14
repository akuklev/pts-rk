(** Invert a processed, possibly converted lambda and retype its actual
    operand. EA allocates every receiver for the projections and the new
    certificate. The signed codomain comparison is available to the client. *)
From Stdlib Require Import List.
From ManuscriptFiringDomain Require Funding Firing Exposure Operand.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptConvertedOperator Require Path.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Supply.
From AgreementIntegration Require AgreementProjectedRows AgreementOpeningFrame.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Ltac carry m src name:=pose proof(m _ src)as name;rewrite ?TypedCap.paired_ren,?Body.prod_ren,?HeadGrade.label_ren,?fact_rename in name.
Local Ltac subject H:=unfold HeadGrade.subject,lam in H;rewrite ArithmeticBinaryConstructors.binary_rename in H.
Local Ltac twice v t g f:= unfold v,t,acted,Funding.spine; cbn beta iota;
 repeat rewrite (rename_term_comp _ g f).
Theorem from_children G e op arg ac dc C D ic jc s h Z
 (M:derives G(Body.models e))(raw:derives G(model(e 2)(e 3)(Succ(e 2))))
 (operator:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)op
 (HeadGrade.subject e)(HeadGrade.label e)(prod ac dc C D)(e 9)))
 (operand:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)arg s h C ic))
 (dom:derives G(fact(e 3)(Succ(e 2))Natural[ac;ic]))(cod:derives G(fact(e 3)(Succ(e 2))Natural[dc;jc]))
 (use:forall J f,moves G J f->forall p q U H K B i j k,
 AgreementProjectedRows.supply J p->AgreementOpeningFrame.opening J p q->
 derives J(TypingProgram.model U(p 7)(Succ(p 6))H)->derives J(CertificateLabels.model U K)->
 derives J(Body.stored(acted f e)(rn f op)B i j k)->
 derives J(Exposure.agreement p q(rn f(e 6))(rn f(e 12))(rn f(e 13))
 (rn f ac)(rn f dc)(rn f(e 10))B(rn f C)(rn f D))->
 derives J(Eq(rn f ic)i)->derives J(Eq(rn f jc)j)->
 derives J(Operand.held U H K(rn f(e 6))(rn f(e 7))(rn f(e 8))(rn f s)(rn f h)(rn f(e 10))i)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Funding.prepare G e _ raw M);intros J f T m res. pose(t:=Funding.spine(acted f e)T).
 eapply(Funding.projections J t _ res);intros I g mr p q H K w open0 inc.
 pose(v:=acted g t). pose proof(mr _ res)as rs;rewrite Path.resources_ren in rs.
 pose(fg:=fun j=>g(f j)). pose(mg:=Supply.join _ _ _ _ _ m mr).
 carry mg operator opr;subject opr. carry mg operand arg0;carry mg dom dn;carry mg cod cn.
 unfold fg in *.
 assert(actual:derives I(CertificateLabels.paired(v 4)(v 5)(v 0)(v 1)(v 6)(v 7)(v 8)(rn g(rn f op))
  (HeadGrade.subject v)(HeadGrade.label v)(prod(rn g(rn f ac))(rn g(rn f dc))(rn g(rn f C))(rn g(rn f D)))(v 9))).
 { unfold HeadGrade.subject,HeadGrade.label in *;twice v t g f;exact opr. }
 assert(arg0':derives I(CertificateLabels.paired(v 4)(v 5)(v 0)(v 1)(v 6)(v 7)(v 8)(rn g(rn f arg))
 (rn g(rn f s))(rn g(rn f h))(rn g(rn f C))(rn g(rn f ic))))by(twice v t g f;exact arg0).
 eapply(Firing.children I v p q _ _ H K _ _ _ _ _ _ _ _ _ _ _ rs w open0 inc actual arg0').
 - twice v t g f;exact dn.
 - twice v t g f;exact cn.
 - intros J' a ma B i j k body agreement eg eh typed.
   rewrite !ArithmeticDomainSyntax.rename_formula_comp.
   pose(mall:=Supply.join _ _ _ _ _ mg ma).
   apply(use J' _ mall (acted a p)(acted a q)(rn a(Funding.target p))(rn a H)(rn a K) B i j k
    (AgreementProjectedRows.move _ _ _ _ ma(Operand.projection w))(AgreementOpeningFrame.move_opening _ _ _ _ _ ma open0)).
   + pose proof(ma _ (Operand.six w))as sm;rewrite model_ren in sm;exact sm.
   + pose proof(ma _ (Operand.labels w))as lm;rewrite Operand.label_ren in lm;exact lm.
   + unfold Body.stored,acted in *;unfold v,t,acted,Funding.spine in body;cbn beta iota in body;
     repeat rewrite (rename_term_comp _ g f) in body;repeat rewrite (rename_term_comp _ a (fun j=>g(f j))) in body;exact body.
   + unfold v,t,acted,Funding.spine in agreement;cbn beta iota in agreement.
     repeat rewrite (rename_term_comp _ g f) in agreement;repeat rewrite (rename_term_comp _ a (fun j=>g(f j))) in agreement;exact agreement.
   + repeat rewrite rename_term_comp in eg;exact eg.
   + repeat rewrite rename_term_comp in eh;exact eh.
   + unfold v,t,acted,Funding.spine in typed;cbn beta iota in typed;
     repeat rewrite (rename_term_comp _ g f) in typed;repeat rewrite (rename_term_comp _ a (fun j=>g(f j))) in typed;exact typed.
Qed.
Print Assumptions from_children.
