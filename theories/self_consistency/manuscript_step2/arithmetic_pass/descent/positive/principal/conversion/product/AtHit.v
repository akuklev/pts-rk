(** Open the physical hit after the recursive operator and operand passes.
    The original operator may itself have been an application. *)
From Stdlib Require Import List.
From ManuscriptFiringDomain Require Endpoint Exposure Operand.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptArithmeticPass Require DegreeProgram PassRows LinkFunction.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Supply.
From AgreementIntegration Require AgreementProjectedRows AgreementOpeningFrame.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation env:=(nat->term). Local Abbreviation rn:=rename_term.
Definition registers (e:env) A b a d marks j:=match j with
 |10=>A|11=>b|12=>a|13=>d|14=>marks|_=>e j end.
Definition cut (e:env) u b x:=fact(e 3)(Succ(e 2))Substitute[Zero;u;b;x].
Theorem from_link G e V T degree key arg F L u v x y ac dc C D ic jc Z
 (M:derives G(Body.models e))(raw:derives G(model(e 2)(e 3)(Succ(e 2))))
 (pass:derives G(DegreeProgram.table V(e 2)(e 3)T))
 (hit:derives G(DegreeProgram.link V T degree F L u v x y(Succ Zero)))
 (fn:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key F L(prod ac dc C D)(e 9)))
 (argrow:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)arg u v C ic))
 (dom:derives G(fact(e 3)(Succ(e 2))Natural[ac;ic]))(cod:derives G(fact(e 3)(Succ(e 2))Natural[dc;jc]))
 (use:forall J f,moves G J f->forall A b a d marks p q U H K B i j k,
 let w:=registers(acted f e)A b a d marks in
 derives J(cut w(rn f u)b(rn f x))->derives J(cut w(rn f v)marks(rn f y))->
 AgreementProjectedRows.supply J p->AgreementOpeningFrame.opening J p q->
 derives J(TypingProgram.model U(p 7)(Succ(p 6))H)->derives J(CertificateLabels.model U K)->
 derives J(Body.stored w(rn f key)B i j k)->
 derives J(Exposure.agreement p q(rn f(e 6))a d(rn f ac)(rn f dc)A B(rn f C)(rn f D))->
 derives J(Eq(rn f ic)i)->derives J(Eq(rn f jc)j)->
 derives J(Operand.held U H K(rn f(e 6))(rn f(e 7))(rn f(e 8))(rn f u)(rn f v)A i)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ pass hit);intros ins ok op J f a m E guard rec orig.
 destruct(PassRows.same ins(DegreeProgram.compare DegreeProgram.hit))as [->|ne].
 2:{ assert(stay:LinkFunction.kept ins=true)by(destruct ins;try reflexivity;destruct k;try reflexivity;contradiction).
     destruct(LinkFunction.kept_character ins a op stay)as [_ [_ flag]];pose proof(E 7)as count;rewrite flag in count.
     apply false_elim;exact(imp_elim _ _ _(arithmetic J _ (successor_nonzero Zero))(symmetry _ _ _ count)). }
 pose(w:=registers(acted f e)(a 1)(a 2)(a 3)(a 4)(a 5)).
 pose proof(m _ fn)as term;pose proof(m _ argrow)as val;rewrite TypedCap.paired_ren in term,val;rewrite Body.prod_ren in term.
 pose(opr:=TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ term(symmetry _ _ _(E 1))(symmetry _ _ _(E 2))).
 pose proof(m _ M)as mm;rewrite Body.models_ren in mm;pose proof(m _ raw)as rr;rewrite model_rename in rr.
 pose proof(m _ dom)as dn;pose proof(m _ cod)as cn;rewrite fact_rename in dn,cn.
 pose(sx:=orig 3 _ _ eq_refl);pose(sy:=orig 4 _ _ eq_refl).
 assert(cx:derives J(cut w(rn f u)(a 2)(rn f x))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 6;a 2;a 11]);[exact(eq_reflexivity _ _,(E 3,(eq_reflexivity _ _,(E 5,tt))))|exact sx]. }
 assert(cy:derives J(cut w(rn f v)(a 5)(rn f y))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 7;a 5;a 12]);[exact(eq_reflexivity _ _,(E 4,(eq_reflexivity _ _,(E 6,tt))))|exact sy]. }
 eapply(Endpoint.from_children J w _ _ _ _ _ _ _ _ _ _ _ mm rr opr val dn cn).
 intros I g mg p q U H K B i j k proj open0 six labels body family di dj typed.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(total:=Supply.join _ _ _ _ _ m mg).
 apply(use I _ total(rn g(a 1))(rn g(a 2))(rn g(a 3))(rn g(a 4))(rn g(a 5))p q U H K B i j k).
 - pose proof(mg _ cx)as cut0;unfold cut in *;rewrite fact_rename in cut0;cbn [map rn] in cut0;
   unfold w,registers,acted in cut0;cbn beta iota in cut0;rewrite !(rename_term_comp _ g f)in cut0;exact cut0.
 - pose proof(mg _ cy)as cut0;unfold cut in *;rewrite fact_rename in cut0;cbn [map rn] in cut0;
   unfold w,registers,acted in cut0;cbn beta iota in cut0;rewrite !(rename_term_comp _ g f)in cut0;exact cut0.
 - exact proj.
 - exact open0.
 - exact six.
 - exact labels.
 - unfold Body.stored,w,registers,acted in *;cbn beta iota in body;rewrite !(rename_term_comp _ g f)in body;exact body.
 - unfold w,registers,acted in family;cbn beta iota in family;rewrite !(rename_term_comp _ g f)in family;exact family.
 - rewrite rename_term_comp in di;exact di.
 - rewrite rename_term_comp in dj;exact dj.
 - unfold w,registers,acted in typed;cbn beta iota in typed;rewrite !(rename_term_comp _ g f)in typed;exact typed.
Qed.
Print Assumptions from_link.
