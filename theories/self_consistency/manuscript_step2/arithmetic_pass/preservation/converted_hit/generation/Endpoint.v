(** Public handoff for a fired link at an arbitrary converted operator.
    All three exported table widths are fixed before opening the link. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram PassRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptHitGeneration Require Tables Principal Report Link.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Definition received e (p:env) n D E u v x y C i j F:=Report.fields(Tables.raw_width e)(p 0)(Tables.width e)(p 2)(p 3)n D E u v x y C i j F.
Lemma result_ext a b r (same:forall i,i<16->a i=b i):Report.result a r=Report.result b r.
Proof. unfold Report.result,Report.body,Report.operand,Report.cut;repeat rewrite same by lia;reflexivity. Qed.
Lemma composed G e p f g (b:Tables.bank G(act g(act f e))p):Tables.bank G(act(fun j=>g(f j))e)p.
Proof.
 destruct b as [old raw dst temp six labels];constructor;unfold Tables.width,ManuscriptArithmeticPass.Workspace.price,Tables.stage,Tables.raw_width,Tables.seed,Body.models,acted in *;
 repeat rewrite (rename_term_comp _ g f) in *;assumption.
Qed.
Section Link.
Variables (G:list formula)(e:env)(V T degree key arg F L u v x y ac dc C D ic jc:term).
Context (M:derives G(Body.models e))(raw:derives G(model(e 2)(e 3)(Succ(e 2))))
 (pass:derives G(DegreeProgram.table V(e 2)(e 3)T))
 (hit:derives G(DegreeProgram.link V T degree F L u v x y(Succ Zero)))
 (fn:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key F L(prod ac dc C D)(e 9)))
 (val:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)arg u v C ic))
 (dom:derives G(fact(e 3)(Succ(e 2))Natural[ac;ic]))(cod:derives G(fact(e 3)(Succ(e 2))Natural[dc;jc])).
Local Abbreviation frame f p:=(received(act f e)p(rn f(e 6))(rn f(e 7))(rn f(e 8))(rn f u)(rn f v)(rn f x)(rn f y)(rn f D)(rn f ic)(rn f jc)(rn f F)).
Theorem allocated Z
 (use:forall J f,moves G J f->forall p,Tables.bank J(act f e)p->
 (forall i,i<4->derives J(Le(p i)(Supply.price(Tables.width(act f e)))))->
 derives J(Report.packet(frame f p))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(a:=Principal.data u v x y ac dc C D ic jc key arg F L).
 eapply(Tables.allocate _ _ _ M raw);intros J f m p bank bound;apply(use J f m p bank bound).
 pose proof(m _ pass)as table;rewrite PassRows.table_ren in table.
 pose proof(m _ hit)as fired;unfold DegreeProgram.link in fired;rewrite fact_rename in fired.
 pose(op:=fn:derives G(Link.operator e a));pose proof(m _ op)as operator;rewrite Link.operator_ren in operator.
 pose(q:=and_intro _ _ _ val(and_intro _ _ _ dom cod):derives G(Link.premises e a));pose proof(m _ q)as prem;rewrite Link.prem_ren in prem.
 exact(Link.run J(act f e)p(act f a)(rn f V)(rn f T)(rn f degree)bank table fired operator prem).
Qed.
Theorem opened Z
 (use:forall J f,moves G J f->forall p r,Tables.bank J(act f e)p->derives J(Report.result(frame f p)r)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(allocated);intros J f m p bank bound packet.
 eapply(RoundLogic.eliminate _ _ _ _ _ _ _ packet);intros I g l r fits out;rewrite Report.at_fields in out.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(mv:=Supply.join _ _ _ _ _ m l).
 apply(use I _ mv(act g p)r(composed _ _ _ _ _ (Tables.move _ _ _ _ _ l bank))).
 eapply(eq_rect _ (derives I) out _);apply result_ext.
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]] fits'.
 all:try lia;unfold received,Report.fields,mapped,acted;cbn [nth];try apply rename_term_comp;try reflexivity.
 - unfold Tables.raw_width,Tables.seed;rewrite ArithmeticTermTowerBounds.iterate_rename;cbn[rn];rewrite !rename_term_comp;reflexivity.
 - unfold Tables.width,ManuscriptArithmeticPass.Workspace.price,Tables.stage,Tables.raw_width,Tables.seed;
   rewrite !ArithmeticTermTowerBounds.iterate_rename;cbn[rn];rewrite !rename_term_comp;reflexivity.
Qed.
End Link.

(** Original [AtHit.from_link] argument order, with the result sentence
    before its premises. *)
Definition from_link G e V T degree key arg F L u v x y ac dc C D ic jc Z M raw pass hit fn val dom cod:=
 allocated G e V T degree key arg F L u v x y ac dc C D ic jc M raw pass hit fn val dom cod Z.
Definition visit G e V T degree key arg F L u v x y ac dc C D ic jc Z M raw pass hit fn val dom cod:=
 opened G e V T degree key arg F L u v x y ac dc C D ic jc M raw pass hit fn val dom cod Z.
Print Assumptions visit.
