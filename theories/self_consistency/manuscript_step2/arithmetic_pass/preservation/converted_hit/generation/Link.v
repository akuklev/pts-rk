(** Inspect the physical flag-one row. The two substitutions here are its
    fourth and fifth original premises, including the actual contracta. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram PassRows LinkFunction.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptFiringDomain Require Funding.
From ManuscriptHitGeneration Require Tables Principal Report.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Definition registers(e:env) A b ca cb h i:=match i with 10=>A|11=>b|12=>ca|13=>cb|14=>h|_=>e i end.
Definition operator(e a:env):=CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)(a 10)(a 12)(a 13)
 (prod(a 4)(a 5)(a 6)(a 7))(e 9).
Lemma operator_ren e a f:rename_formula f(operator e a)=operator(act f e)(act f a).
Proof. unfold operator;rewrite TypedCap.paired_ren,Body.prod_ren;reflexivity. Qed.
Definition premises(e a:env):=And(Principal.operand e a)(And(fact(e 3)(Succ(e 2))Natural[a 4;a 8])
 (fact(e 3)(Succ(e 2))Natural[a 5;a 9])).
Lemma prem_ren e a f:rename_formula f(premises e a)=premises(act f e)(act f a).
Proof. unfold premises,Principal.operand;cbn [rename_formula];rewrite TypedCap.paired_ren,!fact_rename;reflexivity. Qed.
Lemma head G e p a (bank:Tables.bank G e p)(op:derives G(Principal.operator e a))(actual:derives G(Principal.facts e a)):
 derives G(Principal.output e p a).
Proof.
 eapply(Funding.prepare G e _ (Tables.source bank)(Tables.old bank));intros J f T m res.
 rewrite Principal.output_ren;pose(w:=Funding.spine(act f e)T).
 pose(moved:=Tables.move _ _ _ _ _ m bank).
 assert(bk:Tables.bank J w(act f p))by(destruct moved;constructor;assumption).
 pose proof(m _ op)as fn;rewrite Principal.operator_ren in fn;pose proof(m _ actual)as arg;rewrite Principal.facts_ren in arg.
 exact(Principal.from_head J w(act f p)(act f a)res bk fn arg).
Qed.
Theorem run G e p a V T degree (bank:Tables.bank G e p)
 (pass:derives G(DegreeProgram.table V(e 2)(e 3)T))
 (hit:derives G(DegreeProgram.link V T degree(a 12)(a 13)(a 0)(a 1)(a 2)(a 3)(Succ Zero)))
 (fn:derives G(operator e a))(input:derives G(premises e a)):derives G(Principal.output e p a).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ pass hit);intros ins ok op J f l m E guard rec orig.
 destruct(PassRows.same ins(DegreeProgram.compare DegreeProgram.hit))as [->|ne].
 2:{ assert(stay:LinkFunction.kept ins=true)by(destruct ins;try reflexivity;destruct k;try reflexivity;contradiction).
     destruct(LinkFunction.kept_character ins l op stay)as [_ [_ flag]];pose proof(E 7)as c;rewrite flag in c.
     apply false_elim;exact(imp_elim _ _ _(arithmetic J _ (successor_nonzero Zero))(symmetry _ _ _ c)). }
 pose(w:=registers(act f e)(l 1)(l 2)(l 3)(l 4)(l 5)).
 pose(moved:=Tables.move _ _ _ _ _ m bank).
 assert(bk:Tables.bank J w(act f p))by(destruct moved;constructor;assumption).
 pose proof(m _ fn)as term;rewrite operator_ren in term.
 pose(opr:=TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ term(symmetry _ _ _(E 1))(symmetry _ _ _(E 2))).
 pose proof(m _ input)as arg;rewrite prem_ren in arg.
 pose(sx:=orig 3 _ _ eq_refl);pose(sy:=orig 4 _ _ eq_refl).
 assert(cx:derives J(Principal.cut w(rn f(a 0))(l 2)(rn f(a 2)))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;l 6;l 2;l 11]);[exact(eq_reflexivity _ _,(E 3,(eq_reflexivity _ _,(E 5,tt))))|exact sx]. }
 assert(cy:derives J(Principal.cut w(rn f(a 1))(l 5)(rn f(a 3)))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;l 7;l 5;l 12]);[exact(eq_reflexivity _ _,(E 4,(eq_reflexivity _ _,(E 6,tt))))|exact sy]. }
 rewrite Principal.output_ren;apply(head J w(act f p)(act f a)bk opr).
 exact(and_intro _ _ _ (and_left _ _ _ arg)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ arg))
 (and_intro _ _ _ (and_right _ _ _(and_right _ _ _ arg))(and_intro _ _ _ cx(and_intro _ _ _ cy(symmetry _ _ _(E 1))))))).
Qed.
Print Assumptions run.
