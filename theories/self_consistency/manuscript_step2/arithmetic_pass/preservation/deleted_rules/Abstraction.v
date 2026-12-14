(** The principal abstraction case at an arbitrary deleted slot. The
    recursive call is on its sole strict six-rule child at cutoff k+1.
    All three parent outputs come from physical raw substitution rows. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticSourceStageSelection.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptErasureSubstitute Require Import RawWrites.
From ManuscriptErasureSubstitute Require AnswerViews ProductPayload.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassDeletedRules Require BinderInstall LambdaWires.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation env:=RoundLogic.env. Local Abbreviation rn:=rename_term.
Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
(** Additional slots 22..27 are the old body labels, the cutoff, the
    two replacement wires, and the independent substitution donor. *)
Local Abbreviation cut e k z b x:=(sub (e 26)(e 27)k z b x).
Local Abbreviation up e z x:=(shifted (e 26)(e 27)z x).
Record full_body G (e:env) X t Y l:=FullBody {
 subject:derives G(Eq(e 19)(lam X t)); classifier:derives G(Eq(e 21)(prod(e 10)(e 11)X Y));
 lifted:derives G(up e(e 24)l); decl:derives G(cut e(e 23)(e 24)(e 12)X);
 body:derives G(cut e(Succ(e 23))l(e 13)t); family:derives G(cut e(Succ(e 23))l(e 14)Y)
}.
Definition carry G J f e X t Y l (mv:moves G J f)(p:full_body G e X t Y l):
 full_body J(act f e)(rn f X)(rn f t)(rn f Y)(rn f l).
Proof.
 destruct p as [sx su a b c d];constructor.
 - pose proof(mv _ sx)as v;cbn[rename_formula]in v;rewrite LambdaWires.lam_ren in v;exact v.
 - pose proof(mv _ su)as v;cbn[rename_formula]in v;rewrite ProductPayload.prod_ren in v;exact v.
 - pose proof(mv _ a)as v;rewrite LambdaWires.shift_ren in v;exact v.
 - pose proof(mv _ b)as v;rewrite AnswerViews.sub_ren in v;exact v.
 - pose proof(mv _ c)as v;rewrite AnswerViews.sub_ren in v;exact v.
 - pose proof(mv _ d)as v;rewrite AnswerViews.sub_ren in v;exact v.
Qed.
Definition child_case G (e:env) := forall J f X t Y h l m,moves G J f ->
 let a:=act f e in full_body J a X t Y l ->
 derives J(up a(a 25)m)->derives J(cut a(Succ(a 23))m(a 22)h)->
 derives J(BinderInstall.packet a X t Y h).
Theorem write G e (r:BinderInstall.resources G e)
 (donor:derives G(model(e 26)(e 27)(Succ(e 26))))
 (full:derives G(cut e(e 23)(e 24)(lam(e 12)(e 13))(e 19)))
 (labels:derives G(cut e(e 23)(e 25)(lam(SubjectTags.grades(e 10)(e 11))(e 22))(e 20)))
 (product:derives G(cut e(e 23)(e 24)(prod(e 10)(e 11)(e 12)(e 14))(e 21)))
 (rec:child_case G e):derives G(BinderInstall.result e).
Proof.
 eapply(LambdaWires.full G(e 26)(e 27)(e 23)(e 24)(e 10)(e 11)(e 12)(e 13)(e 14)(e 19)(e 21)_ donor full product).
 intros J f X t Y l mv sx su lift decl0 body0 fam.
 pose(v:=FullBody J(act f e)X t Y l sx su lift decl0 body0 fam).
 pose proof(mv _ labels)as ls;rewrite AnswerViews.sub_ren,LambdaWires.lam_ren,LambdaWires.grades_ren in ls.
 pose proof(mv _ donor)as raw1;rewrite model_rename in raw1.
 eapply(LambdaWires.labels J _ _ _ _ _ _ _ _ _ raw1 ls);intros I g h m mg sy bump lc.
 pose (z:=fun i=>g(f i)). pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg).
 pose proof(carry _ _ _ _ _ _ _ _ mg v)as p.
 assert (p':full_body I(act z e)(rn g X)(rn g t)(rn g Y)(rn g l)).
 { destruct p as [s0 t0 l0 d0 p0 c0];unfold RoundLogic.mapped in *;constructor.
   - repeat rewrite rename_term_comp in s0;exact s0.
   - repeat rewrite rename_term_comp in t0;exact t0.
   - repeat rewrite rename_term_comp in l0;exact l0.
   - repeat rewrite rename_term_comp in d0;exact d0.
   - repeat rewrite rename_term_comp in p0;exact p0.
   - repeat rewrite rename_term_comp in c0;exact c0. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp,BinderInstall.result_ren.
 pose proof (rec I z _ _ _ h _ m mm p') as build.
 repeat rewrite rename_term_comp in bump;repeat rewrite rename_term_comp in lc;repeat rewrite rename_term_comp in sy.
 exact(BinderInstall.write I(act z e)_ _ _ _ (BinderInstall.move G I z e mm r)
   (subject _ _ _ _ _ _ p') sy (classifier _ _ _ _ _ _ p') (build bump lc)).
Qed.
Print Assumptions write.
