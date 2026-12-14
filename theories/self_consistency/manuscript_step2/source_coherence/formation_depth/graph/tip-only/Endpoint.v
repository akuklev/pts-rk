(** Extract the actual replacement from the end of the cut prefix. In a
    borrowed weakening request that prefix is stored in the separate tape. *)
From Stdlib Require Import List Lia.
From ManuscriptCutTip Require Scoped Step TipState Path.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerRowSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition data(e:env)R i d u n:=And(fact(e 6)(Succ(e 5))Natural[d;n])(Scoped.account(e 1)R i n u).
Definition template:=data(tailvars 5)(Var 1)(Var 2)(Var 3)(Var 4)(Var 0).
Definition result(e:env)R i d u:=locals 1(e 5)template[R;i;d;u]e.
Lemma data_sub e R i d u n f:subst_formula f(data e R i d u n)=data(mapped(st f)e)(st f R)(st f i)(st f d)(st f u)(st f n).
Proof. unfold data;cbn [subst_formula];rewrite fact_subst,Scoped.account_sub;reflexivity. Qed.
Lemma exact_data e R i d u n:RoundLogic.call template[n;R;i;d;u]e=data e R i d u n.
Proof. unfold RoundLogic.call,template;rewrite data_sub;reflexivity. Qed.
Lemma result_ren e R i d u f:rename_formula f(result e R i d u)=result(mapped(rn f)e)(rn f R)(rn f i)(rn f d)(rn f u).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Theorem extract G e v R T i (stored:derives G(TipState.state e R T i))
 (value:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v))):derives G(result e R i(v 2)(v 4)).
Proof.
 eapply(RoundLogic.eliminate G 6 _ TipState.template[R;T;i]e _ stored);intros J f m w room h.
 cbn[map]in h;rewrite TipState.exact_record in h;rewrite result_ren.
 pose proof(m _ value)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d.
 unfold CutSpine.tip,CutSpine.state in d;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in d.
 pose(eq:=ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ (and_left _ _ _ h)d).
 pose(dc:=TipState.coordinate J w (mapped(rn f)v) 2 ltac:(lia) eq).
 pose(operand:=TipState.coordinate J w (mapped(rn f)v) 4 ltac:(lia) eq).
 pose(tail:=and_right _ _ _ h).
 unfold result;eapply(RoundLogic.introduce J 1 _ _ _ _ (fun _=>w 5));[intros;exact(room 5 ltac:(lia))|].
 change(derives J(RoundLogic.call template[w 5;rn f R;rn f i;rn f(v 2);rn f(v 4)](mapped(rn f)e))).
 rewrite exact_data;apply and_intro.
 - exact(two_equal _ _ _ _ _ _ _ _ dc(eq_reflexivity _ _)(and_left _ _ _ tail)).
 - exact(Scoped.equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)operand(and_right _ _ _ tail)).
Qed.
Definition tip G e v R T len n (bank:derives G(Step.tables e R))(geom:derives G(CutFrames.geometry e))
 (orig:derives G(model(e 1)(e 2)(Succ(e 1))))(crossed:derives G(Le len(e 1)))
 (num:derives G(fact(e 2)(Succ(e 1))Natural[e 12;n]))(scope:derives G(fact(e 2)(Succ(e 1))Scope[n;e 16]))
 (walk:derives G(CutSpine.path true e T(CutSpine.cut_base e)len(CutSpine.tip v))):derives G(result e R len(v 2)(v 4)).
Proof. eapply(extract _ _ _ _ T);[exact(Path.from_path _ _ _ _ _ _ _ bank geom orig crossed num scope walk)|
 exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ walk))))]. Qed.
Definition request (mode:bool)(e w:env) R:=if mode then result e R(w 5)(w 2)(w 4) else result e R(w 7)(w 10)(w 12).
Theorem from_frame G (mode:bool) e w R T seed n (bank:derives G(Step.tables e R))(geom:derives G(CutFrames.geometry e))
 (orig:derives G(model(e 1)(e 2)(Succ(e 1))))
 (num:derives G(fact(e 2)(Succ(e 1))Natural[e 12;n]))(scope:derives G(fact(e 2)(Succ(e 1))Scope[n;e 16]))
 (length:if mode then derives G(Le(w 5)(e 1)) else unit)
 (trace:derives G(CutFrames.traces mode e w T seed)):derives G(request mode e w R).
Proof.
 destruct mode.
 - exact(tip _ _ w _ _ _ _ bank geom orig length num scope(and_right _ _ _ trace)).
 - pose(p:=and_right _ _ _ trace);pose(walk:=and_left _ _ _(and_right _ _ _ p)).
   exact(tip _ _ (CutAppTips.prefix w) _ _ _ _ bank geom orig(and_left _ _ _ p)num scope walk).
Qed.
Local Abbreviation target:=ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation height:=ArithmeticTermTowerBounds.height.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition stages:=height(target(Scoped.width(Var 0))).
Theorem synthesis_price G W:derives G(Le(target(Scoped.width W))(it stages W)).
Proof. pose(p:=ArithmeticTermTowerBounds.expression_bound (target(Scoped.width(Var 0))) G(fun _=>W) W (fun _=>reflexive _ _)).
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,Scoped.width_sub in p;exact p. Qed.
Print Assumptions from_frame.
Print Assumptions synthesis_price.
