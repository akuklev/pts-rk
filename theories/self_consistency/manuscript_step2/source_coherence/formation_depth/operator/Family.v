(** Replay rule 6 directly from its operator's domain and family witnesses. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutApplication CutCodomain CutFrames CutAppBase CutCollect Application MeasuredRow RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require Slot Replay Dispatch.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticNaturalFunctionality ArithmeticClauseInvariant ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
From ManuscriptFormationOperator Require Abstraction Physical.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationGraph Require Children ProductRows.
From ManuscriptFormationHeight Require DepthView.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules.
Lemma read G W R V H d D A B p Z
 (parts:derives G(Abstraction.goal W R V H d D A B p))
 (use:forall J f w h,mv G J f->
  derives J(ProductRows.data(act f(Application.env_for W R V H d D A B p))w)->
  derives J(Depth.tree(rn f V)(rn f H)(w 7)h)->
  derives J(Le(Succ h)(rn f p))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ProductRows.take _ _ _ parts);intros J f w m data.
 assert(b:derives J(DepthView.below(rn f V)(rn f H)(w 7)(rn f p))).
 { unfold ProductRows.data in data;cbn[ArithmeticClauseInvariant.formulas]in data;do 7 eapply and_right in data;exact(and_left _ _ _ data). }
 eapply(Children.open_below _ _ _ _ _ _ b);intros I l h move paid ht.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I (fun i=>l(f i))(act l w)h).
 - intros X a;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ a)).
 - pose proof(move _ data)as x;rewrite Application.data_ren,Application.data_comp in x;exact x.
 - rewrite !ArithmeticEquality.rename_term_comp in ht;exact ht.
 - rewrite ArithmeticEquality.rename_term_comp in paid;exact paid.
Qed.
Theorem from_parts G W R V H Q S b U K (a:env) p q
 (c:=MeasuredGraft.digit(RuleGraph.label RuleGraph.application a)(RuleGraph.key RuleGraph.application a)[p;q])
 (base:=CutApplication.fixed W R V H Q S b c U K)
 (others:Dispatch.remaining)(raw:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available base))
 (fees:derives G(Fees.conditions base))(offset:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (parts:derives G(Abstraction.goal W R V H(a 0)(a 1)(a 4)(a 5)p))
 (operand:derives G(row W R Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(CutApplication.result W Q S V H(a 0)(a 1)(a 8)c).
Proof.
 pose(width:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G W)(and_left _ _ _ fees)).
 eapply(read _ _ _ _ _ _ _ _ _ _ _ parts);intros J f w h move forms measured below.
 assert(charge:derives J(Le(Recurrence.fee(rn f q)h)(rn f c))).
 { unfold c,MeasuredGraft.digit,GraftBudget.node;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename.
   eapply(Recurrence.two J _ _ [rn f p;rn f q] 1 0 _ _ _ _ eq_refl eq_refl);
   [apply reflexive|apply ArithmeticCallBounds.forget_successor;exact below]. }
 rewrite CutApplication.result_ren.
 pose proof(move _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(move _ raw)as src;rewrite model_rename in src.
 pose proof(move _ fund)as funding;unfold base in funding;rewrite CutApplication.fixed_resources in funding.
 pose proof(move _ fees)as bill;rewrite Fees.moved in bill.
 pose proof(move _ offset)as off;rewrite ArithmeticOffsetShiftProgram.model_rename in off.
 pose proof(move _ operand)as arg;rewrite fact_rename in arg;cbn [map]in arg;rewrite ArithmeticTypedSourceTreeViews.tj_rename in arg.
 set(e:=CutCodomain.window(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
   (rn f q)(rn f(a 0))(rn f(a 1))(rn f(a 4))(w 0)(rn f(a 7))(rn f(a 5))(w 3)(rn f U)(rn f K)).
 pose(entry:=Slot.entry J(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
   (rn f q)(act f a)w(rn f U)(rn f K)(rn f p)src gd forms).
 pose(cut:=and_right _ _ _(and_right _ _ _(and_right _ _ _(Slot.old _ _ _ _ gd)))).
 unfold ProductRows.data in forms;cbn[ArithmeticClauseInvariant.formulas]in forms.
 pose(tail:=and_right _ _ _(and_right _ _ _(and_right _ _ _ forms))).
 pose(grade:=Workspace.field _ _ _ _ _ 0(and_left _ _ _ tail)).
 pose(family:=and_left _ _ _(and_right _ _ _(and_right _ _ _ tail))).
 assert(geo:derives J(CutFrames.geometry e)).
 { apply and_intro;[exact(CutAppBase.root _ e _ _ arg family(move _ width))|].
   do 3(apply and_intro;[apply eq_reflexivity|]);exact(and_intro _ _ _ (move _ width)off). }
 pose(paid:=transitive _ _ _ _ (CutCodomain.fee J(rn f q)h)charge).
 eapply(CutApplication.keep _ _ _ _ _ _ _ _ _ _ _ _ grade paid).
 exact(Replay.from_data J(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
  (rn f q)(rn f(a 0))(rn f(a 1))(rn f(a 4))(w 0)(rn f(a 7))(rn f(a 5))(w 3)(rn f U)(rn f K)
  (w 7)h(rn f(a 8))others src funding bill arg family measured paid (w 1)(w 5) geo entry cut).
Qed.
Print Assumptions from_parts.
