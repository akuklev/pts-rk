From ManuscriptCutScope Require Banks.
(** Source-only rule 3. One fixed offset bank serves the entire prefix.
    The two measured input heights fit the physical variable node together. *)
From ManuscriptVariableFormation Require Origin Physical Board Walk.
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFundedVariable Require View.
From ManuscriptCutOffset Require Price.
From ManuscriptArithmeticPass Require PassFunding.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionCarrier ArithmeticTermTowerBounds ArithmeticAdditionOrder
 ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDomainSyntax
 ArithmeticTypedSourceTreeViews ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation row W R:=(fact R(Succ W)). Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation U:=(unary TSort).
Definition width:=it 1536.
Definition parent (a:env) b:=RuleGraph.digit RuleGraph.variable a [b].
Lemma pay G a b x h h' (xfit:derives G(Le x b))(old:derives G(Le h x))(destination:derives G(Le h' b)):
 derives G(Le(Add h' h)(parent a b)).
Proof.
 eapply transitive;[exact(ArithmeticAdditionOrder.monotone G _ _ _ _ destination(transitive _ _ _ _ old xfit))|].
 change(derives G(Le(Add b b)(pair_term(RuleGraph.label RuleGraph.variable a)(pair_term(RuleGraph.key RuleGraph.variable a)(codes[b]))))).
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 change(derives G(Le(Add b b)(pair_term b(codes [])))).
 unfold pair_term;apply ArithmeticAdditionOrder.left_monotone;eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticPairDeductions.square_lower].
Qed.
Definition params W R Q S (v:env):env:=fun j=>match j with
 |0=>W|1=>R|2=>Q|3=>S|Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S(k)))))))))=>v k|_=>Zero end.
Lemma prepare G W R Q S v (src:derives G(raw W R))(dst:derives G(raw Q S))(space:derives G(Le(width W)Q))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance W Q S v))):derives G(Board.ready(params W R Q S v)).
Proof.
 apply and_intro;[|exact space]. apply and_intro;[exact bank|]. apply and_intro;[exact src|].
 apply and_intro;[exact dst|]. apply and_intro;[apply reflexive|exact(ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ bank)].
Qed.
Theorem in_receiver G W R Q S a b Z (src:derives G(raw W R))(dst:derives G(raw Q S))(room:derives G(Le(width W)Q))
 (gd:derives G(RuleGraph.guard W R RuleGraph.variable a))(wf:derives G(row W R Tree[b;cj(a 0)(a 1)]))
 (use:forall J f,mv G J f->forall v o,let p:=params(rn f W)(rn f R)(rn f Q)(rn f S)v in
 derives J(Board.ready p)->derives J(Origin.data p o(rn f b)(rn f(a 2))(rn f(a 1))(rn f(a 5))(rn f(a 6)))->
 derives J(Le(Add(rn f b)(o 0))(parent(act f a)(rn f b)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(guard:=View.original G W R a gd).
 assert(fit:derives G(Le(Bank.receiver W)Q))by(eapply transitive;[apply Price.scheduled|];eapply transitive;[|exact room];
 apply ArithmeticTermTowerBounds.height_monotone;lia).
 eapply(Allocate.with_bank G W Q S _ dst fit);intros J f mf v bank.
 pose proof(mf _ src)as old;pose proof(mf _ dst)as target;rewrite model_rename in old,target.
 pose proof(mf _ room)as cap;unfold width in cap;cbn [rename_formula]in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap.
 pose(p:=params(rn f W)(rn f R)(rn f Q)(rn f S)v);pose(ready:=prepare _ _ _ _ _ _ old target cap bank).
 pose proof(mf _ wf)as tree;pose proof(mf _ (and_left _ _ _ guard))as num;pose proof(mf _ (and_left _ _ _(and_right _ _ _ guard)))as ctx.
 pose proof(mf _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ guard))))as lookup;rewrite fact_rename in tree,num,ctx,lookup.
 pose(result:=Walk.run J p (rn f(a 5))ready(rn f(a 0))(rn f(a 2))(rn f(a 1))(rn f(a 6))(rn f b)num ctx lookup tree).
 eapply(Origin.read _ _ _ _ _ _ _ _ result);intros K g mg o data.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K _ (Banks.compose _ _ _ _ _ mf mg)(act g v)o).
 - pose proof(mg _ ready)as fund;rewrite Board.ready_ren in fund;change(derives K(Board.ready(params(rn g(rn f W))(rn g(rn f R))(rn g(rn f Q))(rn g(rn f S))(act g v))))in fund;
   rewrite !ArithmeticEquality.rename_term_comp in fund;exact fund.
 - change(derives K(Origin.data(params(rn g(rn f W))(rn g(rn f R))(rn g(rn f Q))(rn g(rn f S))(act g v))o
   (rn g(rn f b))(rn g(rn f(a 2)))(rn g(rn f(a 1)))(rn g(rn f(a 5)))(rn g(rn f(a 6)))))in data;
   rewrite !ArithmeticEquality.rename_term_comp in data;exact data.
 - eapply pay;[|apply reflexive|apply reflexive];apply ArithmeticCallBounds.forget_successor;rewrite <-ArithmeticEquality.rename_term_comp;Origin.field data 0.
Qed.
Print Assumptions in_receiver.
