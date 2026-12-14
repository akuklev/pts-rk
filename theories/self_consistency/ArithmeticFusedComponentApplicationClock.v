(** Invert a component at its original typing occurrence, then project
    the two raw substitutions from the very application whose ReadN was
    observed. The predecessor clock can be used for either child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedSpineComponentRows
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductClock ArithmeticTypingRowDescent ArithmeticSortedLookupExtension
 ArithmeticTypedSourcePackets ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticWorkerBodyLabelledLambda ArithmeticCapturedBinderRows ArithmeticDomainSyntax ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticSingleModelSelection ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.
Module ArithmeticFusedComponentApplicationClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort). Local Abbreviation component:=ArithmeticFusedSpineComponentRows.component.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma at_occurrence G Q M j n C t T f a Z (mq:derives G(conditions Q))(mm:derives G(conditions M))(fit:derives G(Le j(low Q)))
 (root:derives G(obs Q M j n C t T))(shape:derives G(Eq t(app f a)))
 (use:forall J g p U V ca i cb l s h b,mv G J g->derives J(Eq(rn g j)(Succ p))->
 derives J(mix(rename_parameters g Q)(rename_parameters g M)p(rn g n)(rn g C)(rn g f)(rn g a)(rn g T)U V ca i cb l s h b)->
 derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply(ArithmeticSortedLookupExtension.split_index G j Z).
 - intros J g m e;pose proof(m _ root)as r;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in r.
   apply false_elim;eapply ArithmeticTypingRowDescent.no_row;[exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ r)))|
    eapply ArithmeticFusedPathDeclarationProductClock.retime;[exact e|exact(and_right _ _ _ r)]].
 - intros J g p m e;pose(P:=rename_parameters g Q);pose(N:=rename_parameters g M).
   pose proof(m _ root)as r;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in r.
   pose proof(m _ shape)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
   pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
   assert(lim:derives J(Le(Succ p)(low P)))by(eapply left_equality;[exact e|exact(m _ fit)]).
   eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed J P N p(rn g n)(rn g C)(rn g t)(rn g T)(rn g f)(rn g a)_ cfg lim
     ltac:(lift m mm conditions_rename)(and_right _ _ _ (and_left _ _ _ r)));[apply and_intro|exact lit|].
   + exact(and_left _ _ _ (and_left _ _ _ r)).
   + eapply ArithmeticFusedPathDeclarationProductClock.retime;[exact e|exact(and_right _ _ _ r)].
   + intros K h U V ca i cb l s hs b more parts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
     unfold P,N in parts;rewrite !ArithmeticSingleModelSelection.model_comp in parts;repeat rewrite rename_term_comp in parts.
     pose proof(more _ e)as stamp;cbn[rename_formula rename_term]in stamp;rewrite rename_term_comp in stamp.
     exact(use K(fun k=>h(g k))(rn h p)U V ca i cb l s hs b(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)stamp parts).
Qed.

Lemma raw_children G Q n k u f a x h F Z (mq:derives G(conditions Q))(sub:derives G(raw Q Substitute[k;u;app f a;x]))(rd:derives G(read Q n x h F))
 (use:forall J g fr ar,mv G J g->derives J(Eq(rn g x)(app fr ar))->derives J(raw(rename_parameters g Q)Substitute[rn g k;rn g u;rn g f;fr])->
 derives J(raw(rename_parameters g Q)Substitute[rn g k;rn g u;rn g a;ar])->derives J(read(rename_parameters g Q)(rn g n)(rn g x)(rn g h)(rn g F))->
 derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(syntax_bound Q));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode
  (syntax_bound Q)(syntax_table Q)k u f a x(original_model _ _ mq)sub)].
 unfold ArithmeticQuantifierBlocks.raise;pose(g:=fun j=>3+j).
 match goal with |-derives (?H::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound Q)H);pose(ds:=here K H)end.
 pose(same:=and_left _ _ _ (and_right _ _ _ ds));pose(e:=symmetry _ _ _ same).
 eapply(use _ g(Var 2)(Var 1)m);[exact(and_left _ _ _ ds)|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))|
  eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))];eqs|lift m rd ArithmeticTypedSourcePackets.read_rename].
Qed.

Theorem application G Q M j n C D k u t x h F da i c l f a Z (mq:derives G(conditions Q))(mm:derives G(conditions M))
 (lim:derives G(Le j(low Q)))(obs0:derives G(component Q M j n C D k u t x h F da i c l))(shape:derives G(Eq t(app f a)))
 (use:forall J g p U V ca av cb bv s hs b fr ar,mv G J g->derives J(Eq(rn g j)(Succ p))->
 derives J(mix(rename_parameters g Q)(rename_parameters g M)p(Succ(rn g n))(rn g C)(rn g f)(rn g a)(srt(rn g da))U V ca av cb bv s hs b)->
 derives J(Eq(rn g x)(app fr ar))->derives J(raw(rename_parameters g Q)Substitute[rn g k;rn g u;rn g f;fr])->
 derives J(raw(rename_parameters g Q)Substitute[rn g k;rn g u;rn g a;ar])->derives J(read(rename_parameters g Q)(rn g n)(rn g x)(rn g h)(rn g F))->derives J(rename_formula g Z)):derives G Z.
Proof.
 pose(r:=and_left _ _ _ (and_right _ _ _ obs0)).
 assert(op:derives G(raw Q Substitute[k;u;app f a;x]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ r)];eqs).
 eapply(at_occurrence G Q M j(Succ n)C t(srt da)f a Z mq mm lim(and_left _ _ _ obs0)shape).
 intros J g p U V ca av cb bv s hs b m stamp parts.
 pose(P:=rename_parameters g Q);pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
 pose proof(m _ op)as op1;rewrite fact_rename in op1;cbn[map rename_term]in op1;rewrite ArithmeticBinaryConstructors.binary_rename in op1.
 eapply(raw_children J P(rn g n)(rn g k)(rn g u)(rn g f)(rn g a)(rn g x)(rn g h)(rn g F)_ cfg op1 ltac:(lift m (and_right _ _ _ r) ArithmeticTypedSourcePackets.read_rename)).
 intros K e fr ar more sh sf sa rd;rewrite ArithmeticDomainSyntax.rename_formula_comp. unfold P in sf,sa,rd.
 rewrite ArithmeticSingleModelSelection.model_comp in sf,sa,rd;repeat rewrite rename_term_comp in sf;repeat rewrite rename_term_comp in sa;repeat rewrite rename_term_comp in rd.
 rewrite rename_term_comp in sh. pose proof(more _ stamp)as e0;cbn[rename_formula rename_term]in e0;rewrite rename_term_comp in e0.
 rewrite ArithmeticArgumentPruning.unary_rename in parts.
 pose proof(more _ parts)as z;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,!ArithmeticSingleModelSelection.model_comp,ArithmeticArgumentPruning.unary_rename in z.
 repeat rewrite rename_term_comp in z.
 exact(use K(fun i=>e(g i))(rn e p)(rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e s)(rn e hs)(rn e b)fr ar
   (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)e0 z sh sf sa rd).
Qed.
End ArithmeticFusedComponentApplicationClock.
Print Assumptions ArithmeticFusedComponentApplicationClock.application.
