(** At a variable naming the substituted binder, the original lookup
    shifts the entire callee product. Substitution cancels that shift
    simultaneously on its domain and on the codomain beneath the binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedZeroSelection ArithmeticTypingScopes ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticSelectedVariableClassifier ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquareRows ArithmeticSubstitutionNodeView
 ArithmeticSubstitutionBinaryConstructors ArithmeticShiftCancellation ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticDomainSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticCallBounds
 ArithmeticFusedSpineProductFormation ArithmeticSelectedSubstitutionLeaves ArithmeticFusedDirectSortRead ArithmeticNeutralClassifierReadback ArithmeticTypedSourcePackets.
Module ArithmeticFusedSelectedSortHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation recpt Q:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma classifier_scope G Q M n C t T (mq:derives G(conditions Q))(mm:derives G(conditions M))(space:derives G(covers M Q))(src:derives G(ty Q n C t T)):sc G n T.
Proof.
 assert(bs:derives G(Le(ArithmeticScopeCarrier.scope_limit(Add(normal_bound Q)(syntax_bound Q)))(syntax_bound M)))by
  (eapply transitive with(t:=room Q);[unfold room;ArithmeticFusedZeroSelection.pick|exact(and_left _ _ _ space)]).
 assert(bn:derives G(Le(ArithmeticNormalCallBounds.both_head(Add(normal_bound Q)(syntax_bound Q))(Add(normal_bound Q)(syntax_bound Q)))(normal_bound M)))by
  (eapply transitive with(t:=room Q);[unfold room;ArithmeticFusedZeroSelection.pick|exact(and_right _ _ _ space)]).
 exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
 exact(and_right _ _ _ (and_right _ _ _ (ArithmeticTypingScopes.typing_scopes _ _ _ _ _ _ _ _ _ _ _ _ _ bs bn
   (original_model _ _ mq)(original_model _ _ mm)(normal_model _ _ mq)(normal_model _ _ mm)src))).
Defined.

Definition children G u U V A B Z:=forall J g ur,mv G J g->
 wit J Shift[Zero;rn g u;ur]->wit J Substitute[Zero;rn g u;rn g U;rn g A]->
 wit J Substitute[Succ Zero;ur;rn g V;rn g B]->derives J(rename_formula g Z).

Lemma at_raw G W R u U V A B Z (mw:derives G(model W R(Succ W)))(sub:derives G(fact R(Succ W)Substitute[Zero;u;pi U V;pi A B]))
 (use:children G u U V A B Z):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3 W);[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode W R Zero u U V(pi A B)mw sub)].
 unfold ArithmeticQuantifierBlocks.raise;pose(g:=fun j=>3+j).
 match goal with |-derives (?H::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W H);pose(J:=H::K);pose(ds:=here K H)end.
 pose proof(and_left _ _ _ ds)as e;unfold ArithmeticClauseFormula.up in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose(ea:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ e)).
 pose(eb:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e)).
 pose(mw1:=ltac:(lift m mw model_rename):derives J(model(rn g W)(rn g R)(Succ(rn g W)))).
 eapply(use J g (Var 0)m);exists(rn g W),(rn g R);split;try exact mw1.
 - exact(and_left _ _ _ (and_right _ _ _ ds)).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))];eqs.
Qed.

Theorem at_variable G Q M n D u name U V A B Z (mq:derives G(conditions Q))(mm:derives G(conditions M))(space:derives G(covers M Q))
 (su:sc G n u)(index:derives G(raw Q Natural[name;Zero]))(fn:derives G(ty Q(Succ n)(xt D(pi A B))(var name)(pi U V)))
 (use:children G u U V A B Z):derives G Z.
Proof.
 pose(sh:=ArithmeticSelectedVariableClassifier.variable_shift G Q n D(pi A B)name(pi U V)mq index fn).
 pose(st:=classifier_scope _ _ _ _ _ _ _ mq mm space fn).
 pose(v:=ArithmeticFusedZeroSelection.sum[n;u;pi U V]).
 eapply(ArithmeticProjectedRawInput.observe G v n Zero u(pi U V)Z su st(zero _ _));[unfold v;ArithmeticFusedZeroSelection.pick|unfold v;ArithmeticFusedZeroSelection.pick|unfold v;ArithmeticFusedZeroSelection.pick|].
 intros J f x m [R mr sub _ _];pose(P:=rename_parameters f Q).
 pose proof(m _ sh)as shift;rewrite fact_rename in shift;cbn[map rename_term]in shift;rewrite !ArithmeticBinaryConstructors.binary_rename in shift.
 rewrite ArithmeticBinaryConstructors.binary_rename in sub.
 pose(e:=ArithmeticShiftCancellation.cross_model J(syntax_bound P)(syntax_table P)_ R Zero(rn f u)(pi(rn f A)(rn f B))(pi(rn f U)(rn f V))x
   (original_model _ _ ltac:(lift m mq conditions_rename))mr shift sub).
 assert(full:derives J(fact R(Succ(ArithmeticTermTowerBounds.iterate 153(rn f v)))Substitute[Zero;rn f u;pi(rn f U)(rn f V);pi(rn f A)(rn f B)]))by(eapply ArithmeticFactTransport.transport;[|exact sub];eqs).
 eapply(at_raw J _ R(rn f u)(rn f U)(rn f V)(rn f A)(rn f B)_ mr full).
 intros K g ur more sh0 dom cod;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use K(fun j=>g(f j))ur(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
 all:first [repeat rewrite rename_term_comp in sh0;exact sh0|repeat rewrite rename_term_comp in dom;exact dom|repeat rewrite rename_term_comp in cod;exact cod].
Qed.

(** The subject ReadN supplies the beta receipt at its raw argument, before
    any decision about that argument's normalization history. *)
Theorem subject G Q n u name A b x ar fr h F (mq:derives G(conditions Q))(idx:derives G(raw Q Natural[name;Zero]))
 (copy:derives G(raw Q Substitute[Zero;u;var name;fr]))(actual:derives G(Eq u(lam A b)))
 (shape:derives G(Eq x(app fr ar)))(rd:derives G(read Q n x h F)):derives G(recpt Q n ar b F).
Proof.
 pose(eq0:=ArithmeticSelectedSubstitutionLeaves.selected_cross G _ _ _ _ name u fr(original_model _ _ mq)(original_model _ _ mq)idx copy).
 pose(eq1:=transitivity _ _ _ _ shape (ArithmeticBinaryConstructors.binary_equal G TApp fr ar(lam A b)ar(transitivity _ _ _ _ eq0 actual)(eq_reflexivity _ _))).
 eapply(ArithmeticFusedDirectSortRead.subject G Q n A b ar h F mq);eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
Qed.
End ArithmeticFusedSelectedSortHead.
Print Assumptions ArithmeticFusedSelectedSortHead.at_variable.
Print Assumptions ArithmeticFusedSelectedSortHead.subject.
