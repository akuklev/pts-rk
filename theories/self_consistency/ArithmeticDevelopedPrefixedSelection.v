(** At the first sweep after an offset prefix, follow the actual signed
    application spine down to the occurrence of the selected variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticGroundHornSyntax ArithmeticContextInsertionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedSelectedQueryPolicy ArithmeticDevelopedSelectedSpine ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedPrefixDemand ArithmeticDevelopedOffsetInduction ArithmeticUniformStampObservers
 ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedSpineSweepChildren
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineFold
 ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineLocate ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedCopiedSpineGrade
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedTypedMark ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDigitSubstitution ArithmeticCheckerFacts ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticDevelopedOperandAncestry.
Module ArithmeticDevelopedPrefixedSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation sel:=ArithmeticFusedOccurrenceCopySpineTerminal.selected.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation line:=ArithmeticDevelopedSpineSweepDemand.line.
Local Abbreviation sm:=ArithmeticDevelopedSpineSweepDemand.motive. Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge.
Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation value:=ArithmeticDevelopedSelectedSpine.result.
Local Abbreviation answer:=ArithmeticDevelopedPrefixedSpineFrame.answer.
Local Abbreviation ask:=ArithmeticDevelopedPrefixDemand.motive. Local Abbreviation obs:=ArithmeticDevelopedPrefixDemand.observer.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation pre:=ArithmeticDevelopedPrefixDemand.path.
Local Abbreviation model:=ArithmeticUniformStampObservers.models.
Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Definition required (products:bool) T:=if products then product T else Eq Zero Zero.
Definition guarded (products:bool) T F:=if products then Imp(product T)F else F.
Lemma product_sub T f:subst_formula f(product T)=product(subst_term f T).
Proof. unfold product;rewrite ArithmeticGroundHornSyntax.block_subst;cbn[subst_formula];rewrite ArithmeticGroundHornSyntax.lifted_up,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition guard (products:bool)(R:ArithmeticRankedOccurrenceInduction.motive):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e d t T l u a=>guarded products T(ArithmeticRankedOccurrenceInduction.test R e d t T l u a))_ _ _ _).
 - intros;destruct products;[apply bounded_imp;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|]|];apply ArithmeticRankedOccurrenceInduction.test_bounded.
 - intros e q d t T l u a eq;unfold guarded;rewrite(ArithmeticRankedOccurrenceInduction.test_ext R _ _ _ _ _ _ _ _ eq);reflexivity.
 - intros;destruct products;cbn[guarded rename_formula];rewrite ?ArithmeticFusedPathDeclarationRecoveredProduct.product_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity.
 - intros;destruct products;cbn[guarded subst_formula];rewrite ?product_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity.
Defined.
Lemma assume_required G bit T A (step:derives(required bit T::G)A):derives G(guarded bit T A).
Proof. destruct bit;[apply imp_intro;exact step|eapply imp_elim;[apply imp_intro;exact step|apply eq_reflexivity]]. Qed.
Lemma at_product_type G bit A B F (step:derives G(guarded bit(pi A B)F)):derives G F.
Proof. destruct bit;[eapply imp_elim;[exact step|exact(ArithmeticFusedPathDeclarationRecoveredProduct.put G _ A B(eq_reflexivity _ _))]|exact step]. Qed.
(** Slots 22 and 23 contain the caller's selection table and its bound.
    Evaluate the initially selected grade at the current valuation. *)
Definition lexical grade (e:nat->term) t l:=ArithmeticSelectedStampProgram.selected(e 22)(e 23)(e 1)(e 3)t l(subst_term(env e)grade).
Lemma lexical_ext grade e z t l (eq:forall i,e i=z i):lexical grade e t l=lexical grade z t l.
Proof. unfold lexical;rewrite(eq 22),(eq 23),(eq 1),(eq 3);f_equal;apply subst_term_ext;intro i;apply eq. Qed.
Local Abbreviation route:=ArithmeticDevelopedOperandAncestry.route.
Local Abbreviation visit:=ArithmeticDevelopedOperandAncestry.visits.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition guarded_node (where0:option route) grade (e:nat->term) t l:=let choice:=lexical grade e t l in
 match where0 with Some h=>And choice(test(visit h)e Zero t Zero l Zero Zero)|None=>choice end.
Lemma node_ext scope grade e z t l(eq:forall i,e i=z i):guarded_node scope grade e t l=guarded_node scope grade z t l.
Proof. destruct scope;unfold guarded_node;rewrite(lexical_ext grade e z _ _ eq),?(ArithmeticRankedOccurrenceInduction.test_ext _ e z _ _ _ _ _ _ eq);reflexivity. Qed.
Lemma node_ren scope grade e t l f:rename_formula f(guarded_node scope grade e t l)=guarded_node scope grade(rr f e)(rn f t)(rn f l).
Proof. destruct scope;unfold guarded_node,lexical;cbn[rename_formula];rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticDigitSubstitution.rename_subst_term,?ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma node_sub scope grade e t l f:subst_formula f(guarded_node scope grade e t l)=guarded_node scope grade(ArithmeticSuperdevelopmentSubstitutionInduction.sub f e)(subst_term f t)(subst_term f l).
Proof. destruct scope;unfold guarded_node,lexical;cbn[subst_formula];rewrite ArithmeticSelectedStampProgram.selected_subst,ArithmeticSubstitutionComposition.term_comp,?ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma node_bounded scope grade e t l:bounded(guarded_node scope grade e t l).
Proof. destruct scope;[apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Definition inputs (tracked bit:bool) scope grade e t T l:=if tracked then And(required bit T)(guarded_node scope grade e t l) else required bit T.
Definition guarded_input (tracked bit:bool) scope grade e t T l A:=if tracked then Imp(inputs true bit scope grade e t T l)A else guarded bit T A.
Definition qualified (tracked bit:bool) (scope:option route) (grade:term) (R:ArithmeticRankedOccurrenceInduction.motive):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 destruct tracked;[|exact(guard bit R)].
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e d t T l u a=>guarded_input true bit scope grade e t T l(ArithmeticRankedOccurrenceInduction.test R e d t T l u a))_ _ _ _).
 - intros;apply bounded_imp;[apply bounded_and;[destruct bit;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|apply bounded_eq]|apply node_bounded]|apply ArithmeticRankedOccurrenceInduction.test_bounded].
 - intros e z d t T l u a eq;unfold guarded_input,inputs;rewrite(node_ext scope grade e z _ _ eq),(ArithmeticRankedOccurrenceInduction.test_ext R _ _ _ _ _ _ _ _ eq);reflexivity.
 - intros;destruct bit;unfold guarded_input,inputs,required;cbn[rename_formula rename_term];rewrite ?ArithmeticFusedPathDeclarationRecoveredProduct.product_ren,
    node_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity.
 - intros;destruct bit;unfold guarded_input,inputs,required;cbn[subst_formula subst_term];rewrite ?product_sub,
    node_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity.
Defined.
Lemma introduce G tracked bit scope grade e d t T l u a R
 (h:derives(inputs tracked bit scope grade e t T l::G)(ArithmeticRankedOccurrenceInduction.test R e d t T l u a)):
 derives G(ArithmeticRankedOccurrenceInduction.test(qualified tracked bit scope grade R)e d t T l u a).
Proof. destruct tracked;[apply imp_intro;exact h|apply assume_required;exact h]. Qed.
Lemma require G tracked bit scope grade e d t T l u a R
 (h:derives G(ArithmeticRankedOccurrenceInduction.test(qualified tracked bit scope grade R)e d t T l u a))
 (ok:derives G(inputs tracked bit scope grade e t T l)):derives G(ArithmeticRankedOccurrenceInduction.test R e d t T l u a).
Proof. destruct tracked;[eapply imp_elim;[exact h|exact ok]|destruct bit;[eapply imp_elim;[exact h|exact ok]|exact h]]. Qed.
Definition support (tracked:bool) G V Z W R:Type:=if tracked then derives G(ArithmeticSelectedStampProgram.model V R(Succ W)Z) else unit.
Definition root_access (scope:option route) G:Type:=match scope with Some h=>derives G(ArithmeticDevelopedOperandAncestry.supports h)|None=>unit end.
Lemma left_input tracked bit scope grade G J g e z W R f x T o (more:mv G J g)(ez:forall i,z i=rn g(wire e i))
 (model0:support tracked G(wire e 23)(wire e 22)W R)(bank:root_access scope G)(parent:derives J(inputs tracked bit scope grade z(app f x)T(label o))):
 derives J(inputs tracked bit scope grade z f(pi(o 0)(o 1))(o 10)).
Proof.
 assert(pi0:derives J(required bit(pi(o 0)(o 1))))by(destruct bit;[exact(ArithmeticFusedPathDeclarationRecoveredProduct.put J _ (o 0)(o 1)(eq_reflexivity _ _))|apply eq_reflexivity]).
 destruct tracked;[apply and_intro;[exact pi0|]|exact pi0].
 pose proof(more _ model0)as m;rewrite ArithmeticSelectedStampProgram.model_rename,<-(ez 23),<-(ez 22)in m.
 pose(node:=and_right _ _ _ parent).
 assert(sel0:derives J(lexical grade z(app f x)(label o)))by(destruct scope;[exact(and_left _ _ _ node)|exact node]).
 pose(left:=and_left _ _ _ (ArithmeticSelectedStampViews.application J(z 23)(z 22)(rn g W)(rn g R)(z 1)(z 3)f x(o 10)(o 12)(o 5)(subst_term(env z)grade)m sel0)).
 destruct scope as [r0|];[apply and_intro;[exact left|]|exact left].
 pose proof(more _ bank)as bank1;rewrite ArithmeticDevelopedOperandAncestry.supports_ren,<-(ArithmeticDevelopedOperandAncestry.at_env r0 e g z ez)in bank1.
 pose(parent_path:=and_right _ _ _ node);apply and_intro.
 - exact(ArithmeticDevelopedOperandAncestry.child J _ (z 2)f x(o 5)(o 10)(o 12)false(and_left _ _ _ parent_path)bank1).
 - eapply ArithmeticOrderDeductions.transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound J TApp f x))|exact(and_right _ _ _ parent_path)].
Qed.
Definition terminal G A X e:=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=rx g X->forall f x T o uf ux bl br,
 node J Y z f x T o uf ux bl br->derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->
 derives J(sel Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->
 forall K h F L,mv J K h->bounds K(obs(rr h z))(rn h(z 31))(rn h(app uf ux))(rn h(tag(o 5)bl br))->
 bounds K(obs(rr h z))(rn h(z 30))F L->derives K(pre(rr h z)(rn h(app uf ux))(rn h(tag(o 5)bl br))F L)->
 forall I v y b,mv K I v->derives I(edge(rr v(rr h z))(rn v F)(rn v L)y b)->derives I(rename_formula v(rename_formula h(rename_formula g A))).
Definition terminal_with (tracked bit:bool) scope grade G A X e:=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=rx g X->forall f x T o uf ux bl br,
 node J Y z f x T o uf ux bl br->derives J(inputs tracked bit scope grade z(app f x)T(label o))->derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->
 derives J(sel Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->
 forall K h F L,mv J K h->bounds K(obs(rr h z))(rn h(z 31))(rn h(app uf ux))(rn h(tag(o 5)bl br))->
 bounds K(obs(rr h z))(rn h(z 30))F L->derives K(pre(rr h z)(rn h(app uf ux))(rn h(tag(o 5)bl br))F L)->
 forall I v y b,mv K I v->derives I(edge(rr v(rr h z))(rn v F)(rn v L)y b)->derives I(rename_formula v(rename_formula h(rename_formula g A))).
Definition terminal_for bit G A X e:=terminal_with false bit None Zero G A X e.
Lemma handlers_with tracked bit scope grade G A small X e W R (bank:root_access scope G)(sg:support tracked G(wire e 23)(wire e 22)W R)(mp:derives G(model(obs(wire e))))(tab:derives G(tables(grid(wire e))))(go:terminal_with tracked bit scope grade G A X(wire e)):
 ArithmeticFusedOccurrenceCopySpineFold.methods G(qualified tracked bit scope grade(ask(answer A small)))X(wire e).
Proof.
 constructor.
 - intros J0 g z Y mv0 eq ey f x T o uf ux bl br fr0 dec0 which0.
   apply introduce;pose(H0:=inputs tracked bit scope grade z(app f x)T(label o));pose(J:=H0::J0).
   pose(m:=fun B(v:derives G B)=>under _ H0 _ (mv0 _ v)).
   pose(fr:=ArithmeticFusedOccurrenceCopySpineFold.weaken J0 H0 Y z f x T o uf ux bl br fr0).
   pose(dec:=under _ H0 _ dec0);pose(which:=under _ H0 _ which0).
   destruct fr as [orig fn arg left right src joined].
   pose(fr:=ArithmeticFusedOccurrenceCopySpineFrame.Frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ orig fn arg left right src joined).
   eapply or_elim;[exact which| |].
   + match goal with |-derives ?F _=>assert(st:derives F (inert(cap z)(app uf ux)))end.
     { eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined)|].
       eapply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ left)]. }
     apply ArithmeticDevelopedPrefixDemand.introduce;intros K h F L more _ _ _.
     apply ArithmeticDevelopedSpineSweepDemand.introduce;intros I v y b upper _;apply or_left.
     pose proof(more _ st)as ok;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in ok.
     pose proof(upper _ ok)as ok1;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in ok1;exact ok1.
   + match goal with |-derives (?H::?K) _=>pose(m1:=fun B(v:derives G B)=>under J H _ (m _ v));pose(fr1:=ArithmeticFusedOccurrenceCopySpineFold.weaken J H Y z f x T o uf ux bl br fr);pose(sel0:=here K H)end.
     apply ArithmeticDevelopedPrefixDemand.introduce;intros K h F L more start stop path.
     apply ArithmeticDevelopedSpineSweepDemand.introduce;intros I v y b upper op;apply or_right.
     pose(paid:=go _ g z Y m1 eq ey _ _ _ _ _ _ _ _ fr1(under _ _ _ (here J0 H0))(under _ _ _ dec)sel0 K h F L more start stop path I v y b upper op).
     assert(env0:forall i,env(rr v(rr h z))i=Var(v(h(g i))))by(intro i;unfold env,rr;rewrite eq;change(rn v(rn h(rn g(env(wire e)i)))=Var(v(h(g i))));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity).
     rewrite(ArithmeticFormulaSubstitution.subst_formula_ext A _ _ env0),ArithmeticDomainSyntax.variables_substitution.
     rewrite !ArithmeticDomainSyntax.rename_formula_comp in paid;exact paid.
 - intros J g z Y m eq ey f x T o uf ux bl br fr hd prior.
   assert(model:derives J(tables(grid z))).
   { pose proof(m _ tab)as h;unfold tables in h|-*;rewrite ArithmeticLiftedPassProgram.model_ren in h;unfold grid;repeat rewrite eq;exact h. }
   assert(phys:derives J(ArithmeticUniformStampObservers.models(obs z))).
   { pose proof(m _ mp)as h;rewrite ArithmeticUniformStampObservers.models_ren in h.
     unfold ArithmeticUniformStampObservers.models,ArithmeticUniformStampObservers.ceiling_size,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size,obs,rr in h|-*.
     repeat rewrite eq;exact h. }
   destruct fr as [orig fn arg left right src joined].
   apply introduce.
   match goal with |-derives (?H::_) _=>pose(wk:=fun B(v:derives G B)=>under J H _ (m _ v))end.
   pose(enabled:=left_input tracked bit scope grade G _ g e z W R f x T o wk eq sg bank(here _ _)).
   pose(ih:=require _ tracked bit scope grade z Zero f(pi(o 0)(o 1))(o 10)uf bl _ (under _ _ _ prior)enabled).
   exact(ArithmeticDevelopedPrefixedSpineFrame.extend _ A small z uf ux bl br(o 5)(under _ _ _ phys)(under _ _ _ model)(under _ _ _ (ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined))ih).
Qed.
Lemma handlers_for bit G A small X e(mp:derives G(model(obs(wire e))))(tab:derives G(tables(grid(wire e))))(go:terminal_for bit G A X(wire e)):
 ArithmeticFusedOccurrenceCopySpineFold.methods G(guard bit(ask(answer A small)))X(wire e).
Proof. exact(handlers_with false bit None Zero G A small X e Zero Zero tt tt mp tab go). Qed.
Lemma handlers G A small X e(mp:derives G(model(obs(wire e))))(tab:derives G(tables(grid(wire e))))(go:terminal G A X(wire e)):
 ArithmeticFusedOccurrenceCopySpineFold.methods G(ask(answer A small))X(wire e).
Proof.
 assert(rec:terminal_for false G A X(wire e)).
 { intros J g z Y ext eq ey f x T o uf ux bl br frame ok;exact(go J g z Y ext eq ey f x T o uf ux bl br frame). }
 pose(ops:=handlers_for false G A small X e mp tab rec).
 constructor;[exact(ArithmeticFusedOccurrenceCopySpineFold.terminal _ _ _ _ ops)|exact(ArithmeticFusedOccurrenceCopySpineFold.extend _ _ _ _ ops)].
Qed.
Theorem at_copy G A (small:bounded A) X e t T l u a F L y b (check:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (hd:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(typed:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (cop:derives G(ArithmeticOccurrenceCopyDescent.move(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))
 (mp:derives G(model(obs(wire e))))(src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)
 (path:derives G(pre(wire e)u a F L))(tab:derives G(tables(grid(wire e))))(step:derives G(edge(wire e)F L y b))(go:terminal G A X(wire e)):derives G A.
Proof.
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_checked G(ask(answer A small))X(wire e)t T l u a check chart machine(handlers G A small X e mp tab go)hd typed cop).
 pose(at_end:=ArithmeticDevelopedPrefixDemand.use G(answer A small)(wire e)u a F L rows src dst path).
 pose(out:=ArithmeticDevelopedSpineSweepDemand.use G(answer A small)(wire e)u Zero Zero F L y b at_end step).
 eapply or_elim;[exact out|apply false_elim;eapply imp_elim;[apply under;exact active|apply here]|].
 pose(eq:=ArithmeticFormulaSubstitution.subst_formula_ext A(env(wire e))Var(ArithmeticFusedSelectedQueryPolicy.own_variable e));rewrite ArithmeticFormulaSubstitution.subst_formula_identity in eq.
 exact(eq_rect _ (fun B=>derives (subst_formula(env(wire e))A::G)B)(here _ _) _ eq).
Qed.
Theorem at_product G A (small:bounded A) X e t T l u a F L y b (check:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (hd:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(typed:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (cop:derives G(ArithmeticOccurrenceCopyDescent.move(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))
 (mp:derives G(model(obs(wire e))))(src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)
 (path:derives G(pre(wire e)u a F L))(tab:derives G(tables(grid(wire e))))(step:derives G(edge(wire e)F L y b))(is_pi:derives G(product T))(go:terminal_for true G A X(wire e)):derives G A.
Proof.
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_checked G(guard true(ask(answer A small)))X(wire e)t T l u a check chart machine(handlers_for true G A small X e mp tab go)hd typed cop).
 pose(at_end:=ArithmeticDevelopedPrefixDemand.use G(answer A small)(wire e)u a F L (imp_elim _ _ _ rows is_pi) src dst path).
 pose(out:=ArithmeticDevelopedSpineSweepDemand.use G(answer A small)(wire e)u Zero Zero F L y b at_end step).
 eapply or_elim;[exact out|apply false_elim;eapply imp_elim;[apply under;exact active|apply here]|].
 pose(eq:=ArithmeticFormulaSubstitution.subst_formula_ext A(env(wire e))Var(ArithmeticFusedSelectedQueryPolicy.own_variable e));rewrite ArithmeticFormulaSubstitution.subst_formula_identity in eq.
 exact(eq_rect _ (fun B=>derives (subst_formula(env(wire e))A::G)B)(here _ _) _ eq).
Qed.
Theorem at_tracked G bit scope grade W R A (small:bounded A) X e t T l u a F L y b (check:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (hd:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(typed:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (cop:derives G(ArithmeticOccurrenceCopyDescent.move(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))
 (mp:derives G(model(obs(wire e))))(src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)
 (path:derives G(pre(wire e)u a F L))(tab:derives G(tables(grid(wire e))))(step:derives G(edge(wire e)F L y b))(is_pi:derives G(required bit T))(bank:root_access scope G)(sg:support true G(wire e 23)(wire e 22)W R)(selected:derives G(guarded_node scope grade(wire e)t l))(go:terminal_with true bit scope grade G A X(wire e)):derives G A.
Proof.
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_checked G(qualified true bit scope grade(ask(answer A small)))X(wire e)t T l u a check chart machine(handlers_with true bit scope grade G A small X e W R bank sg mp tab go)hd typed cop).
 pose(at_end:=ArithmeticDevelopedPrefixDemand.use G(answer A small)(wire e)u a F L (imp_elim _ _ _ rows (and_intro _ _ _ is_pi selected)) src dst path).
 pose(out:=ArithmeticDevelopedSpineSweepDemand.use G(answer A small)(wire e)u Zero Zero F L y b at_end step).
 eapply or_elim;[exact out|apply false_elim;eapply imp_elim;[apply under;exact active|apply here]|].
 pose(eq:=ArithmeticFormulaSubstitution.subst_formula_ext A(env(wire e))Var(ArithmeticFusedSelectedQueryPolicy.own_variable e));rewrite ArithmeticFormulaSubstitution.subst_formula_identity in eq.
 exact(eq_rect _ (fun B=>derives (subst_formula(env(wire e))A::G)B)(here _ _) _ eq).
Qed.
Theorem at_tracked_product G scope grade W R A (small:bounded A) X e t T l u a F L y b (check:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (hd:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(typed:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (cop:derives G(ArithmeticOccurrenceCopyDescent.move(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))
 (mp:derives G(model(obs(wire e))))(src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)
 (path:derives G(pre(wire e)u a F L))(tab:derives G(tables(grid(wire e))))(step:derives G(edge(wire e)F L y b))(is_pi:derives G(product T))(bank:root_access scope G)(sg:support true G(wire e 23)(wire e 22)W R)(selected:derives G(guarded_node scope grade(wire e)t l))(go:terminal_with true true scope grade G A X(wire e)):derives G A.
Proof. exact(at_tracked G true scope grade W R A small X e t T l u a F L y b check chart machine hd typed cop active mp src dst path tab step is_pi bank sg selected go). Qed.
Theorem at_selected_product G grade W R A (small:bounded A) X e t T l u a F L y b (check:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (hd:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(typed:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (cop:derives G(ArithmeticOccurrenceCopyDescent.move(box e)(e 3)(e 4)(e 5)t l u a))(active:derives G(Not(inert(cap e)u)))
 (mp:derives G(model(obs(wire e))))(src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)
 (path:derives G(pre(wire e)u a F L))(tab:derives G(tables(grid(wire e))))(step:derives G(edge(wire e)F L y b))(is_pi:derives G(product T))(sg:support true G(wire e 23)(wire e 22)W R)(selected:derives G(lexical grade(wire e)t l))(go:terminal_with true true None grade G A X(wire e)):derives G A.
Proof. exact(at_tracked_product G None grade W R A small X e t T l u a F L y b check chart machine hd typed cop active mp src dst path tab step is_pi tt sg selected go). Qed.
End ArithmeticDevelopedPrefixedSelection.
Print Assumptions ArithmeticDevelopedPrefixedSelection.at_copy.
Print Assumptions ArithmeticDevelopedPrefixedSelection.at_product.
Print Assumptions ArithmeticDevelopedPrefixedSelection.at_selected_product.
