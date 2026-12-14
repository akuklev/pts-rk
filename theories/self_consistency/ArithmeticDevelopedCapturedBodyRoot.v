(** Rebase a captured application at the body of the original signed callee.
    The new source context is the callee's extended context. The replacement
    and both substitution tables come from the current physical firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
 StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampWitness ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedLambdaComparison
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedInitialize ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticDevelopedRegisteredChildren ArithmeticFusedSelectedIndexedQuery
 ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup ArithmeticDevelopedSelectedBody ArithmeticOriginalApplicationOccurrences
 ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformSweepProvenance ArithmeticLiftedPassStorage
 ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSymbolicZeroSweep
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyAddress ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticQuantifierBlocks ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticGuardedStampViews ArithmeticGuardedStampProgram ArithmeticFusedSelectedApplication ArithmeticPairDeductions EAProofTactics.
Module ArithmeticDevelopedCapturedBodyRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry.
Local Abbreviation selected X:=(ArithmeticSelectedStampStorage.sel(obs X)(ArithmeticSelectedStampWitness.selections X)).
Local Abbreviation bank:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation copy:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation funds:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation path_table X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(ArithmeticFusedSelectedQuerySource.width X w))).
Local Abbreviation entry:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation extend:=(binary GExtend). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

(** Coordinates used by the existing indexed registration. *)
Definition booking N E n arg label price (machine:fs) body body_label (i:nat):=
 nth i[N;E;Zero;n;Zero;arg;label;price;machine 0;machine 1;machine 2;machine 3;body;body_label]Zero.
(* Only the fourteen source and substitution fields enter this registration. *)
Definition under_table (w:fs) table i:=nth i[w 0;w 1;w 2;w 3;w 4;w 5;w 6;w 7;w 8;w 9;w 10;w 11;w 12;w 13;table]Zero.
Definition root (w:fs) i:=nth i[w 0;w 1;Zero;w 4;w 3;w 5]Zero.
Definition registered X Z P w table out label C g h:=
 let b:=under_table w table in
 And(funds X P b)(And(ArithmeticFusedSelectedIndexedPath.resources X b)
   (entry X Z P b(root b)(b 12)(b 13)out label C g h)).

Local Definition source X Z(w:fs) out label C g h:=
 And(And(node X Z(w 0)(w 1)(w 12)C(w 13))(And(ty(obs X)(w 0)(w 1)(w 12)C)
    (And(normal(obs X)(w 0)(w 12))(rank(src X)Zero(w 0)(w 12)(w 13)g h))))
 (And(selected X(w 0)(w 4)(w 12)(w 13)(w 7))(copy(bank w)(w 4)(w 5)(w 6)(w 12)(w 13)out label)).

Local Lemma source_ren X Z w out label C g h f:
 rename_formula f(source X Z w out label C g h)=source(rx f X)(rn f Z)(rr f w)(rn f out)(rn f label)(rn f C)(rn f g)(rn f h).
Proof.
 unfold source,selected,ArithmeticSelectedStampStorage.sel,rank;cbn[rename_formula].
 rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
  ArithmeticRankedRedexProgram.fact_rename,ArithmeticSelectedStampProgram.selected_rename,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity.
Qed.

Local Lemma install G X Z P w table out label C g h
 (md:derives G(ready X))(fund:derives G(funds X P w))(chart:derives G(path_table X w table))
 (data:derives G(source X Z w out label C g h)):derives G(registered X Z P w table out label C g h).
Proof.
 pose(b:=under_table w table).
 pose(payload:=and_left _ _ _ data). pose(facts:=and_right _ _ _ data).
 pose(typed:=and_left _ _ _ (and_right _ _ _ payload)).
 pose(pos:=ArithmeticFusedSelectedIndexedPosition.start G X P b(w 12)C(w 13)out label md fund typed(and_left _ _ _ facts)(and_right _ _ _ facts)).
 pose(placed:=ArithmeticFusedSelectedIndexedPath.initialize G X P b C out label pos typed chart).
 apply and_intro;[exact fund|apply and_intro;[exact(and_left _ _ _ placed)|apply and_intro;[exact(and_right _ _ _ placed)|exact payload]]].
Qed.

Local Lemma with_table G X Z P w out label C g h result (md:derives G(ready X))(fund:derives G(funds X P w))
 (data:derives G(source X Z w out label C g h))
 (go:forall J f table,mv G J f->derives J(registered(rx f X)(rn f Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rr f w)table
     (rn f out)(rn f label)(rn f C)(rn f g)(rn f h))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticFusedSelectedPath.fresh G(ArithmeticFusedSelectedPath.capacity(ArithmeticFusedSelectedQuerySource.width X w)))|].
 match goal with |- derives (?A::?J) _=>pose(later:=ArithmeticSourceModelWitnesses.under_binder G A);pose(J0:=A::J);pose proof(and_right _ _ _ (here J A))as table;change(derives J0(ArithmeticFusedSelectedPath.model(shift_term(ArithmeticFusedSelectedPath.capacity(ArithmeticFusedSelectedQuerySource.width X w)))(Var 0)))in table end.
 eapply(go _ S(Var 0)later),install.
 - lift later md ArithmeticSelectedStampLeaves.ready_ren.
 - lift later fund ArithmeticFusedSelectedPathStart.funded_ren.
 - unfold shift_term in table;rewrite ArithmeticFusedSelectedPathStart.width_ren in table;exact table.
 - lift later data source_ren.
Qed.

Local Lemma register G X Z w W R out label C g h result
 (md:derives G(ready X))(sy:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (scope:derives G(ArithmeticCheckerFacts.fact R(Succ W)Scope[w 3;w 5]))
 (data:derives G(source X Z w out label C g h))
 (go:forall J f P table,mv G J f->derives J(registered(rx f X)(rn f Z)P(rr f w)table
     (rn f out)(rn f label)(rn f C)(rn f g)(rn f h))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedPathStart.allocate G X w W R result sy scope).
 intros J f P more fund.
 eapply(with_table J(rx f X)(rn f Z)P(rr f w)(rn f out)(rn f label)(rn f C)(rn f g)(rn f h)(rename_formula f result));
 [lift more md ArithmeticSelectedStampLeaves.ready_ren|exact fund|lift more data source_ren|].
 intros K z table later reg.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go K(fun i=>z(f i))(ArithmeticOffsetSubstitutionSetup.rename_parameters z P)table(ArithmeticSourceStageSelection.compose _ _ _ _ _ more later)).
 unfold rr,ArithmeticSuperdevelopmentSubstitutionInduction.ren in reg|-*.
 rewrite ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in reg.
 unfold registered,under_table in reg|-*;rewrite !rename_term_comp in reg;exact reg.
Qed.


Local Lemma at_application G X Z N E t f x C l (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))
 (old:derives G(node X Z N E t C l))(raw:derives G(Eq t(app f x))):derives G(normal(obs X)N t).
Proof.
 assert(row:derives G(node X Z N E(app f x)C l))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 eapply(ArithmeticFusedSelectedTypedMarkView.application G X Z N E f x C l _ chart row).
 intros J z o more lab caller fn arg;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof(more _ raw)as public;cbn[rename_formula]in public;rewrite ArithmeticBinaryConstructors.binary_rename in public.
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ caller))];eqs.
Qed.

Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation orig:=ArithmeticFusedSelectedIndexedInitialize.origin.
Local Abbreviation app0:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation label0:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.

(** The continuation receives the checker and the path table produced in EA,
    both original sorted classifier components, and the indexed entry for the
    actual substituted body. Its grade is the returned binder's body grade. *)
Definition use_root G X Z N D T p d C (s r:fs) label result :=
 let w:=booking(Succ N)(extend D(r 2))(s 1)(r 6)(r 7)(r 14)(tables p s r d C)(r 3)(r 11) in
 forall J f P table B h ca cb,mv G J f->
 derives J(Eq(rn f T)(pi(rn f(r 2))B))->
 derives J(grades(obs(rx f X))(rn f N)(rn f D)(rn f(r 2))B ca(rn f(r 14))cb(rn f(r 13)))->
 derives J(registered(rx f X)(rn f Z)P(rr f w)table(rn f(r 9))(rn f label)B(rn f(r 13))h)->
 derives J(rename_formula f result).

Local Lemma from_callee G X Z N D t T mark v h p d old (s r:fs) L C label hf f x result
 (md:derives G(ready X))(chart:derives G(graph X Z))(original:derives G(signed X Z N D t T v mark h))
 (callee:derives G(Eq t(lam(r 2)(r 3))))(stamped:derives G(Eq mark(r 4)))
 (body_app:derives G(Eq(r 3)(app f x)))(F:frame G p old s d r L)(cp:derives G(cert(worker p s r d)C label hf))
 (go:use_root G X Z N D T p d C s r label result):derives G result.
Proof.
 pose(parts:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F).
 assert(whole:derives G(Eq mark(bind(s 6)(r 14)(r 10)(r 11))))by(eapply transitivity;[exact stamped|exact(and_left _ _ _ parts)]).
 assert(rt:derives G(rank(pars p)d(s 1)t mark(s 6)(r 5))).
 {assert(observed:derives G(rank(pars p)d(s 1)(lam(r 2)(r 3))(r 4)(s 6)(r 5)))by exact(and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.left _ _ _ _ _ _ _ F))).
  eapply ArithmeticFactTransport.transport;[|exact observed];eqs. }
 pose(rd:=ArithmeticFusedOccurrenceCopyInterface.from_rows G(pars p)d(s 1)t mark(s 6)(r 5)(r 2)(r 3)(r 10)(r 11)(r 14)(r 13)(r 12)(r 15)(r 16)callee whole rt (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ parts)))(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 pose(selected0:=ArithmeticGuardedStampViews.binder G(ArithmeticSelectedStampStorage.size(obs X))(ArithmeticSelectedStampWitness.selections X)(ArithmeticSelectedStampWitness.binders X)
    N(r 2)(r 3)(r 10)(r 11)(s 6)(r 14)true (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ md))))).
 assert(gd:derives G(ArithmeticSelectedStampStorage.guard(obs X)(ArithmeticSelectedStampWitness.binders X)N t mark))by exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ original))).
 assert(gb:derives G(ArithmeticSelectedStampStorage.guard(obs X)(ArithmeticSelectedStampWitness.binders X)N(lam(r 2)(r 3))(bind(s 6)(r 14)(r 10)(r 11))))by
  (eapply ArithmeticFactTransport.transport;[|exact gd];eqs).
 pose(sel:=and_right _ _ _ (and_right _ _ _ (selected0 gb))).
 pose(inner:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose(w:=booking(Succ N)(extend D(r 2))(s 1)(r 6)(r 7)(r 14)(tables p s r d C)(r 3)(r 11)).
 pose(machine:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 eapply(ArithmeticDevelopedSelectedBody.from_observer G(pars p)(s 1)X Z N D t T mark(r 14)(r 13)result chart (and_left _ _ _ (and_right _ _ _ md))
   (and_right _ _ _ original)(and_left _ _ _ (and_right _ _ _ machine))rd).
 intros J z u more fits data.
 pose proof(more _ callee)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 pose(raw0:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ data))lit).
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ raw0).
 pose(bod:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ raw0).
 pose proof(more _ whole)as pr;cbn[rename_formula]in pr;unfold bind in pr;rewrite !ArithmeticCallSyntax.pair_rename in pr.
 pose(labels:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))))pr).
 pose(bl:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 pose(eq_ctx:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ (eq_reflexivity _ (rn z D))ann).
 assert(ctx:derives J(Eq(extend(rn z D)(u 0))(rr z w 1)))by(change(derives J(Eq(extend(rn z D)(u 0))(rn z(extend D(r 2)))));rewrite ArithmeticBinaryConstructors.binary_rename;exact eq_ctx).
 pose(rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose(row:=and_left _ _ _ (and_right _ _ _ rest)).
 pose(typ:=and_left _ _ _ rest).
 pose(cost:=and_right _ _ _ (and_right _ _ _ rest)).
 assert(node0:derives J(node(rx z X)(rn z Z)(rr z w 0)(rr z w 1)(rr z w 12)(u 4)(rr z w 13)))by
  (eapply ArithmeticFactTransport.transport;[|exact row];eqs).
 assert(ty0:derives J(ty(obs(rx z X))(rr z w 0)(rr z w 1)(rr z w 12)(u 4)))by
  (eapply ArithmeticFactTransport.transport;[|exact typ];eqs).
 pose proof(more _ body_app)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose(nf:=at_application J(rx z X)(rn z Z)(rr z w 0)(rr z w 1)(rr z w 12)(rn z f)(rn z x)(u 4)(rr z w 13)ltac:(lift more chart ArithmeticFusedSelectedTypedMarkTable.model_ren)node0 shape).
 assert(basis:derives J(source(rx z X)(rn z Z)(rr z w)(rn z(r 9))(rn z label)(u 4)(rn z(r 13))(u 11))).
 {apply and_intro;[apply and_intro;[exact node0|apply and_intro;[exact ty0|apply and_intro;[exact nf|]]]|apply and_intro].
  - eapply ArithmeticFactTransport.transport;[|exact cost];eqs.
  - pose proof(more _ sel)as ss;rewrite ArithmeticSelectedStampProgram.selected_rename in ss;exact ss.
  - pose proof(more _ (and_right _ _ _ inner))as cc;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cc;exact cc. }
 pose(seed_prices:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 assert(prices:derives J(grades(obs(rx z X))(rn z N)(rn z D)(rn z(r 2))(u 4)(u 3)(rn z(r 14))(u 9)(rn z(r 13)))).
 {apply and_intro;apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ seed_prices))]|exact(and_right _ _ _ (and_left _ _ _ seed_prices))|eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ seed_prices))]|exact(and_right _ _ _ (and_right _ _ _ seed_prices))];eqs. }
 assert(decl:derives J(Eq(rn z T)(pi(rn z(r 2))(u 4))))by(eapply transitivity;[exact(and_left _ _ _ (and_right _ _ _ data))|apply ArithmeticBinaryConstructors.binary_equal;eqs]).
 eapply(register J(rx z X)(rn z Z)(rr z w)(rn z(p 1))(rn z(p 3))(rn z(r 9))(rn z label)(u 4)(rn z(r 13))(u 11)(rename_formula z result));
 [lift more md ArithmeticSelectedStampLeaves.ready_ren|lift more (and_left _ _ _ machine) ArithmeticCheckerFacts.model_rename|
 lift more (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ F) ArithmeticCheckerFacts.fact_rename|exact basis|].
 intros K a P table later reg.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go K(fun i=>a(z i))P table(rn a(u 4))(rn a(u 11))(rn a(u 3))(rn a(u 9))(ArithmeticSourceStageSelection.compose _ _ _ _ _ more later)).
 - pose proof(later _ decl)as val;cbn[rename_formula]in val;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in val;exact val.
 - pose proof(later _ prices)as px;rewrite ArithmeticRankedLookupInterfaces.grades_ren,!rename_term_comp in px;rewrite <-(ArithmeticSelectedStampWitness.ren_comp X z a);exact px.
 - unfold registered,under_table,rr,ArithmeticSuperdevelopmentSubstitutionInduction.ren in reg|-*;rewrite ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in reg;exact reg.
Qed.

(** At the first firing of the originally selected callee, its zero-cap
    signed row fixes the actual operator pass. Rebase at the application
    in that lambda's body, with the argument returned by the right pass. *)
Theorem at_firing G X Z w p q D V T d oh th flag Q policy L old s r C label h
 old_f old_x old_j old_fl old_xl f x result
 (initial:derives G(orig X Z w p D V T(app0 s)(label0 s)d oh th Zero flag))
 (old_raw:derives G(Eq(w 12)(app old_f old_x)))(old_mark:derives G(Eq(w 13)(tag old_j old_fl old_xl)))
 (picked:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(bank w)(w 4)old_f))
 (pass_bank:derives G(ArithmeticLiftedPassStorage.ready p q))
 (children:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed Q policy)p d old s r))
 (F:frame G p old s d r L)(paid:derives G(cert(worker p s r d)C label h))
 (application:derives G(Eq(r 3)(app f x)))
 (go:use_root G X Z(w 3)D V p d C s r label result):derives G result.
Proof.
 assert(sg:derives G(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by field initial.
 assert(m:derives G(ArithmeticOccurrenceCopyDescent.models(bank w)))by field initial.
 assert(op:derives G(copy(bank w)(w 4)(w 5)(w 6)(w 12)(w 13)(app0 s)(label0 s)))by field initial.
 assert(cp:derives G(copy(bank w)(w 4)(w 5)(w 6)(app old_f old_x)(tag old_j old_fl old_xl)(app0 s)(label0 s))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ op)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ op)]];eqs. }
 pose(parts:=ArithmeticOccurrenceCopyDescent.application G(bank w)(w 4)(w 5)(w 6)old_f old_x old_fl old_xl old_j(s 2)(s 3)(s 4)(s 5)(s 10)m cp).
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G(bank w)(w 4)(w 5)(w 6)old_f old_fl(s 2)(s 4)m(and_left _ _ _ (and_right _ _ _ parts))picked).
 assert(original:derives G(rank(src X)Zero(w 3)(w 5)(w 6)(w 7)oh))by exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ sg)))).
 assert(at_left:derives G(rank(src X)Zero(w 3)(s 2)(s 4)(w 7)oh)).
 {eapply ArithmeticFactTransport.transport;[|exact original];eqs;apply symmetry;first[exact(and_left _ _ _ same)|exact(and_right _ _ _ same)]. }
 pose(core:=ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
      (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate policy)Q)Q)).
 pose(edges:=ArithmeticLiftedPassEdges.children G core p d(ArithmeticRankedRedexProgram.Application old)s _ _ _ _ _ _ children).
 pose(fixed:=ArithmeticFusedSymbolicZeroSweep.fixed G(src X)(ArithmeticLiftedPassStorage.fields p)(w 3)(s 2)(s 4)(w 7)oh(s 1)(lam(r 2)(r 3))(r 4)
   (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ initial))) at_left (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pass_bank)))(and_left _ _ _ edges)).
 eapply(from_callee G X Z(w 3)D(w 5)V(w 6)(w 7)oh p d old s r L C label h f x result);[field initial|field initial|exact sg| | |exact application|exact F|exact paid|exact go].
 - apply symmetry;exact(transitivity _ _ _ _ (and_left _ _ _ fixed)(and_left _ _ _ same)).
 - apply symmetry;exact(transitivity _ _ _ _ (and_right _ _ _ fixed)(and_right _ _ _ same)).
Qed.

Local Abbreviation pos:=ArithmeticFusedOccurrenceCopyPosition.at0.
Local Abbreviation rule:=ArithmeticFusedOccurrenceCopyPosition.rule.
Local Abbreviation root_rule:=ArithmeticFusedOccurrenceCopyPosition.Root.
Local Abbreviation child:=ArithmeticFusedOccurrenceCopyPosition.Child.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyPosition.args.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model.
Local Abbreviation branch:=ArithmeticRelativeHornCases.branch.
Local Abbreviation one:=ArithmeticRelativeHornArguments.argument.
Local Definition coordinates t l u b k x e y c:=And(Eq x t)(And(Eq e l)(And(Eq y u)(And(Eq c b)(Eq k Zero)))).
Local Lemma above_zero G x n(H:derives G(Eq(Add x(Succ n))Zero)):derives G Bot.
Proof. eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply transitivity;[apply symmetry,arithmetic,addition_successor|exact H]. Qed.
Local Lemma below_root G V Z t l u b k x e y c kind side :
 branch(rule(child kind side))G V Zero Zero Z(Succ V)(invoke Context(args t l u b Zero k x e y c))(coordinates t l u b k x e y c).
Proof.
 unfold branch,ArithmeticQuantifierBlocks.raise;apply false_elim.
 destruct side.
 - exact(above_zero _ (Var 4)(Var 6)(one _ (rule(child kind true)) Zero Zero Z(Succ V) Context
     (args(Var 0)(Var 1)(Var 2)(Var 3)(ArithmeticFusedOccurrenceCopyAddress.second(Var 4)(Var 6))
       (ArithmeticBinaryConstructors.next kind(Var 5))(Var 7)(Var 9)(Var 13)(Var 15))
     (args t l u b Zero k x e y c)4 eq_refl(here _ _))).
 - exact(above_zero _ (Var 4)Zero(one _ (rule(child kind false)) Zero Zero Z(Succ V) Context
     (args(Var 0)(Var 1)(Var 2)(Var 3)(ArithmeticFusedOccurrenceCopyAddress.first(Var 4))
       (Var 5)(Var 6)(Var 8)(Var 12)(Var 14))
     (args t l u b Zero k x e y c)4 eq_refl(here _ _))).
Qed.
Local Lemma root_coordinates G V Z t l u b k x e y c (table:derives G(model V Z))
 (addr:derives G(pos Z V t l u b Zero k x e y c)):derives G(coordinates t l u b k x e y c).
Proof.
 pose(view:=ArithmeticRelativeHornCases.member_instance G ArithmeticFusedOccurrenceCopyPosition.program V Zero Zero Z(Succ V)
    (invoke Context(args t l u b Zero k x e y c))table(and_left _ _ _ addr)(and_right _ _ _ addr)).
 eapply ArithmeticRelativeHornCases.run;[|exact view];split.
 - unfold branch,ArithmeticQuantifierBlocks.raise.
   match goal with |- derives (?F::?J) _ => pose(matrix0:=here J F) end.
   pose(f:=fun h=>one _ (rule root_rule) Zero Zero Z(Succ V) Context
     (args(Var 0)(Var 1)(Var 2)(Var 3)Zero Zero(Var 0)(Var 1)(Var 2)(Var 3))
     (args t l u b Zero k x e y c)h eq_refl matrix0).
   repeat apply and_intro;first[exact(transitivity _ _ _ _ (symmetry _ _ _ (f 6))(f 0))|
     exact(transitivity _ _ _ _ (symmetry _ _ _ (f 7))(f 1))|exact(transitivity _ _ _ _ (symmetry _ _ _ (f 8))(f 2))|
     exact(transitivity _ _ _ _ (symmetry _ _ _ (f 9))(f 3))|exact(symmetry _ _ _ (f 5))].
 - repeat split;apply below_root.
Qed.

Local Lemma align_entry G X Z P w a t l y b T g h t' l' y' b'
 (seen:derives G(entry X Z P w a t l y b T g h))
 (ot:derives G(Eq t t'))(ol:derives G(Eq l l'))(rt:derives G(Eq y y'))(rl:derives G(Eq b b')):
 derives G(entry X Z P w a t' l' y' b' T g h).
Proof.
 pose(occ:=and_left _ _ _ seen). pose(src0:=and_right _ _ _ seen).
 pose(pos0:=and_right _ _ _ occ). pose(images:=and_right _ _ _ pos0).
 pose(terms:=and_right _ _ _ images). pose(cl:=and_right _ _ _ src0).
 apply and_intro;[apply and_intro|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ occ)];eqs.
 - apply and_intro;[exact(and_left _ _ _ pos0)|apply and_intro;[|apply and_intro]];
    eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ images)| |exact(and_left _ _ _ terms)| |exact(and_right _ _ _ terms)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ src0)];eqs.
 - apply and_intro;[|apply and_intro];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cl)| |exact(and_left _ _ _ (and_right _ _ _ cl))| |exact(and_right _ _ _ (and_right _ _ _ cl))];eqs.
Qed.

(** Return the actual addressed entry, including the two observed children
    of the substituted result and their marks, at address zero. *)
Theorem at_address G X Z w p q D V T d oh th flag Q policy L old s r C label h
 old_f old_x old_j old_fl old_xl chart k v z f x j i fl xl result
 (initial:derives G(orig X Z w p D V T(app0 s)(label0 s)d oh th Zero flag))
 (old_raw:derives G(Eq(w 12)(app old_f old_x)))(old_mark:derives G(Eq(w 13)(tag old_j old_fl old_xl)))
 (picked:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(bank w)(w 4)old_f))
 (pass_bank:derives G(ArithmeticLiftedPassStorage.ready p q))
 (children:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed Q policy)p d old s r))
 (F:frame G p old s d r L)(paid:derives G(cert(worker p s r d)C label h))
 (positions:derives G(model(ArithmeticFusedOccurrenceCopyPosition.size(ArithmeticUniformStampObservers.rank_size p))chart))
 (placed:derives G(ArithmeticFusedOccurrenceCopyRootedLayer.at_site chart p(ArithmeticFusedOccurrenceCopyRootedDeadline.basis r label)Zero k false v f x j i fl xl z))
 (go:let b:=booking(Succ(w 3))(extend D(r 2))(s 1)(r 6)(r 7)(r 14)(tables p s r d C)(r 3)(r 11) in
     forall J a P table B bh ca cb,mv G J a->let u:=under_table(rr a b)table in
     derives J(Eq(rn a V)(pi(rn a(r 2))B))->
     derives J(grades(obs(rx a X))(rn a(w 3))(rn a D)(rn a(r 2))B ca(rn a(r 14))cb(rn a(r 13)))->
     derives J(And(funds(rx a X)P u)(ArithmeticFusedSelectedIndexedPath.resources(rx a X)u))->
     derives J(entry(rx a X)(rn a Z)P u(root u)(rn a(app f x))(rn a(tag j fl xl))
                  (rn a(app(z 2)(z 3)))(rn a(tag(z 10)(z 4)(z 5)))B(rn a(r 13))bh)->
     derives J(rename_formula a result)):derives G result.
Proof.
 pose(found:=root_coordinates _ _ _ _ _ _ _ _ _ _ _ _ positions(and_left _ _ _ (and_left _ _ _ placed))).
 pose(old_t:=and_left _ _ _ found). pose(old_l:=and_left _ _ _ (and_right _ _ _ found)).
 pose(dst:=and_right _ _ _ (and_right _ _ _ found)).
 eapply(at_firing G X Z w p q D V T d oh th flag Q policy L old s r C label h old_f old_x old_j old_fl old_xl f x result initial old_raw old_mark picked pass_bank children F paid(symmetry _ _ _ old_t)).
 intros J a P table B bh ca cb more ty0 prices reg.
 eapply(go J a P table B bh ca cb more);[exact ty0|exact prices|apply and_intro;[exact(and_left _ _ _ reg)|exact(and_left _ _ _ (and_right _ _ _ reg))]|].
 eapply align_entry;[exact(and_right _ _ _ (and_right _ _ _ reg))| | | |];apply symmetry;
 first[exact(more _ old_t)|exact(more _ old_l)|exact(more _ (and_left _ _ _ dst))|exact(more _ (and_left _ _ _ (and_right _ _ _ dst)))].
Qed.
End ArithmeticDevelopedCapturedBodyRoot.
Print Assumptions ArithmeticDevelopedCapturedBodyRoot.at_firing.
Print Assumptions ArithmeticDevelopedCapturedBodyRoot.at_address.
