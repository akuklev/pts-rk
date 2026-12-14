(** Selected returns at a booked classifier launch. Decode the actual
    application key before assigning its product grades to the right child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
 ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticCallArguments ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticDevelopedClassifierFiring ArithmeticDevelopedDeclarationGate
 ArithmeticDevelopedEnclosingBodyOrigin ArithmeticDevelopedEnclosingCutoffLift
 ArithmeticDevelopedEnclosingCutoffPrices ArithmeticDevelopedFiringOrigin ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedRegisteredPrices ArithmeticDevelopedReturnPrices ArithmeticDevelopedReturnedBinderOrigin
 ArithmeticDevelopedRigidReturn ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourceDecode
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedTerminalOffset ArithmeticEquality ArithmeticFactTransport
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyRigid
 ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopySweep
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedPathDeclarationNestedLambda
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticFusedSelectedOperandLookup
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticInductionSyntax
 ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassCases ArithmeticLiftedPassInvariant
 ArithmeticLiftedPassProgram ArithmeticLiftedPassStorage ArithmeticLogicalDeductions
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceRouteAlternatives ArithmeticOffsetSubstitutionSetup
 ArithmeticOrderDeductions ArithmeticOriginalApplicationOccurrences ArithmeticQuantifierBlocks
 ArithmeticRankStampWitness ArithmeticRankedLookupInterfaces ArithmeticRankedOccurrenceInduction
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticSelectedLambdaComparison
 ArithmeticSelectedStampWitness ArithmeticShiftNodeView ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTreeCodes ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingFunctionality ArithmeticUniformContractumSupply ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweep ArithmeticUniformSweepBeta
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepInduction ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepSite ArithmeticUniformSweepWitness EAProofTactics ElementaryArithmetic
 ElementaryArithmeticSyntax StructuralCodes.
Module ArithmeticDevelopedClassifierSelectedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation fs := (nat -> term).
Local Abbreviation pi := (binary TPi).
Local Abbreviation app := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation fixed := ArithmeticUniformSweepInduction.fixed.
Local Abbreviation family := ArithmeticUniformSweepInduction.pass.
Local Abbreviation mon := ArithmeticDevelopedPhysicalQueryMotive.monitor.
Local Abbreviation clocked := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation prefix A e t := (ArithmeticInductionSyntax.before (ArithmeticRankedOccurrenceInduction.property (ArithmeticUniformSweepInduction.motive A) e) t).
Local Abbreviation env := ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation sx := ArithmeticSelectedStampWitness.sub.
Local Abbreviation ss := ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ad := ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track := ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation valid := ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation parts := ArithmeticLiftedPassCases.observations.
Local Abbreviation beta := ArithmeticLiftedPassProgram.Beta.
Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation hit := ArithmeticFusedOccurrenceCopyChoice.picked.
Local Definition box (b:fs) := ArithmeticOccurrenceCopyCarrier.fields (b 3)(b 2)(b 5)(b 4).
Local Abbreviation read := ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation source := ArithmeticSelectedStampWitness.obs.
Local Abbreviation retained := ArithmeticDevelopedEnclosingBodyOrigin.retained.
Local Abbreviation form := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac eqs := repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Abbreviation rn := rename_term.
Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx := ArithmeticSelectedStampWitness.ren.
Local Abbreviation node := ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation chart := ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation shape := (ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation one := (Succ Zero).
Local Abbreviation asked := (ArithmeticFusedOccurrenceCopyRoot.requested true).
Local Abbreviation md := ArithmeticRankedRedexCases.model_at.
Local Abbreviation point := ArithmeticDevelopedFiringOrigin.point.
Local Abbreviation entry := ArithmeticRankedRedexCases.entry.

Lemma picked_not_lambda G b k t (picked:derives G(hit b k t)):derives G(Not(shape t)).
Proof.
 apply imp_intro.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language _ true b k t Zero Zero Zero);[apply under;exact picked|].
 intros K f s more fits var0.
 pose(flat:=ArithmeticDevelopedRigidReturn.not_lambda K TVar(s 0)(rn f t)ltac:(discriminate)(and_left _ _ _ var0)).
 pose proof(more _ (here G(shape t)))as yes;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in yes;exact(imp_elim _ _ _ flat yes).
Qed.

(** The source typing and both formation grades belong to the same operator.
    The stored answer belongs to a physical result, in its own observer. *)
Record launch_return G X N D t (W:fs) m u l := LaunchReturn {
  domain_type : term; body_type : term; domain_sort : term; domain_grade : term;
  body_sort : term; body_grade : term;
  original_typing : derives G (ty (source X) N D t (pi domain_type body_type));
  formation : derives G (form (source X) N D domain_type body_type domain_sort domain_grade body_sort body_grade);
  observer : derives G (md W);
  returned_query : derives G (asked W m u l domain_grade body_grade)
}.
Arguments LaunchReturn {G X N D t W m u l}.

(** Recover the single paid launch directly on the retained cutoff frame. *)
Inductive cutoff_run G : ArithmeticSelectedStampWitness.settings -> term -> term -> term ->
 fs -> term -> term -> term -> Type :=
| registered_cutoff Q Pol X0 Z0 P0 (w0:fs) K0 Y0 addr0 D0 e kind (s r v b o:fs)
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
 a c up al bl sibling (launch:fs)
 (p:=fixed e)(q:=family e)(d:=e 4)(sigma:=env p)(n:=v 0)
 (Z:=subst_term sigma Z0)(X:=sx sigma X0)(P:=ArithmeticOffsetSubstitutionSetup.subst_parameters sigma P0)(w:=ss sigma w0)
 (K:=subst_parameters sigma K0)(Y:=subst_parameters sigma Y0)(D:=subst_term sigma D0)(base:=ss sigma addr0)(addr:=ad n base)(E:=addr 1)
 (motive:=mon(clocked Q Pol)X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (dl:=ArithmeticFusedSelectedSpineSyntax.data launch)(hd:=s 6)(fee:=r 14)
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y base D I U V C oh th F T R budget room ctrl p q d kind s r layout copy mark flag Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(ih:derives G(prefix motive e(app(s 2)(s 3))))
 (machine:derives G(valid b))(step:derives G(parts b beta v))(dep:derives G(Eq n(s 1)))
 (place:derives G(Eq(app(v 1)(v 2))(s 2)))(lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (original:derives G(orig X(Succ n)E fn x result o))
 (left:derives G(reg X Z P w addr fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11)))(lt:track G p(addr 4)uf lf n(v 1)(v 3))
 (chosen:derives G(hit(ArithmeticFusedSelectedQuerySource.box w)(addr 3)fn))
 (right:derives G(reg X Z P w addr x(o 12)ux mx(o 0)(o 3)(o 13)))(rt:track G p(addr 4)ux mx n(v 2)(v 4))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (selected:derives G(hit(box b)one c))
 (issued:derives G(ArithmeticFusedSelectedQuerySource.source X addr launch))
 (origin:derives G(Eq(launch 0)(app(app fn x)sibling))):
 cutoff_run G X (addr 0) E (launch 0) (pars p) (s 1) (r 9) mark.

Theorem cutoff_launch G X N D t W m u l (history:cutoff_run G X N D t W m u l):
 launch_return G X N D t W m u l.
Proof.
 destruct history as [Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0 e kind s r v b o
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx a c up al bl sibling launch
 p q d sigma n Z X P w K Y D base addr E motive dl hd fee event aligned ih machine step dep place lab original left lt chosen right rt packet selected issued origin].
 pose(price:=ArithmeticDevelopedEnclosingCutoffPrices.at_launch G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0 e kind s r v b o
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx a c up al bl sibling launch
 event aligned ih machine step dep place lab original left lt chosen right rt packet selected issued origin).
 destruct event as [grant0 level money lower outer edges sons fr alg cp post lhs rhs].
 pose(rows:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ issued)))).
 refine (LaunchReturn (dl 0)(dl 1)(dl 2)(dl 3)(dl 4)(dl 5)(and_left _ _ _ rows) _ _ _).
 - apply and_intro;apply and_intro;field rows.
 - exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer)))).
 - exact(ArithmeticDevelopedReturnPrices.asked_at G p d(s 1)(r 9)mark(s 10)flag(dl 3)(dl 5)
   (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)(and_left _ _ _ post)price).
Qed.

Lemma point_grades G X Z P w p e i j z (o:derives G(point X Z P w p e i j z)):
 derives G(And(Eq i(z 13))(Eq j(z 15))).
Proof.
 pose(pair:=and_left _ _ _ (and_left _ _ _ o)).
 pose(arg:=ArithmeticCallArguments.argument G Context Context [Zero;z 4;z 8;z 9;i;j][Zero;z 4;z 8;z 9;z 13;z 15]).
 exact(and_intro _ _ _ (arg 4 pair)(arg 5 pair)).
Qed.

(** The signed literal is simultaneously the queried occurrence and the
    stamped operand returned at this firing. Its own formation supplies both prices. *)
Theorem literal_at_point G X Z P w p e i j z d n u l g h A B
 (cfg:derives G(conditions(source X)))(chart0:derives G(chart X Z))
 (src_model:derives G(md(ArithmeticSelectedLambdaComparison.source X)))(dst_model:derives G(md(pars p)))
 (o:derives G(point X Z P w p e i j z))(literal:derives G(Eq(z 6)(lam A B)))
 (term_at:derives G(Eq u(z 6)))(mark_at:derives G(Eq l(z 7)))
 (out:derives G(entry(pars p)d n u l g h)):
 derives G(read(pars p)n u l i j).
Proof.
 pose(data:=and_right _ _ _ (and_left _ _ _ o)).
 pose(row0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 assert(signed:derives G(node X Z(z 0)(z 1)(lam A B)(pi(z 10)(z 11))(z 7)))by(eapply ArithmeticFactTransport.transport;[|exact row0];eqs).
 pose(rd:=ArithmeticFusedPathDeclarationNestedLambda.reading G X Z(z 0)(z 1)A B(z 10)(z 11)(z 12)(z 13)(z 14)(z 15)(z 7)cfg chart0 signed(and_right _ _ _ data)).
 pose(at_end:=ArithmeticFusedOccurrenceCopyInterfaceUse.point _ _ _ _ _ u l _ _ (transitivity _ _ _ _ term_at literal)mark_at rd).
 pose(pair:=point_grades _ _ _ _ _ _ _ _ _ _ o).
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[|apply symmetry;exact(and_left _ _ _ pair)|apply symmetry;exact(and_right _ _ _ pair)].
 eapply ArithmeticDevelopedTerminalOffset.register;[exact src_model|exact dst_model|exact at_end|exact out].
Qed.

(** The requested endpoint already supplies the lambda guard. If its stamped
    term is the original literal, no second shape witness is needed. *)
Lemma at_placed_literal G X Z P w p e i j z d n u l g h
 (cfg:derives G(conditions(source X)))(table0:derives G(chart X Z))
 (rank0:derives G(md(ArithmeticSelectedLambdaComparison.source X)))(bank1:derives G(ArithmeticUniformStampObservers.models p))
 (o:derives G(point X Z P w p e i j z))(term_at:derives G(Eq u(z 6)))(mark_at:derives G(Eq l(z 7)))
 (out:derives G(ArithmeticUniformStampObservers.row p d n u l g h))(lambda:derives G(shape u)):
 derives G(read(pars p)n u l i j).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 u);[|exact lambda];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?J) _=>pose(f:=fun k=>2+k);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G u H);pose(K:=H::J);pose(head:=here J H)end.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(m _ out)as outer;rewrite ArithmeticUniformStampObservers.row_ren in outer.
 pose proof(m _ bank1)as bank2;rewrite ArithmeticUniformStampObservers.models_ren in bank2.
 pose proof(m _ cfg)as ck;rewrite conditions_rename in ck.
 pose proof(m _ table0)as tab;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tab.
 change(derives G(ArithmeticRankStampWitness.graph(source X)(ArithmeticSelectedStampWitness.ranks X)))in rank0;
 pose proof(m _ rank0)as rankS;rewrite ArithmeticRankStampWitness.graph_ren in rankS.
 pose proof(m _ o)as origin;rewrite ArithmeticDevelopedFiringOrigin.point_ren in origin.
 eapply(literal_at_point K(rx f X)(rn f Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rr f w)(rr f p)(rn f e)(rn f i)(rn f j)(rr f z)(rn f d)(rn f n)(rn f u)(rn f l)(rn f g)(rn f h)(Var 1)(Var 0)
 ck tab rankS (and_left _ _ _ (and_right _ _ _ bank2))origin).
 - exact(transitivity _ _ _ _ (symmetry _ _ _ (m _ term_at))head).
 - exact(m _ term_at).
 - exact(m _ mark_at).
 - exact(and_left _ _ _ outer).
Qed.

(** Identify the launch by its original typing judgment and the return by its
    physical stamped occurrence. Product functionality supplies the two prices. *)
Theorem prior_at_point G X Z P w p e i j z N D t W m v b d n u l g h
 (cfg:derives G(conditions(source X)))(dst_model:derives G(md(pars p)))
 (prior:launch_return G X N D t W m v b)(o:derives G(point X Z P w p e i j z))
 (depth:derives G(Eq N(z 0)))(context:derives G(Eq D(z 1)))(original:derives G(Eq t(z 6)))
 (term_at:derives G(Eq u v))(mark_at:derives G(Eq l b))
 (out:derives G(entry(pars p)d n u l g h))(lambda:derives G(shape u)):
 derives G(read(pars p)n u l i j).
Proof.
 destruct prior as [U V ca a cb b0 typed grades mw paid].
 pose(data:=and_right _ _ _ (and_left _ _ _ o)).
 pose(typed0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ data)))).
 assert(typed1:derives G(ty(source X)(z 0)(z 1)(z 6)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 pose(id:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _
  (original_model _ _ cfg)(normal_model _ _ cfg)typed1 typed0).
 assert(prices:derives G(form(source X)(z 0)(z 1)U V ca a cb b0)).
 { apply and_intro.
   - eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;[exact depth|exact context|exact(and_left _ _ _ grades)].
   - eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;[apply successor;exact depth|apply ArithmeticBinaryConstructors.binary_equal;[exact context|apply eq_reflexivity]|exact(and_right _ _ _ grades)]. }
 pose(ids:=ArithmeticRankedLookupInterfaces.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cfg prices(and_right _ _ _ data)id).
 pose(pair:=point_grades _ _ _ _ _ _ _ _ _ _ o).
 pose(rd:=imp_elim _ _ _ paid(ArithmeticFusedOccurrenceCopyRigid.change _ true _ _ term_at lambda)).
 pose(at_end:=ArithmeticFusedOccurrenceCopyInterfaceUse.point _ _ _ _ _ u l _ _ term_at mark_at rd).
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade.
 - eapply ArithmeticDevelopedTerminalOffset.register;[exact mw|exact dst_model|exact at_end|exact out].
 - eapply transitivity;[exact(and_left _ _ _ ids)|apply symmetry;exact(and_left _ _ _ pair)].
 - eapply transitivity;[exact(and_right _ _ _ ids)|apply symmetry;exact(and_right _ _ _ pair)].
Qed.

(** In both alternatives the endpoint is the right child of this selected
    application. Only the cutoff alternative crosses an earlier physical return. *)
Inductive placement G X (z:fs) right mark : Type :=
| literal_place :
    derives G(Eq right(z 6)) -> derives G(Eq mark(z 7)) ->
    placement G X z right mark
| returned_place N D t W m u l :
    cutoff_run G X N D t W m u l ->
    derives G(Eq N(z 0)) -> derives G(Eq D(z 1)) -> derives G(Eq t(z 6)) ->
    derives G(Eq right u) -> derives G(Eq mark l) -> placement G X z right mark.

Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation rooted:=ArithmeticDevelopedFiringOrigin.rooted.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation st:=subst_term.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation bank0:=ArithmeticUniformStampObservers.models.

Definition located G X Z P w p v right mark i j :=
 forall J f z, mv G J f ->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f v)(rn f i)(rn f j)z) ->
 placement J (rx f X) z (rn f right)(rn f mark).

Lemma at_origin G X Z P w p v right mark d n u l g h i j
 (cfg:derives G(conditions(source X)))(chart0:derives G(chart X Z))
 (source_md:derives G(md(ArithmeticSelectedLambdaComparison.source X)))(bank1:derives G(bank0 p))
 (out:derives G(row p d n u l g h))(lambda:derives G(shape u))
 (term_at:derives G(Eq u right))(mark_at:derives G(Eq l mark))
 (found:derives G(rooted X Z P w p v i j))(loc:located G X Z P w p v right mark i j):
 derives G(read(pars p)n u l i j).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18(ArithmeticFusedSelectedQuerySource.width X w));[|exact found].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?J) _=>pose(f:=fun k=>18+k);pose(m:=ArithmeticSourceModelWitnesses.under_block 18 G(ArithmeticFusedSelectedQuerySource.width X w)H);pose(K:=H::J);pose(here_point:=here J H)end.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(m _ out)as outer;rewrite ArithmeticUniformStampObservers.row_ren in outer.
 pose proof(m _ bank1)as bank2;rewrite ArithmeticUniformStampObservers.models_ren in bank2.
 pose proof(m _ cfg)as ck;rewrite conditions_rename in ck.
 pose proof(m _ chart0)as table0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in table0.
 assert(rank0:derives K(md(ArithmeticSelectedLambdaComparison.source(rx f X)))).
 { change (derives G(ArithmeticRankStampWitness.graph(source X)(ArithmeticSelectedStampWitness.ranks X))) in source_md;pose proof(m _ source_md)as lifted;rewrite ArithmeticRankStampWitness.graph_ren in lifted;exact lifted. }
 pose(rank1:=and_left _ _ _ (and_right _ _ _ bank2)).
 destruct(loc K f Var m here_point)as [et el|N D t W level v0 b receipt dep ctx0 input et el].
 - eapply(at_placed_literal K(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f v)(rn f i)(rn f j)Var (rn f d)(rn f n)(rn f u)(rn f l)(rn f g)(rn f h) ck table0 rank0 bank2 here_point);
   [exact(transitivity _ _ _ _ (m _ term_at)et)|exact(transitivity _ _ _ _ (m _ mark_at)el)|exact outer|pose proof(m _ lambda)as hd;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in hd;exact hd].
 - eapply(prior_at_point K(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f v)(rn f i)(rn f j)Var N D t W level v0 b (rn f d)(rn f n)(rn f u)(rn f l)(rn f g)(rn f h)ck rank1 (cutoff_launch _ _ _ _ _ _ _ _ _ receipt) here_point dep ctx0 input);
   [exact(transitivity _ _ _ _ (m _ term_at)et)|exact(transitivity _ _ _ _ (m _ mark_at)el)|exact(and_left _ _ _ outer)|pose proof(m _ lambda)as hd;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in hd;exact hd].
Qed.

Local Abbreviation role:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation Q0:=(role ClassifierCopyBranches.grant).
Local Abbreviation core:=(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q0) Q0).
Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation lab:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation permit:=ArithmeticDevelopedDeclarationGate.permit.

(** A cutoff-one return at THIS frame cannot be the outstanding lambda
    in its own selected-zero branch: a lambda in the returned operand
    would make its zero-shift a lambda in the body tested by picked. *)
Local Lemma shift_preserves_lambda G W R k t u
 (model0:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (shift:derives G(ArithmeticCheckerFacts.fact R(Succ W)Shift[k;t;u]))(head:derives G(shape t)):
 derives G(shape u).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 t);[|exact head];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?J) _=>pose(f:=fun j=>2+j);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G t H);pose(K:=H::J);pose(eq0:=here J H)end.
 pose proof(m _ model0)as mm;rewrite ArithmeticCheckerFacts.model_rename in mm.
 pose proof(m _ shift)as step0;rewrite ArithmeticCheckerFacts.fact_rename in step0.
 assert(raw:derives K(ArithmeticCheckerFacts.fact(rn f R)(Succ(rn f W))Shift[rn f k;lam(Var 1)(Var 0);rn f u]))by(eapply ArithmeticFactTransport.transport;[|exact step0];eqs).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2(rn f W));[|exact(ArithmeticShiftNodeView.node_view K ArithmeticBinaryConstructors.LamNode(rn f W)(rn f R)(rn f k)(Var 1)(Var 0)(rn f u)mm raw)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite !ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply and_left;apply here.
Qed.

Theorem same_frame G Policy p q d old s r L C a h (v b:fs) hd fee A c up al bl
 (S:ArithmeticUniformSweepSite.site G(clocked Q0 Policy)p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (V:derives G(ArithmeticUniformSweepProvenance.call(clocked Q0 Policy)p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (picked:derives G(hit(ArithmeticFusedOccurrenceCopyBetaEdge.tables p s r d C)Zero(r 3)))
 (machine:derives G(valid b))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)A c up al bl))
 (one_hit:derives G(hit(box b)one c)):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(appl s)(lab s)(s 10)Zero(r 9)a h).
Proof.
 pose(result:=ArithmeticDevelopedEnclosingCutoffPrices.returned_operand G b v r hd fee A c up al bl p old s d L machine packet one_hit F).
 pose(body:=and_left _ _ _ (ArithmeticDevelopedEnclosingCutoffLift.selected_image G b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ machine packet one_hit)).
 apply (ClassifierCopyBranches.selected_nonlambda S V F cp N picked).
 apply imp_intro.
 pose(output:=ArithmeticFusedOccurrenceCopyRigid.change _ true _ _ (under _ _ _ result)(here G(shape(r 9)))).
 pose(shifted:=shift_preserves_lambda _ (b 3)(b 2)Zero(v 8)up (under _ _ _ (and_left _ _ _ (and_right _ _ _ machine))) (under _ _ _ (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ packet))))output).
 eapply imp_elim;[apply under;exact(picked_not_lambda _ _ _ _ picked)|].
 exact(ArithmeticFusedOccurrenceCopyRigid.change _ true _ _ (under _ _ _ (symmetry _ _ _ body))shifted).
Qed.

(** Only actual keys with a lambda return require a placement. The gate
    decodes their indexed origin and supplies its checker, chart and model. *)
Theorem selected_at_launch G X Z P w base I U D T C0 oh th p q d old s r L C a h
 (pol:=permit X Z P w base I U D T C0 oh th)(A:=clocked Q0 pol)
 (permission:derives G(ArithmeticUniformSweepSite.allowed pol p q))
 (S:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V:derives G(ArithmeticUniformSweepProvenance.call A p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (picked:derives G(hit(ArithmeticFusedOccurrenceCopyBetaEdge.tables p s r d C)Zero(r 3)))
 (loc:forall J f i j, let p1:=rr f p in let eta:=env p1 in mv G J f ->
   derives J(Le i(ArithmeticUniformStampObservers.rank_size p1))->derives J(Le j(ArithmeticUniformStampObservers.rank_size p1))->
   derives J(shape(rn f(r 9)))->derives J(key(role seed)true p1(rn f(s 1))(rn f(appl s))(rn f(lab s))i j)->
   located J(sx eta X)(st eta Z)(sp eta P)(ss eta w)p1(vertex(rn f(s 1))(rn f(appl s))(rn f(lab s)))(rn f(r 6))(rn f(r 7))i j):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(appl s)(lab s)(s 10)Zero(r 9)a h).
Proof.
 pose(site0:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
 pose(children:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(ready:=ArithmeticLiftedPassInvariant.graphs _ (ArithmeticFusedOccurrenceCopySweep.enrich core) _ _ (ArithmeticUniformSweepSite.enabled site0)).
 pose(edge:=ArithmeticDevelopedRegisteredPrices.registered G ClassifierCopyBranches.grant p q d old s r L C a h site0 E children F cp N).
 pose(raw:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ raw)(and_right _ _ _ raw)picked).
 pose(purchased:=and_left _ _ _ (ArithmeticDevelopedDeclarationGate.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ permission)).
 pose(allow:=and_right _ _ _ (ArithmeticDevelopedSourceDecode.depth_at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ purchased)).
 pose(negative:=ArithmeticDevelopedRigidReturn.not_lambda G TApp(ArithmeticTreeCodes.pair_term(s 2)(s 3))(appl s)ltac:(discriminate)(eq_reflexivity _ _)).
 apply (ClassifierCopyBranches.selected_with_answer S E V F cp N picked).
 apply ArithmeticFusedOccurrenceCopyRequests.introduce; intros J f i j more bi bj ask;apply imp_intro.
 pose(literal:=shape(rn f(r 9))). pose(K:=literal::J).
 pose(m:=fun B (b:derives G B)=>under J literal _ (more _ b)).
 pose(p1:=rr f p). pose(q1:=rr f q). pose(eta:=env p1).
 assert(allowed:derives K(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission X Z P w base I U D T C0 oh th)p1 q1))by(pose proof(m _ allow)as v0;rewrite ArithmeticUniformSweepSite.allowed_ren in v0;exact v0).
 pose(data:=ArithmeticDevelopedSourceDecode.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed).
 pose(facts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose proof(m _ ready)as store;rewrite ArithmeticLiftedPassStorage.ready_ren in store.
 pose proof(m _ edge)as moved;rewrite ArithmeticLiftedPassInvariant.graph_ren in moved.
 pose proof(m _ (ArithmeticUniformSweepSite.parent site0))as parent0;
 change(derives K(rename_formula f(row p (s 0)(s 1)(appl s)(lab s)(s 10)Zero)))in parent0;
 rewrite ArithmeticUniformStampObservers.row_ren in parent0.
 pose proof(m _ negative)as neg;unfold Not in neg;cbn[rename_formula]in neg;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg.
 pose(origin:=ArithmeticDevelopedFiringOrigin.at_return K X Z P w base I U D T C0 oh th p1 q1(rn f(s 0))(rn f(s 1))(rn f(appl s))(rn f(lab s))(rn f(r 9))(rn f a)(rn f(s 10))Zero i j allowed store moved(and_left _ _ _ parent0)neg(here J literal)(under _ _ _ ask)).
 pose proof(m _ (and_left _ _ _ N))as result0;rewrite ArithmeticUniformStampObservers.row_ren in result0.
 pose proof(m _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))as bank1;rewrite ArithmeticUniformStampObservers.models_ren in bank1.
 eapply(at_origin K(sx eta X)(st eta Z)(sp eta P)(ss eta w)p1(vertex(rn f(s 1))(rn f(appl s))(rn f(lab s)))(rn f(r 6))(rn f(r 7))(rn f d)(rn f(s 1))(rn f(r 9))(rn f a)(rn f(s 10))(rn f h)i j).
 - field facts.
 - field facts.
 - assert (models0:derives K(ArithmeticDevelopedSourceChecks.models(sx eta X)(ss eta w)))by field facts;exact(and_left _ _ _ models0).
 - exact bank1.
 - exact result0.
 - exact(here J literal).
 - exact(m _ (and_left _ _ _ same)).
 - exact(m _ (and_right _ _ _ same)).
 - exact origin.
 - exact(loc K f i j m(under _ _ _ bi)(under _ _ _ bj)(here J literal)(under _ _ _ ask)).
Qed.
End ArithmeticDevelopedClassifierSelectedReturn.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.picked_not_lambda.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.cutoff_launch.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.point_grades.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.literal_at_point.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.at_placed_literal.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.prior_at_point.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.at_origin.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.same_frame.
Print Assumptions ArithmeticDevelopedClassifierSelectedReturn.selected_at_launch.
