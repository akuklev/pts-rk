(** Align the independent body typing with the earlier selected operator, then close the retained cutoff-one branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import
 EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticDevelopedCertifiedShift ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedDeclaredComponentGrades ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingRowDescent ArithmeticSelectedStampWitness
 ArithmeticUniformRankedNodes ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticArgumentPruning ArithmeticCallSyntax
 ArithmeticTreeCodes ArithmeticDevelopedCompactPackage ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedRegisteredOperator
 ArithmeticDevelopedSignedMarkedPass ArithmeticFusedSelectedTypedMarkView ArithmeticDevelopedEnclosingBodyQuery
 ArithmeticDevelopedEnclosingSweptRank ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark
 ArithmeticRankedRedexProgram ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassCases
 ArithmeticLiftedPassProgram ArithmeticFusedZeroHead ArithmeticGreedyClassifierGrades
 ArithmeticRankStampVariableGrade ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticTypingFunctionality ArithmeticDevelopedRegisteredTyping ArithmeticTreeDeductions
 ArithmeticScopeViews ArithmeticRankedOccurrenceInduction ArithmeticOffsetSubstitutionSetup
 ArithmeticDevelopedEnclosingBodyOrigin ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticOccurrenceCopyCarrier
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticInductionSyntax ArithmeticUniformSweepInduction
 ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredChildren
 ArithmeticFusedSelectedQueryPolicy ArithmeticDevelopedEnclosingCalleeEdge ArithmeticUniformSweep
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedEnclosingCallerChildren
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalStructuralRules
 ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedSourceChecks ArithmeticFusedSelectedQuerySource ArithmeticDevelopedRegisteredDomain
 ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedRootCallee ArithmeticFusedSelectedPathStart
 ArithmeticFusedSymbolicSweepErasure ArithmeticParallelPassNodeAgreement ArithmeticDevelopedEnclosingCutoffLift
 ArithmeticDevelopedEnclosingCutoffFormation ArithmeticDevelopedEnclosingCutoffRead.

Module ArithmeticDevelopedEnclosingCutoffClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation pi:=(binary TPi). Local Abbreviation ctx:=(binary GExtend). Local Abbreviation lam:=(binary TLam).

Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.

Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rm:=rename_parameters.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.

Local Ltac lift h m rule:=let a:=fresh in pose proof(m _ h)as a;rewrite rule in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.

Local Definition fields n D L H x u da i db j (k:nat):=nth k [n;D;L;H;x;u;da;i;db;j]Zero.
Local Ltac later m src:=let h:=fresh in pose proof(m _ src)as h;
 rewrite ?ArithmeticFusedSelectedTypedMarkTable.model_ren,?ArithmeticFusedSelectedTypedMark.row_ren,
 ?conditions_rename,?ArithmeticTypedSourceTransfer.includes_rename,?ArithmeticTypedSourceTransfer.models_rename,?ArithmeticRankedLookupInterfaces.grades_ren,
 ?ArithmeticHereditaryNormalSyntax.normal_rename,?ArithmeticTypedEnvironmentSyntax.typing_rename,?ArithmeticWorkerBodyLabelledLambda.sorted_rename,
 ?ArithmeticOccurrenceCopyDescent.models_ren,?ArithmeticFusedOccurrenceCopyChoice.picked_ren,
 ?ArithmeticCheckerFacts.fact_rename,?ArithmeticBinaryConstructors.binary_rename in h;exact h.

Local Lemma peel G X Z n D A t T l goal
 (table:derives G(chart X Z))(typed:derives G(node X Z n D(lam A t)T l))
 (use:forall J f W b,ext G J f->derives J(Eq(rn f T)(pi(rn f A)W))->
   derives J(node(rx f X)(rn f Z)(Succ(rn f n))(ctx(rn f D)(rn f A))(rn f t)W b)->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)T l goal table typed).
 intros J f rule s more dep env raw ty lab hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in raw.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact raw];discriminate].
 pose(aa:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ raw);pose(cc:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
 pose(C:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ env aa);pose(n1:=successor _ _ _ dep).
 apply(use J f(s 4)(s 8)more).
 - eapply transitivity;[exact(transitivity _ _ _ _ ty(and_left _ _ _ (and_right _ _ _ hdr)))|].
   apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact aa|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs.
Qed.

Local Lemma same_type G P Y n D t T W (mp:derives G(bank P))(my:derives G(bank Y))
 (old:derives G(ty P n D t T))(given:derives G(ty Y n D t W)):derives G(Eq T W).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(Add(ArithmeticGreedyClassifierGrades.footprint P)(ArithmeticGreedyClassifierGrades.footprint Y))).
 intros J f R N C H more _ _ _ _ big.
 pose(ip:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ ltac:(later more mp)big(ArithmeticAdditionCancellation.extend_right J _ _)).
 pose(iy:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ ltac:(later more my)big(ArithmeticDigitBounds.extend_left J _ _)).
 eapply ArithmeticTypingFunctionality.type_unique;[exact(original_model _ _ big)|exact(normal_model _ _ big)|
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ ip ltac:(later more old))|exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ iy ltac:(later more given))].
Qed.
Local Lemma inner G X Z Y n D a c T l A B
 (mp:derives G(bank(obs X)))(my:derives G(bank Y))(table:derives G(chart X Z))(row:derives G(node X Z n D(lam a c)T l))
 (given:derives G(ty Y(Succ n)(ctx D a)c(pi A B))):
 derives G(Eq T(pi a(pi A B))).
Proof.
 eapply(peel G X Z n D a c T l _ table row);intros J f W b more outer child;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose(actual:=ArithmeticDevelopedRegisteredTyping.at_node _ _ _ _ _ _ _ _ ltac:(later more table)child).
 pose(same:=same_type J(obs(rx f X))(rm f Y)(Succ(rn f n))(ctx(rn f D)(rn f a))(rn f c)W(pi(rn f A)(rn f B)) ltac:(later more mp)ltac:(later more my)actual ltac:(later more given)).
 eapply transitivity;[exact outer|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact same]].
Qed.
Theorem at_body_typing G X Z Y n D U a c T l A B
 (mp:derives G(bank(obs X)))(my:derives G(bank Y))(table:derives G(chart X Z))(row:derives G(node X Z n D(lam U(lam a c))T l))
 (given:derives G(ty Y(Succ(Succ n))(ctx(ctx D U)a)c(pi A B))):
 derives G(Eq T(pi U(pi a(pi A B)))).
Proof.
 eapply(peel G X Z n D U(lam a c)T l _ table row);intros J f W b more outer child;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in child.
 pose(id:=inner J(rx f X)(rn f Z)(rm f Y)(Succ(rn f n))(ctx(rn f D)(rn f U))(rn f a)(rn f c)W b(rn f A)(rn f B)
  ltac:(later more mp)ltac:(later more my)ltac:(later more table)child ltac:(later more given)).
 eapply transitivity;[exact outer|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact id]].
Qed.
End ArithmeticDevelopedEnclosingCutoffClassifier.
Print Assumptions ArithmeticDevelopedEnclosingCutoffClassifier.at_body_typing.

Module ArithmeticDevelopedEnclosingCutoffReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation fs:=(nat->term). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed. Local Abbreviation family:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation prefix A e t:=(ArithmeticInductionSyntax.before(ArithmeticRankedOccurrenceInduction.property(ArithmeticUniformSweepInduction.motive A)e)t).
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ad:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid. Local Abbreviation parts:=ArithmeticLiftedPassCases.observations. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Definition box (b:fs):=(ArithmeticOccurrenceCopyCarrier.fields(b 3)(b 2)(b 5)(b 4)).
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation source:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation retained:=ArithmeticDevelopedEnclosingBodyOrigin.retained. Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
  Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation wk:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation query:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation cfg:=conditions.
Local Ltac later m src:=let h:=fresh in pose proof(m _ src)as h;
 rewrite ?ArithmeticFusedSelectedTypedMark.row_ren,?ArithmeticFusedSelectedTypedMarkTable.model_ren,
 ?conditions_rename,?ArithmeticTypedSourceTransfer.includes_rename,?ArithmeticTypedSourceTransfer.models_rename,?ArithmeticRankedLookupInterfaces.grades_ren,
 ?ArithmeticHereditaryNormalSyntax.normal_rename,?ArithmeticTypedEnvironmentSyntax.typing_rename,
 ?ArithmeticOccurrenceCopyDescent.models_ren,?ArithmeticFusedOccurrenceCopyChoice.picked_ren,
 ?ArithmeticFusedOperandStamp.row_ren,?ArithmeticFusedOperandScene.scene_ren,?ArithmeticFusedOccurrenceCopyHead.shape_ren,
 ?ArithmeticDevelopedCompactPackage.funded_ren,?ArithmeticDevelopedCertifiedShift.witness_ren,?ArithmeticFusedOccurrenceCopySweepCode.keeps_ren,
 ?ArithmeticDevelopedSweepPriceQuery.query_ren,?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticCallSyntax.pair_rename in h;exact h.

Local Lemma change_shift G k old new u (link:derives G(wk k old u))(eq:derives G(Eq old new)):derives G(wk k new u).
Proof.
 eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact link|];intros J f raw more proof.
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ proof)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ proof)];repeat first[split|exact tt|apply eq_reflexivity|exact(more _ eq)].
Qed.

(** The index-one lookup names the original domain. Open those names only
    after checking the selected variable at its own dependent classifier.
    The two enclosing signed binders supply their own sorts. *)
Local Lemma at_source G X Z K F T R budget room ctrl n k E D u W C U a c A B fn x code Y da i db j p t l y b box0 label
 (O:=source X)(M:=dst F T R)(V:=pi U(pi a(pi A B)))
 (rs:ArithmeticFusedPathDeclarationProductRanks.resources G O K M F T R budget room ctrl)
 (stamp:derives G(ArithmeticFusedOperandStamp.row O K M F room ctrl(ArithmeticTypingRowDescent.carrier O)))
 (scene:derives G(ArithmeticFusedOperandScene.scene O F room ctrl n k E D u))
 (money:derives G(ArithmeticDevelopedCompactPackage.funded room K))
 (repl:derives G(ty O n D u V))(op:derives G(ty O(Succ n)E fn(pi W C)))(sort0:derives G(ty O(Succ n)E W(unary TSort code)))
 (arg:derives G(ty O(Succ n)E x W))(cut:derives G(Le k n))(whole:derives G(wk k V(pi W C)))
 (model0:derives G(chart X Z))(marked:derives G(node X Z n D(lam U(lam a c))V label))
 (old:derives G(ty O(Succ(Succ n))(ctx(ctx D U)a)c(pi A B)))
 (machine:derives G(cm box0))(selected:derives G(hit box0(Succ Zero)c))(my:derives G(bank Y))
 (asked:derives G(form Y(Succ(Succ n))(ctx(ctx D U)a)A B da i db j))
 (issued:derives G(query O(Succ n)E p n W t l(pair y b)))(kept:derives G(keep p n t l y b))(head:derives G(shape y)):
 derives G(read(pars p)n y b i j).
Proof.
 pose(cfg0:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose(product:=ArithmeticDevelopedEnclosingCutoffInput.original_domain G O box0 n D U a c A B cfg0 machine selected old).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G U _ product);intros J f L H more named;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs).
 pose(M1:=dst(rf f F)(rn f T)(rn f R)).
 pose(md:=ArithmeticFusedPathDeclarationProductRanks.normal rs1).
 pose(incl:=ArithmeticFusedPathDeclarationProductRanks.incl rs1).
 pose(eqV:=ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ named(eq_reflexivity J(pi(rn f a)(pi(rn f A)(rn f B))))).
 pose(ectx:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ (eq_reflexivity J(rn f D))named).
 pose(eext:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ ectx(eq_reflexivity J(rn f a))).
 pose(eop:=ArithmeticBinaryConstructors.binary_equal J TLam _ _ _ _ named(eq_reflexivity J(lam(rn f a)(rn f c)))).
 pose proof(more _ repl)as replacement;unfold V in replacement;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in replacement.
 assert(repl1:derives J(ty(source(rx f X))(rn f n)(rn f D)(rn f u)(pi(pi L H)(pi(rn f a)(pi(rn f A)(rn f B))))))by
  (eapply ArithmeticFactTransport.transport;[|exact replacement];eqs).
 pose(norm:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs1 repl1).
 pose(sons:=ArithmeticFusedZeroHead.children J M1 ArithmeticBinaryConstructors.PiNode(rn f n)(pi L H)(pi(rn f a)(pi(rn f A)(rn f B)))md norm).
 pose(grands:=ArithmeticFusedZeroHead.children J M1 ArithmeticBinaryConstructors.PiNode(Succ(rn f n))(rn f a)(pi(rn f A)(rn f B))md(and_right _ _ _ sons)).
 assert(old1:derives J(ty M1(Succ(Succ(rn f n)))(ctx(ctx(rn f D)(pi L H))(rn f a))(rn f c)(pi(rn f A)(rn f B)))).
 { eapply ArithmeticTypedSourceTransfer.auxiliary;[exact incl|].
   pose proof(more _ old)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in h.
   eapply ArithmeticFactTransport.transport;[|exact h];eqs. }
 assert(row:derives J(node(rx f X)(rn f Z)(rn f n)(rn f D)(lam(pi L H)(lam(rn f a)(rn f c)))(pi(pi L H)(pi(rn f a)(pi(rn f A)(rn f B))))(rn f label))).
 { pose proof(more _ marked)as h;unfold V in h;rewrite ArithmeticFusedSelectedTypedMark.row_ren,!ArithmeticBinaryConstructors.binary_rename in h.
   eapply ArithmeticFactTransport.transport;[|exact h];eqs. }
 assert(asked1:derives J(form(rm f Y)(Succ(Succ(rn f n)))(ctx(ctx(rn f D)(pi L H))(rn f a))(rn f A)(rn f B)(rn f da)(rn f i)(rn f db)(rn f j))).
 { pose proof(more _ asked)as req;rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename in req.
   apply and_intro;apply and_intro;[|exact(and_right _ _ _ (and_left _ _ _ req))| |exact(and_right _ _ _ (and_right _ _ _ req))].
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ req))];eqs.
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ req))];eqs;apply ArithmeticBinaryConstructors.binary_equal;eqs. }
 pose(formation:=ArithmeticDevelopedEnclosingCutoffFormation.from_operator J(rx f X)(rn f Z)M1(rm f Y)(rr f box0)(rn f n)(rn f D)L H(rn f a)(rn f c)(rn f A)(rn f B)_ (rn f label)(rn f da)(rn f i)(rn f db)(rn f j)
  md incl ltac:(later more my)ltac:(later more machine)ltac:(later more selected)(and_left _ _ _ sons)(and_left _ _ _ grands)ltac:(later more model0)row old1 asked1).
 pose proof(more _ whole)as original;unfold V in original;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in original.
 pose(link:=change_shift _ _ _ _ _ original eqV).
 eapply(ArithmeticDevelopedEnclosingCutoffHead.at_function J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f room)(rr f ctrl)(rn f n)(rn f k)
  (rn f E)(rn f D)(rn f u)(rn f W)(rn f C)L H(pi(rn f a)(pi(rn f A)(rn f B)))(rn f fn)(rn f x)(rn f code)M1(rn f da)(rn f i)(rn f db)(rn f j)(rr f p)(rn f t)(rn f l)(rn f y)(rn f b)
  rs1 ltac:(later more stamp)ltac:(later more scene)(ArithmeticFusedPathDeclarationProductRanks.compact rs1)(and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs1)) ltac:(later more money)
  repl1 ltac:(later more op)ltac:(later more sort0)ltac:(later more arg)(more _ cut)link(ArithmeticTypedSourceTransfer.joint _ _ md)formation ltac:(later more issued)ltac:(later more kept)ltac:(later more head)).
Qed.

(** The requested prices belong to the body variable's independent product
    formation. Replay the earlier registered right edge, buy its domain at
    the original caller, and use the actual retained substitution packet. *)
Theorem at_site G Q Pol X0 Z0 P0 (w0:fs) K0 Y0 addr0 D0 e kind (s r v b o:fs)
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
 a c up al bl A B g Yreq da i db j
 (p:=fixed e)(q:=family e)(d:=e 4)(sigma:=env p)(n:=v 0)
 (Z:=subst_term sigma Z0)(X:=sx sigma X0)(P:=ArithmeticOffsetSubstitutionSetup.subst_parameters sigma P0)(w:=ss sigma w0)
 (K:=subst_parameters sigma K0)(Y:=subst_parameters sigma Y0)(D:=subst_term sigma D0)(base:=ss sigma addr0)(addr:=ad n base)(E:=addr 1)
 (motive:=mon(clocked Q Pol)X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (wanted_type:=pi(v 7)(pi a(pi A B)))(hd:=s 6)(fee:=r 14)
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y base D I U V C oh th F T R budget room ctrl p q d kind s r layout copy mark flag Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(ih:derives G(prefix motive e(app(s 2)(s 3))))
 (machine:derives G(valid b))(step:derives G(parts b beta v))(dep:derives G(Eq n(s 1)))
 (place:derives G(Eq(app(v 1)(v 2))(s 2)))(lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (original:derives G(orig X(Succ n)E fn x result o))
 (left:derives G(reg X Z P w addr fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11)))(lt:track G p(addr 4)uf lf n(v 1)(v 3))
 (chosen:derives G(hit(ArithmeticFusedSelectedQuerySource.box w)(addr 3)fn))
 (right:derives G(reg X Z P w addr x(o 12)ux mx(o 0)(o 3)(o 13)))(rt:track G p(addr 4)ux mx n(v 2)(v 4))
 (paid_op:derives G(ArithmeticDevelopedEnclosingSweptRank.operator_fields p v g))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (selected:derives G(hit(box b)(Succ Zero)c))
 (observer:derives G(bank Yreq))(request:derives G(form Yreq(Succ(Succ n))(ctx(ctx D(v 7))a)A B da i db j))
 (function_body:derives G(shape(r 3)))
 (identity:derives G(Eq V wanted_type)):
 derives G(And(read(pars p)n(v 8)(v 10)i j)
          (And(read(pars p)(Succ(s 1))(r 3)(r 11)i j)(read(pars p)(s 1)(r 9)mark i j))).
Proof.
 pose(frame:=ArithmeticDevelopedEnclosingCalleeEdge.registered event).
 pose(own:=ArithmeticDevelopedEnclosingCalleeEdge.observers G frame).
 destruct event as [[grant ready root decl rs stamp scene my] level money lower outer edges sons fr alg cp post lhs rhs].
 pose(root_depth:=transitivity _ _ _ _ dep level).
 pose(cfg:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose(models:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer)).
 pose(raw0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edges))).
 pose(raw1:=ArithmeticParallelPassNodeAgreement.input _ _ _ _ _ _ (symmetry _ _ _ place)raw0).
 pose(real:=ArithmeticFusedSymbolicSweepErasure.depth_at _ _ _ _ _ _ (symmetry _ _ _ dep)raw1).
 pose(kids:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (and_left _ _ _ models)(ArithmeticUniformSweepSite.source_scoped outer)).
 assert(sc:derives G(ArithmeticUniformSweepInduction.scope p n(app(v 1)(v 2))))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ kids)];eqs).
 pose(ends:=ArithmeticDevelopedEnclosingCallerChildren.at_children G p q b d v _ (ArithmeticUniformSweepSite.supplied0 outer)machine step sc real).
 pose(both:=ArithmeticDevelopedEnclosingCutoffLift.at_registered G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5)e kind s(r 9)v b
  x(o 12)ux mx(o 0)(o 3)(o 13)aligned outer ih own machine step dep place lab(and_left _ _ _ (and_right _ _ _ ends))root_depth right rt).
 pose(before_op:=ArithmeticDevelopedEnclosingBodyQuery.at_registered_input G X Z P w I U D V C oh th addr p v fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11) grant left lt chosen root_depth).

 assert(signed:derives G(ArithmeticDevelopedRegisteredOperator.operator X Z n D(v 1)wanted_type(v 3))).
 { apply and_intro;[exact(and_left _ _ _ before_op)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ before_op)];eqs]. }
 pose(end_op:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b n D(v 1)V(v 3)(lam(v 7)(v 11))(ArithmeticRankedRedexProgram.binder_stamp(v 14)(v 15)(v 16)(v 17))cfg(and_left _ _ _ machine)before_op(and_left _ _ _ step)).
 pose(label:=ArithmeticRankedRedexProgram.binder_stamp(v 14)(v 15)(v 16)(v 17)).
 pose(eterm:=ArithmeticBinaryConstructors.binary_equal G TLam _ _ _ _ (eq_reflexivity G(v 7))(and_left _ _ _ (and_left _ _ _ packet))).
 assert(marked_op:derives G(node X Z n D(lam(v 7)(lam a c))V label))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ end_op)];eqs).

 assert(named_op:derives G(node X Z n D(lam(v 7)(lam a c))wanted_type label))by(eapply ArithmeticFactTransport.transport;[|exact marked_op];eqs).
 pose(inputs:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ grant).
 pose(typed:=ArithmeticDevelopedEnclosingBodyQuery.at_operator G X Z p b v D a c hd fee al bl(pi A B)g cfg
  (ArithmeticDevelopedRegisteredOperandCopy.price_model inputs)models machine step signed paid_op(and_left _ _ _ (and_left _ _ _ packet))(and_left _ _ _ (and_right _ _ _ packet))).
 pose(old:=ArithmeticDevelopedRegisteredTyping.at_node _ _ _ _ _ _ _ _ (and_left _ _ _ signed)(and_right _ _ _ typed)).
 pose(anchor:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ left))).
 assert(grids:derives G(ArithmeticDevelopedSourceChecks.models X w))by field grant.
 pose(marked:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ left)))).
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G(ArithmeticFusedSelectedQuerySource.box w)(addr 3)(addr 5)(w 6)fn(o 10)uf lf (and_right _ _ _ (and_right _ _ _ grids))marked chosen).
 destruct(ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ same)(and_right _ _ _ same)lt)as [[first last]route].
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by field grant. pose(tableP:=and_left _ _ _ fund).
 pose(zero:=and_left _ _ _ (ArithmeticDevelopedRootCallee.returned G X P w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)(w 6)p n(v 1)(v 3)tableP anchor root_depth first last route)).
 pose(law:=ArithmeticDevelopedDeclarationPolicy.purchase G X w V ready root decl).
 pose(whole:=ArithmeticDevelopedRegisteredDomain.whole G X P w(addr 2)(addr 0)E(addr 3)(addr 4)(addr 5)fn x result o V cfg
   (and_right _ _ _ (and_right _ _ _ grids))law anchor ltac:(exact original)chosen zero).
 pose(typings:=ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ grant).
 assert(repl:derives G(ty(source X)n D(w 5)wanted_type))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ typings)];eqs).
 pose(here_scene:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ root_depth)scene).
 pose(pieces:=and_left _ _ _ (and_right _ _ _ original)).
 assert(cut:derives G(Le(w 4)n))by(eapply right_equality;[exact(and_left _ _ _ (and_right _ _ _ here_scene))|apply ArithmeticDigitBounds.extend_left]).
 pose(literal:=ArithmeticDevelopedEnclosingCutoffHead.earlier_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ machine packet selected function_body).
 pose(actual:=at_source G X Z K F T R budget room ctrl n(w 4)E D(w 5)(o 0)(o 1)(v 7)a c A B fn x(o 2)Yreq da i db j p(v 2)(v 4)(v 8)(v 10)(box b)label
   rs stamp here_scene money repl(and_left _ _ _ pieces)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pieces)))(and_left _ _ _ (and_right _ _ _ pieces))cut(change_shift _ _ _ _ _ whole identity)
   (and_left _ _ _ signed)named_op old(and_right _ _ _ machine)selected observer request(and_left _ _ _ (and_left _ _ _ both))(and_right _ _ _ both)literal).
 apply and_intro;[exact actual|].
 exact(ArithmeticDevelopedEnclosingCutoffLift.through_lift G frame b v(pars p)(p 1)(p 3)hd fee a c up al bl i j machine packet selected
   (and_left _ _ _ (and_right _ _ _ models))actual(and_left _ _ _ models)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ends)))).
Qed.

(** Use an independent ordinary typing of the selected variable when
    the replacement classifier has not already been named. Both signed
    lambda inversions and typing functionality identify that classifier. *)
Theorem at_typed_site G Q Pol X0 Z0 P0 (w0:fs) K0 Y0 addr0 D0 e kind (s r v b o:fs)
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
 a c up al bl A B g Yreq da i db j
 (p:=fixed e)(q:=family e)(d:=e 4)(sigma:=env p)(n:=v 0)
 (Z:=subst_term sigma Z0)(X:=sx sigma X0)(P:=ArithmeticOffsetSubstitutionSetup.subst_parameters sigma P0)(w:=ss sigma w0)
 (K:=subst_parameters sigma K0)(Y:=subst_parameters sigma Y0)(D:=subst_term sigma D0)(base:=ss sigma addr0)(addr:=ad n base)(E:=addr 1)
 (motive:=mon(clocked Q Pol)X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (wanted_type:=pi(v 7)(pi a(pi A B)))(hd:=s 6)(fee:=r 14)
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y base D I U V C oh th F T R budget room ctrl p q d kind s r layout copy mark flag Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(ih:derives G(prefix motive e(app(s 2)(s 3))))
 (machine:derives G(valid b))(step:derives G(parts b beta v))(dep:derives G(Eq n(s 1)))
 (place:derives G(Eq(app(v 1)(v 2))(s 2)))(lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (original:derives G(orig X(Succ n)E fn x result o))
 (left:derives G(reg X Z P w addr fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11)))(lt:track G p(addr 4)uf lf n(v 1)(v 3))
 (chosen:derives G(hit(ArithmeticFusedSelectedQuerySource.box w)(addr 3)fn))
 (right:derives G(reg X Z P w addr x(o 12)ux mx(o 0)(o 3)(o 13)))(rt:track G p(addr 4)ux mx n(v 2)(v 4))
 (paid_op:derives G(ArithmeticDevelopedEnclosingSweptRank.operator_fields p v g))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (selected:derives G(hit(box b)(Succ Zero)c))
 (observer:derives G(bank Yreq))(request:derives G(form Yreq(Succ(Succ n))(ctx(ctx D(v 7))a)A B da i db j))
 (function_body:derives G(shape(r 3)))
 (judgment:derives G(ty Yreq(Succ(Succ n))(ctx(ctx D(v 7))a)c(pi A B))):
 derives G(And(read(pars p)n(v 8)(v 10)i j)
          (And(read(pars p)(Succ(s 1))(r 3)(r 11)i j)(read(pars p)(s 1)(r 9)mark i j))).
Proof.
 apply(at_site G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0 e kind s r v b o I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
   a c up al bl A B g Yreq da i db j event aligned ih machine step dep place lab original left lt chosen right rt paid_op packet selected observer request function_body).
 destruct event as [[grant ready root decl rs stamp scene my] level money lower outer edges sons fr alg cp post lhs rhs].
 pose(root_depth:=transitivity _ _ _ _ dep level).
 pose(cfg:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose(before_op:=ArithmeticDevelopedEnclosingBodyQuery.at_registered_input G X Z P w I U D V C oh th addr p v fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11) grant left lt chosen root_depth).
 pose(end_op:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b n D(v 1)V(v 3)(lam(v 7)(v 11))(ArithmeticRankedRedexProgram.binder_stamp(v 14)(v 15)(v 16)(v 17))cfg(and_left _ _ _ machine)before_op(and_left _ _ _ step)).
 pose(label:=ArithmeticRankedRedexProgram.binder_stamp(v 14)(v 15)(v 16)(v 17)).
 pose(eterm:=ArithmeticBinaryConstructors.binary_equal G TLam _ _ _ _ (eq_reflexivity G(v 7))(and_left _ _ _ (and_left _ _ _ packet))).
 assert(marked_op:derives G(node X Z n D(lam(v 7)(lam a c))V label))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ end_op)];eqs).

 exact(ArithmeticDevelopedEnclosingCutoffClassifier.at_body_typing G X Z Yreq n D(v 7)a c V label A B
   (ArithmeticTypedSourceTransfer.joint _ _ cfg)observer(and_left _ _ _ before_op)marked_op judgment).
Qed.

End ArithmeticDevelopedEnclosingCutoffReturn.
Print Assumptions ArithmeticDevelopedEnclosingCutoffReturn.at_site.

Print Assumptions ArithmeticDevelopedEnclosingCutoffReturn.at_typed_site.
