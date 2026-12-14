(** Read the strict old body from the earlier operator's signed derivation.
    The two binders extend the context in order. At cutoff one a variable
    may select the lifted operand even though the enclosing lambda was retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticHereditaryNormalSetup
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedLookupInterfaces
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedSignedMarkedPass ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassCases ArithmeticLiftedPassProgram
 ArithmeticDevelopedEnclosingSweptRank ArithmeticDevelopedEnclosingBodyOrigin ArithmeticDevelopedSelectedBody ArithmeticDevelopedEnclosingRetainedPrices
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedPathDeclarationNestedLambda
 ArithmeticFusedPathDeclarationRootProduct ArithmeticDevelopedReturnedBinderOrigin ArithmeticTypedSourceTransfer ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedRigidReturn
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax ArithmeticArgumentPruning
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedRegisteredChildren ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticDevelopedSourceChecks ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticSourceStageSelection ArithmeticDevelopedRegisteredLeaf ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticLiftedPassFunctionality ArithmeticSelectedStampProgram.
Module ArithmeticDevelopedEnclosingBodyQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation entry:=ArithmeticRankedRedexCases.entry.
Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation parts:=ArithmeticLiftedPassCases.observations. Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation bet:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation fields:=ArithmeticDevelopedEnclosingSweptRank.operator_fields. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation kept:=ArithmeticDevelopedEnclosingBodyOrigin.retained.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Local Ltac later m h lemma:=let a:=fresh in pose proof(m _ h)as a;rewrite lemma in a;exact a.
Local Ltac stamp h:=unfold bind in h;rewrite !ArithmeticCallSyntax.pair_rename in h.

(** Invert one signed lambda. The annotation fixes the extended context,
    the dependent codomain fixes the child's type, and the right label is
    the one projected from the actual input binder. *)
Local Lemma child G X Z n D A t W hd fee al bl
 (table:derives G(chart X Z))(typed:derives G(node X Z n D(lam A t)(pi A W)(bind hd fee al bl))):
 derives G(node X Z(Succ n)(ctx D A)t W bl).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)(pi A W)(bind hd fee al bl)_ table typed).
 intros J f rule s more dep env raw ty label hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in raw,ty.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact raw];discriminate].
 stamp label.
 pose(w:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ ty(and_left _ _ _ (and_right _ _ _ hdr)))).
 pose(t0:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
 pose(l:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ label)).
 pose(C:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ env(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ raw)).
 pose(n1:=successor _ _ _ dep).
 rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs.
Qed.

(** The earlier query measures the body at grade j and fixes the operator
    fee at i. Project both the signed body and the corresponding rank row. *)
Local Lemma from_query G X Z n D A t W hd fee al bl q m i j goal
 (table:derives G(chart X Z))(old:derives G(rank(src X)))(model:derives G(rank q))
 (typed:derives G(node X Z n D(lam A t)(pi A W)(bind hd fee al bl)))
 (query:derives G(read0 q m(lam A t)(bind hd fee al bl)i j))
 (use:forall K f flag,ext G K f->derives K(Eq(rn f fee)(rn f i))->
  derives K(node(rx f X)(rn f Z)(Succ(rn f n))(ctx(rn f D)(rn f A))(rn f t)(rn f W)(rn f bl))->
  derives K(entry(src(rx f X))Zero(Succ(rn f n))(rn f t)(rn f bl)(rn f j)flag)->derives K(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedSelectedBody.from_observer G q m X Z n D(lam A t)(pi A W)(bind hd fee al bl)i j goal table old typed model query).
 intros K f s more fits data.
 pose proof(and_left _ _ _ data)as tm;rewrite ArithmeticBinaryConstructors.binary_rename in tm.
 pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))as lab;stamp lab.
 pose(cost:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ lab)).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ tm).
 pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ lab)).
 apply(use K f(s 11)more cost).
 - pose proof(more _ (child G X Z n D A t W hd fee al bl table typed))as row;
   rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in row;exact row.
 - eapply ArithmeticFactTransport.transport;[|do 6 eapply and_right;exact data];eqs.
Qed.

(** Start at the physical input of the earlier operator. Its signed mark
    survives the recorded first edge. Its paid read then enters the first
    binder, and the retained label enters the second. *)
Theorem at_operator G X Z p b (v:nat->term) D a c hd fee al bl C g
 (cfg:derives G(conditions(obs X)))(old:derives G(rank(src X)))(models:derives G(bank p))
 (machine:derives G(valid b))(step:derives G(parts b bet v))
 (source:derives G(signed X Z(v 0)D(v 1)(pi(v 7)(pi a C))(v 3)))(paid:derives G(fields p v g))
 (ret:derives G(Eq(v 11)(lam a c)))(lab:derives G(Eq(v 17)(bind hd fee al bl))):
 derives G(And(Eq(v 15)g)(node X Z(Succ(Succ(v 0)))(ctx(ctx D(v 7))a)c C bl)).
Proof.
 pose(out:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b(v 0)D(v 1)(pi(v 7)(pi a C))(v 3)(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17))
  cfg(and_left _ _ _ machine)source(and_left _ _ _ step)).
 eapply(from_query G X Z(v 0)D(v 7)(v 11)(pi a C)(v 14)(v 15)(v 16)(v 17)(pars p)(v 0)g(v 5)_
   (and_left _ _ _ out)old ltac:(field models)(and_right _ _ _ out)(and_left _ _ _ paid)).
 intros K f flag more price row ranked;cbn[rename_formula];rewrite ArithmeticFusedSelectedTypedMark.row_ren,!ArithmeticBinaryConstructors.binary_rename.
 apply and_intro;[exact price|].
 pose proof(more _ ret)as rt;cbn[rename_formula]in rt;rewrite ArithmeticBinaryConstructors.binary_rename in rt.
 pose proof(more _ lab)as rl;cbn[rename_formula]in rl;stamp rl.
 rewrite ArithmeticBinaryConstructors.binary_rename in row.
 apply(child K(rx f X)(rn f Z)(Succ(rn f(v 0)))(ctx(rn f D)(rn f(v 7)))(rn f a)(rn f c)(rn f C)(rn f hd)(rn f fee)(rn f al)(rn f bl)).
 - later more (and_left _ _ _ source) ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - eapply ArithmeticFactTransport.transport;[|exact row];eqs.
Qed.

Local Abbreviation choose:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Definition carrier (b:nat->term):=(ArithmeticOccurrenceCopyCarrier.fields(b 3)(b 2)(b 5)(b 4)).
Theorem at_copy G b x e t l A body hd fee L H a c up al bl
 (machine:derives G(valid b))(packet:derives G(kept b x e t l A body hd fee L H a c up al bl))
 (head:derives G(shape body)):
 derives G(Or(shape c)(And(choose(carrier b)(Succ Zero)c)(And(shape up)(And(Eq body up)(Eq H e))))).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyChoice.classify G(carrier b)(Succ Zero)up e c bl body H).
 - exact(and_right _ _ _ machine).
 - apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ packet))))|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ packet))))].
 - exact head.
Qed.
Theorem picked_has_no_body_read G b k c S N bl i j
 (picked:derives G(choose b k c)):derives G(Not(read0 S N c bl i j)).
Proof.
 apply imp_intro.
 pose(w:=ArithmeticDevelopedSelectedBody.shape_of_read _ S N c bl i j(here G (read0 S N c bl i j))).
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language _ true b k c Zero Zero Zero);[apply under;exact picked|].
 intros K f s more fits member.
 pose(no:=ArithmeticDevelopedRigidReturn.not_lambda K TVar(s 0)(rn f c)ltac:(discriminate)(and_left _ _ _ member)).
 pose proof(more _ w)as yes;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in yes;exact(imp_elim _ _ _ no yes).
Qed.
(** Construct the read from the lambda header and the child rank at the
    strict old body. Its two prices occur in the domain and dependent
    codomain formation judgments in this very context. *)
Local Lemma declaration G X Z n D c l U V goal
 (table:derives G(chart X Z))(typed:derives G(node X Z n D c(pi U V)l))(head:derives G(shape c))
 (use:forall K f a i b j,ext G K f->
  derives K(grades(obs(rx f X))(rn f n)(rn f D)(rn f U)(rn f V)a i b j)->
  derives K(read0(src(rx f X))(rn f n)(rn f c)(rn f l)i j)->derives K(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert_bounded G X Z n D c(pi U V)l goal table typed).
 intros K f rule s more fits dep env raw ty lab hdr kids.
 pose proof(more _ head)as fn;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in fn.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply imp_elim;[|exact fn];
   first[solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TVar);[discriminate|exact raw]]|solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TSort);[discriminate|exact raw]]|solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TPi);[discriminate|exact raw]]|solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TApp);[discriminate|exact raw]]]].
 pose(Y:=rx f X).
 pose(basic:=and_left _ _ _ hdr);pose(cal:=and_right _ _ _ hdr).
 rewrite ArithmeticBinaryConstructors.binary_rename in ty.
 pose(prod:=transitivity _ _ _ _ ty(and_left _ _ _ cal)).
 pose(au:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ prod).
 pose(bv:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ prod).
 pose(env1:=ArithmeticBinaryConstructors.binary_equal K GExtend _ _ _ _ env au).
 pose(dep1:=successor _ _ _ dep).
 pose(ann:=and_left _ _ _ (and_right _ _ _ basic));pose(cod:=and_left _ _ _ (and_right _ _ _ cal)).
 apply(use K f(s 3)(s 5)(s 9)(s 10)more).
 - apply and_intro;apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ann)];eqs.
   + exact(and_right _ _ _ ann).
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cod)];eqs.
   + exact(and_right _ _ _ cod).
 - pose(w:=fun k=>nth k[s 0;s 1;s 6;s 7;s 8;Zero;s 11]Zero).
   eapply(ArithmeticFusedOccurrenceCopyInterface.pack K(src Y)(rn f n)(rn f c)(rn f l)(s 5)(s 10)w 0).
   + intros k bound;rewrite PeanoNat.Nat.add_0_r;do 7(destruct k as [|k];[first[apply fits;lia|apply ArithmeticOrderDeductions.zero]|]);lia.
   + apply and_intro;[exact raw|apply and_intro;[exact lab|]].
     eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ cal))];eqs.
Qed.

Theorem at_formation G X Z p b (v:nat->term) D a c hd fee al bl U V g goal
 (cfg:derives G(conditions(obs X)))(old:derives G(rank(src X)))(models:derives G(bank p))
 (machine:derives G(valid b))(step:derives G(parts b bet v))
 (source:derives G(signed X Z(v 0)D(v 1)(pi(v 7)(pi a(pi U V)))(v 3)))(paid:derives G(fields p v g))
 (ret:derives G(Eq(v 11)(lam a c)))(lab:derives G(Eq(v 17)(bind hd fee al bl)))(head:derives G(shape c))
 (n:=Succ(Succ(v 0)))(E:=ctx(ctx D(v 7))a)
 (use:forall K f ca i cb j,ext G K f->
  derives K(grades(obs(rx f X))(rn f n)(rn f E)(rn f U)(rn f V)ca i cb j)->
  derives K(read0(src(rx f X))(rn f n)(rn f c)(rn f bl)i j)->derives K(rename_formula f goal)):
 derives G goal.
Proof.
 pose(row:=at_operator G X Z p b v D a c hd fee al bl(pi U V)g cfg old models machine step source paid ret lab).
 exact(declaration G X Z n E c bl U V goal(and_left _ _ _ source)(and_right _ _ _ row)head use).
Qed.

Theorem at_prices G X Z p b (v:nat->term) D a c hd fee al bl U V g Y ca i cb j
 (cfg:derives G(conditions(obs X)))(old:derives G(rank(src X)))(models:derives G(bank p))
 (machine:derives G(valid b))(step:derives G(parts b bet v))
 (source:derives G(signed X Z(v 0)D(v 1)(pi(v 7)(pi a(pi U V)))(v 3)))(paid:derives G(fields p v g))
 (ret:derives G(Eq(v 11)(lam a c)))(lab:derives G(Eq(v 17)(bind hd fee al bl)))(head:derives G(shape c))
 (n:=Succ(Succ(v 0)))(E:=ctx(ctx D(v 7))a)
 (other:derives G(ArithmeticTypedSourceTransfer.models Y))(wanted:derives G(grades Y n E U V ca i cb j)):
 derives G(read0(src X)n c bl i j).
Proof.
 eapply(at_formation G X Z p b v D a c hd fee al bl U V g _ cfg old models machine step source paid ret lab head).
 intros K f aa ai ab bj more formation receipt;rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren.
 pose proof(more _ wanted)as expected;rewrite ArithmeticRankedLookupInterfaces.grades_ren in expected.
 pose(pair:=ArithmeticFusedPathDeclarationRootProduct.compare K(obs(rx f X))(rename_parameters f Y)(rn f n)(rn f E)(rn f U)(rn f V)
  aa ai ab bj(rn f ca)(rn f i)(rn f cb)(rn f j)
  (ArithmeticTypedSourceTransfer.joint K _ ltac:(later more cfg conditions_rename))
  ltac:(later more other ArithmeticTypedSourceTransfer.models_rename)formation expected).
 exact(ArithmeticDevelopedReturnedBinderOrigin.regrade K _ _ _ _ _ _ _ _ receipt(and_left _ _ _ pair)(and_right _ _ _ pair)).
Qed.

(** At the selected root the registered operator is literally the
    substituted grant. Its registered path supplies both endpoint bounds. *)
Theorem at_registered_input G X Z P w Q U D T V oh th (ad p v:nat->term) f l uf lf W g h
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D T V oh th))
 (original:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w ad f l uf lf W g h))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(ad 4)uf lf(v 0)(v 1)(v 3))
 (hit:derives G(choose(ArithmeticFusedSelectedQuerySource.box w)(ad 3)f))(depth:derives G(Eq(v 0)(w 3))):
 derives G(signed X Z(v 0)D(v 1)T(v 3)).
Proof.
 pose(pos:=and_right _ _ _ (and_left _ _ _ original)).
 pose(anchor:=and_left _ _ _ pos).
 pose(copy:=and_right _ _ _ (and_right _ _ _ pos)).
 assert(all:derives G(ArithmeticDevelopedSourceChecks.models X w))by field grant.
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G(ArithmeticFusedSelectedQuerySource.box w)(ad 3)(ad 5)(w 6)f l uf lf
  (and_right _ _ _ (and_right _ _ _ all))copy hit).
 destruct(ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ same)(and_right _ _ _ same)track)as [[start stop]route].
 exact(ArithmeticDevelopedRegisteredOperator.at_path G X Z P w Q U D T V oh th p(ad 0)(ad 1)(ad 2)(ad 3)(ad 4)(ad 5)(w 6)
   (v 0)(v 1)(v 3)grant anchor start stop route depth(eq_reflexivity _ _)).
Qed.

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

Local Lemma nested_type G X Z n D a c T l goal (table:derives G(chart X Z))
 (typed:derives G(node X Z n D(lam a c)T l))(fn:derives G(shape c))
 (use:forall K f U V,ext G K f->derives K(Eq(rn f T)(pi(rn f a)(pi U V)))->derives K(rename_formula f goal)):derives G goal.
Proof.
 eapply(peel G X Z n D a c T l goal table typed);intros J f W b more first body.
 pose(prod:=ArithmeticDevelopedRegisteredLeaf.lambda_product J(rx f X)(rn f Z)_ _ (rn f c)W b
  ltac:(later more table ArithmeticFusedSelectedTypedMarkTable.model_ren) body ltac:(later more fn ArithmeticFusedOccurrenceCopyHead.shape_ren)).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 J W _ prod).
 intros K h U V next inner;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use K(fun j=>h(f j))U V(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)).
 pose proof(next _ first)as prev;cbn[rename_formula]in prev;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in prev.
 eapply transitivity;[exact prev|];apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact inner].
Qed.

Local Lemma operator_type G X Z n D A a c T l goal
 (signed0:derives G(signed X Z n D(lam A(lam a c))T l))(fn:derives G(shape c))
 (use:forall K f U V,ext G K f->derives K(Eq(rn f T)(pi(rn f A)(pi(rn f a)(pi U V))))->derives K(rename_formula f goal)):derives G goal.
Proof.
 pose(table:=and_left _ _ _ signed0).
 eapply(peel G X Z n D A(lam a c)T l goal table(and_right _ _ _ signed0));intros J f W b more first body.
 rewrite ArithmeticBinaryConstructors.binary_rename in body.
 eapply(nested_type J(rx f X)(rn f Z)(Succ(rn f n))(ctx(rn f D)(rn f A))(rn f a)(rn f c)W b
  (rename_formula f goal)ltac:(later more table ArithmeticFusedSelectedTypedMarkTable.model_ren)body ltac:(later more fn ArithmeticFusedOccurrenceCopyHead.shape_ren)).
 intros K h U V next inner;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use K(fun j=>h(f j))U V(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)).
 rewrite rename_term_comp in inner.
 pose proof(next _ first)as prev;cbn[rename_formula]in prev;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in prev.
 eapply transitivity;[exact prev|];apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact inner].
Qed.

Theorem at_classifier G X Z b (v:nat->term) D T a c goal
 (cfg:derives G(conditions(obs X)))(machine:derives G(valid b))(step:derives G(parts b bet v))
 (source:derives G(signed X Z(v 0)D(v 1)T(v 3)))
 (body:derives G(Eq(v 11)(lam a c)))(fn:derives G(shape c))
 (use:forall K f U V,ext G K f->derives K(Eq(rn f T)(pi(rn f(v 7))(pi(rn f a)(pi U V))))->
   derives K(rename_formula f goal)):derives G goal.
Proof.
 pose(out:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b(v 0)D(v 1)T(v 3)(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17))
   cfg(and_left _ _ _ machine)source(and_left _ _ _ step)).
 apply(operator_type G X Z(v 0)D(v 7)a c T(bind(v 14)(v 15)(v 16)(v 17))goal);[|exact fn|exact use].
 apply and_intro;[exact(and_left _ _ _ out)|].
 pose(tm:=ArithmeticBinaryConstructors.binary_equal G TLam _ _ _ _ (eq_reflexivity G(v 7))body).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ out)];eqs.
Qed.

Local Lemma fields_ren p v g f:rename_formula f(fields p v g)=fields(rr f p)(rr f v)(rn f g).
Proof.
 unfold fields;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren;unfold bind;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity.
Qed.

(** A selected original operator at the registered root supplies the
    signed physical input. Recover the dependent product before reading
    its terminal literal, without supplying any of its classifier fields. *)
Theorem at_earlier G X Z P w Q U D T V oh th b (ad p v:nat->term) f l uf lf W gh hh a c hd fee al bl g goal
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D T V oh th))
 (original:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w ad f l uf lf W gh hh))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(ad 4)uf lf(v 0)(v 1)(v 3))
 (hit:derives G(choose(ArithmeticFusedSelectedQuerySource.box w)(ad 3)f))(depth:derives G(Eq(v 0)(w 3)))
 (models:derives G(bank p))(machine:derives G(valid b))(step:derives G(parts b bet v))(paid:derives G(fields p v g))
 (ret:derives G(Eq(v 11)(lam a c)))(lab:derives G(Eq(v 17)(bind hd fee al bl)))(head:derives G(shape c))
 (n:=Succ(Succ(v 0)))(E:=ctx(ctx D(v 7))a)
 (use:forall J j A B ca i cb k,ext G J j->derives J(Eq(rn j T)(pi(rn j(v 7))(pi(rn j a)(pi A B))))->
   derives J(grades(obs(rx j X))(rn j n)(rn j E)A B ca i cb k)->
   derives J(read0(src(rx j X))(rn j n)(rn j c)(rn j bl)i k)->derives J(rename_formula j goal)):
 derives G goal.
Proof.
 pose(source:=at_registered_input G X Z P w Q U D T V oh th ad p v f l uf lf W gh hh grant original track hit depth).
 assert(cfg:derives G(conditions(obs X)))by field grant.
 pose(inputs:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ grant).
 pose(ms:=ArithmeticDevelopedRegisteredOperandCopy.price_model inputs).
 eapply(at_classifier G X Z b v D T a c goal cfg machine step source ret head).
 intros J j A B more eq.
 pose proof(more _ source)as orig;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren in orig.
 assert(typed:derives J(signed(rx j X)(rn j Z)(rn j(v 0))(rn j D)(rn j(v 1))(pi(rn j(v 7))(pi(rn j a)(pi A B)))(rn j(v 3)))).
 {apply and_intro;[exact(and_left _ _ _ orig)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ orig)];eqs]. }
 pose proof(more _ ret)as ret1;cbn[rename_formula]in ret1;rewrite ArithmeticBinaryConstructors.binary_rename in ret1.
 pose proof(more _ lab)as lab1;cbn[rename_formula]in lab1;stamp lab1.
 eapply(at_formation J(rx j X)(rn j Z)(rr j p)(rr j b)(rr j v)(rn j D)(rn j a)(rn j c)(rn j hd)(rn j fee)(rn j al)(rn j bl)A B(rn j g)(rename_formula j goal)
  ltac:(later more cfg conditions_rename)(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms)
  ltac:(later more models ArithmeticUniformStampObservers.models_ren)
  ltac:(later more machine ArithmeticLiftedPassAgreementEffects.valid_ren)
  ltac:(later more step ArithmeticLiftedPassFunctionality.observations_ren)typed ltac:(later more paid fields_ren)
  ret1 lab1 ltac:(later more head ArithmeticFusedOccurrenceCopyHead.shape_ren)).
 intros K h aa ai ab bj next form reading;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(jh:=fun x=>h(j x)).
 pose proof(next _ eq)as full;cbn[rename_formula]in full;rewrite !ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in full.
 eapply(use K jh(rn h A)(rn h B)aa ai ab bj(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)full).
 - unfold E,n,jh;rewrite !ArithmeticBinaryConstructors.binary_rename.
   change (rr j v 0) with (rn j(v 0)) in form;change (rr j v 7) with (rn j(v 7)) in form;cbn[rename_term]in form;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in form;exact form.
 - unfold n,jh;change (rr j v 0) with (rn j(v 0)) in reading;cbn[rename_term]in reading;rewrite ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in reading;exact reading.
Qed.

End ArithmeticDevelopedEnclosingBodyQuery.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_operator.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_copy.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.picked_has_no_body_read.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_formation.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_prices.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_registered_input.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_classifier.
Print Assumptions ArithmeticDevelopedEnclosingBodyQuery.at_earlier.
