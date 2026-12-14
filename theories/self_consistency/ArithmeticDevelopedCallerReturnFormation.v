(** The grades exposed by the registered caller's own read also type the
    two components of the source codomain under the strict return induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticNormalizedProgram ArithmeticFusedMarkedCallerReturn ArithmeticFusedRetainedSelectedDomain
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCompactDependentFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedReturnGradeInduction ArithmeticDevelopedLowerSortReturn
 ArithmeticDevelopedCallerFormation ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticTypedProductGrades.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCertifiedShift ArithmeticDevelopedDomainGap ArithmeticShiftNodeView ArithmeticClauseFormula.
Module ArithmeticDevelopedCallerReturnFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation app:=(binary TApp).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation booked:=ArithmeticDevelopedCallerFormation.data. Local Abbreviation formed:=ArithmeticDevelopedCallerFormation.result.
Local Abbreviation raw P op l:=(fact(syntax_table P)(Succ(syntax_bound P))op l).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition matched G Q M n D A U V L H z result:=forall J f a i b j,mv G J f->
 derives J(grades(rename_parameters f Q)(rn f n)(rn f D)(rn f L)(rn f H)a i b j)->
 derives J(grades(rename_parameters f M)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f U)(rn f V)a i b j)->
 derives J(raw(rename_parameters f Q)Maximum[Succ i;j;rn f z])->derives J(rename_formula f result).

Theorem at_source G X S0 M N w n D fn x C o U V L H parent result
 (Q:=obs X)(mc:derives G(conditions S0))(qm:derives G(inc Q M))(mm:derives G(conditions M))(mn:derives G(inc M N))
 (sq:derives G(size S0 w))(paid:derives G(funds w M))(original:derives G(orig X n D fn x C o))
 (input:derives G(ArithmeticFusedCompactVariableOrigin.typed S0 n D(app fn x)C))
 (shape:derives G(Eq(o 1)(pi U V)))(receipt:derives G(booked Q n D x(o 1)(o 6)(o 7)C(o 5)L H))
 (ih:derives G(past M N parent))(lower:derives G(Le(Succ(o 3))parent))
 (go:matched G Q M n D(o 0)U V L H(o 5)result):derives G result.
Proof.
 pose(fields0:=and_left _ _ _ (and_right _ _ _ original)).
 pose(child:=and_left _ _ _ fields0).
 pose(sh:=ArithmeticBinaryConstructors.binary_equal G TPi(o 0)(o 1)(o 0)(pi U V)(eq_reflexivity _ _)shape).
 assert(op:derives G(ty M n D fn(pi(o 0)(pi U V)))).
 {eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing [n;D;fn;pi(o 0)(o 1)]qm child)];eqs. }
 pose(form:=and_left _ _ _ original).
 pose(old:=and_left _ _ _ input).
 assert(subject:derives G(ty S0 n D(app fn x)(pi L H))).
 {pose(e:=and_left _ _ _ receipt);eapply ArithmeticFactTransport.transport;[|exact old];eqs. }
 assert(component:derives G(grades Q n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field form.
 pose(domain:=and_left _ _ _ (ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ qm component)).
 pose(out:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ receipt))).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 4(ArithmeticTypedSourcePackets.bound Q));[|exact out].
 unfold ArithmeticQuantifierBlocks.raise;pose(f:=fun k:nat=>4+k).
 match goal with |-derives (?P::?K) _=>pose(J:=P::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G(ArithmeticTypedSourcePackets.bound Q)P);pose(got:=here K P) end.
 pose(Q1:=rename_parameters f Q);pose(M1:=rename_parameters f M).
 assert(after:derives J(grades Q1(rn f n)(rn f D)(rn f L)(rn f H)(Var 3)(Var 2)(Var 1)(Var 0))).
 {apply and_intro;apply and_intro;field got. }
 pose(localgrades:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ ltac:(lift m qm ArithmeticTypedSourceTransfer.includes_rename) after).
 eapply(go J f (Var 3)(Var 2)(Var 1)(Var 0)m after);[|field got].
 eapply(ArithmeticFusedCompactDependentFormation.from_typing_using J (rename_parameters f S0) M1(rn f w)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f L)(rn f H)
 (rn f(o 0))(rn f U)(rn f V)(rn f(o 2))(rn f(o 3))(Var 3)(Var 2)(Var 1)(Var 0)(rn f parent)).
 - lift m mc conditions_rename.
 - lift m mm conditions_rename.
 - lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren.
 - lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - pose proof(m _ (and_right _ _ _ input))as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf;exact nf.
 - pose proof(m _ subject)as sub;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in sub;exact sub.
 - pose proof(m _ op)as fn0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in fn0;exact fn0.
 - lift m domain ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - exact localgrades.
 - eapply(ArithmeticDevelopedLowerSortReturn.ByReturn(rename_parameters f N));[lift m mn ArithmeticTypedSourceTransfer.includes_rename|lift m ih ArithmeticFusedReturnGradeInduction.prior_ren].
 - exact(m _ lower).
Qed.

Theorem at_read G X M N w n D fn x C o U V L H parent result
 (Q:=obs X)(mq:derives G(conditions Q))(mm:derives G(conditions M))(mn:derives G(inc M N))
 (sq:derives G(size Q w))(paid:derives G(funds w M))(original:derives G(orig X n D fn x C o))
 (shape:derives G(Eq(o 1)(pi U V)))(receipt:derives G(booked Q n D x(o 1)(o 6)(o 7)C(o 5)L H))
 (ih:derives G(past M N parent))(lower:derives G(Le(Succ(o 3))parent))
 (go:matched G Q M n D(o 0)U V L H(o 5)result):derives G result.
Proof.
 pose(qm:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 eapply(at_source G X Q M N w n D fn x C o U V L H parent result mq qm mm mn sq paid original);[|exact shape|exact receipt|exact ih|exact lower|exact go].
 apply and_intro;field(and_left _ _ _ original).
Qed.

Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Definition shifted G k B E u Z:=forall J f U V,mv G J f->
 derives J(Eq(rn f u)(pi U V))->derives J(link(rn f k)(rn f B)U)->
 derives J(link(Succ(rn f k))(rn f E)V)->derives J(rename_formula f Z).

Lemma shifted_product G k B E u Z (row:derives G(link k(pi B E)u))(go:shifted G k B E u Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedCertifiedShift.open_witness G k(pi B E)u Z row).
 intros J f R m saved;rewrite ArithmeticBinaryConstructors.binary_rename in saved.
 pose(W:=ArithmeticDevelopedCertifiedShift.size(rn f k)(pi(rn f B)(rn f E))(rn f u)).
 pose(table:=and_left _ _ _ saved).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 W);[|exact(ArithmeticShiftNodeView.node_view J ArithmeticBinaryConstructors.PiNode W R(rn f k)(rn f B)(rn f E)(rn f u)table(and_right _ _ _ saved))].
 unfold ArithmeticQuantifierBlocks.raise;pose(g:=fun i:nat=>2+i).
 match goal with |-derives (?P::?K) _=>pose(L:=P::K);pose(next:=ArithmeticSourceModelWitnesses.under_block 2 J W P);pose(parts:=here K P)end.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(full:=join _ _ _ _ _ m next).
 pose proof(next _ table)as model0;rewrite model_rename in model0.
 eapply(go L _ (Var 1)(Var 0)full);unfold ArithmeticClauseFormula.up in parts.
 - pose(eq0:=and_left _ _ _ parts);rewrite <-rename_term_comp;exact eq0.
 - pose proof(ArithmeticDevelopedCertifiedShift.record L(rn g W)(rn g R)(rn g(rn f k))(rn g(rn f B))(Var 1)model0(and_left _ _ _ (and_right _ _ _ parts)))as child.
   rewrite !rename_term_comp in child;exact child.
 - pose proof(ArithmeticDevelopedCertifiedShift.record L(rn g W)(rn g R)(Succ(rn g(rn f k)))(rn g(rn f E))(Var 0)model0(and_right _ _ _ (and_right _ _ _ parts)))as child.
   rewrite !rename_term_comp in child;exact child.
Qed.

Definition nested G Q M n D A k B E cod L H z result:=forall J f U V,mv G J f->
 derives J(Eq(rn f cod)(pi U V))->derives J(link(Succ(rn f k))(rn f B)U)->
 derives J(link(Succ(Succ(rn f k)))(rn f E)V)->
 matched J(rename_parameters f Q)(rename_parameters f M)(rn f n)(rn f D)(rn f A)U V(rn f L)(rn f H)(rn f z)(rename_formula f result).

Theorem at_source_product G X S0 M N w n D fn x C o k V ann B E L H parent result
 (Q:=obs X)(mc:derives G(conditions S0))(qm:derives G(inc Q M))(mm:derives G(conditions M))(mn:derives G(inc M N))
 (sq:derives G(size S0 w))(paid:derives G(funds w M))(original:derives G(orig X n D fn x C o))
 (input:derives G(ArithmeticFusedCompactVariableOrigin.typed S0 n D(app fn x)C))
 (gap:derives G(link k V(pi(o 0)(o 1))))(physical:derives G(Eq V(pi ann(pi B E))))
 (receipt:derives G(booked Q n D x(o 1)(o 6)(o 7)C(o 5)L H))
 (ih:derives G(past M N parent))(lower:derives G(Le(Succ(o 3))parent))
 (go:nested G Q M n D(o 0)k B E(o 1)L H(o 5)result):derives G result.
Proof.
 pose(children:=ArithmeticDevelopedDomainGap.identify G k V(pi(o 0)(o 1))ann(pi B E)(o 0)(o 1)gap physical(eq_reflexivity _ _)).
 eapply(shifted_product G(Succ k)B E(o 1)result(and_right _ _ _ children)).
 intros J f U H0 m literal left right.
 eapply(at_source J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f S0)(rename_parameters f M)(rename_parameters f N)
 (rn f w)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f C)(fun i=>rn f(o i))U H0(rn f L)(rn f H)(rn f parent)(rename_formula f result)).
 - lift m mc conditions_rename.
 - lift m qm ArithmeticTypedSourceTransfer.includes_rename.
 - lift m mm conditions_rename.
 - lift m mn ArithmeticTypedSourceTransfer.includes_rename.
 - lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren.
 - lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - lift m original ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof(m _ input)as sub;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in sub;exact sub.
 - exact literal.
 - lift m receipt ArithmeticDevelopedCallerFormation.data_ren.
 - lift m ih ArithmeticFusedReturnGradeInduction.prior_ren.
 - exact(m _ lower).
 - exact(go J f U H0 m literal left right).
Qed.

Theorem at_nested G X M N w n D fn x C o k V ann B E L H parent result
 (Q:=obs X)(mq:derives G(conditions Q))(mm:derives G(conditions M))(mn:derives G(inc M N))
 (sq:derives G(size Q w))(paid:derives G(funds w M))(original:derives G(orig X n D fn x C o))
 (gap:derives G(link k V(pi(o 0)(o 1))))(physical:derives G(Eq V(pi ann(pi B E))))
 (receipt:derives G(booked Q n D x(o 1)(o 6)(o 7)C(o 5)L H))
 (ih:derives G(past M N parent))(bounds:derives G(ArithmeticTypedProductGrades.bounds(o 3)(o 5)parent))
 (go:nested G Q M n D(o 0)k B E(o 1)L H(o 5)result):derives G result.
Proof.
 pose(qm:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 eapply(at_source_product G X Q M N w n D fn x C o k V ann B E L H parent result mq qm mm mn sq paid original);[|exact gap|exact physical|exact receipt|exact ih|exact(and_left _ _ _ bounds)|exact go].
 apply and_intro;field(and_left _ _ _ original).
Qed.

Definition demand G Q M n D x C (o:nat->term) k B E result:=forall J f L H,mv G J f->
 derives J(booked(rename_parameters f Q)(rn f n)(rn f D)(rn f x)(rn f(o 1))(rn f(o 6))(rn f(o 7))(rn f C)(rn f(o 5))L H)->
 nested J(rename_parameters f Q)(rename_parameters f M)(rn f n)(rn f D)(rn f(o 0))(rn f k)(rn f B)(rn f E)(rn f(o 1))L H(rn f(o 5))(rename_formula f result).

Theorem at_registered G X M N w n D fn x C (o:nat->term) k V ann B E parent result
 (Q:=obs X)(mq:derives G(conditions Q))(mm:derives G(conditions M))(mn:derives G(inc M N))
 (sq:derives G(size Q w))(paid:derives G(funds w M))(original:derives G(orig X n D fn x C o))
 (gap:derives G(link k V(pi(o 0)(o 1))))(physical:derives G(Eq V(pi ann(pi B E))))
 (receipt:derives G(formed Q n D x(o 1)(o 6)(o 7)C(o 5)))
 (ih:derives G(past M N parent))(bounds:derives G(ArithmeticTypedProductGrades.bounds(o 3)(o 5)parent))
 (go:demand G Q M n D x C o k B E result):derives G result.
Proof.
 eapply(ArithmeticDevelopedCallerFormation.open_result G Q n D x(o 1)(o 6)(o 7)C(o 5)result receipt).
 intros J f L H m actual.
 eapply(at_nested J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f M)(rename_parameters f N)
 (rn f w)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f C)(fun i=>rn f(o i))(rn f k)(rn f V)(rn f ann)(rn f B)(rn f E)L H(rn f parent)(rename_formula f result)).
 - lift m mq conditions_rename.
 - lift m mm conditions_rename.
 - lift m mn ArithmeticTypedSourceTransfer.includes_rename.
 - lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren.
 - lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - lift m original ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof(m _ gap)as gp;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in gp;exact gp.
 - pose proof(m _ physical)as at0;cbn[rename_formula]in at0;rewrite !ArithmeticBinaryConstructors.binary_rename in at0;exact at0.
 - exact actual.
 - lift m ih ArithmeticFusedReturnGradeInduction.prior_ren.
 - apply and_intro;[exact(m _ (and_left _ _ _ bounds))|exact(m _ (and_right _ _ _ bounds))].
 - exact(go J f L H m actual).
Qed.

End ArithmeticDevelopedCallerReturnFormation.
Print Assumptions ArithmeticDevelopedCallerReturnFormation.at_read.
Print Assumptions ArithmeticDevelopedCallerReturnFormation.at_registered.
