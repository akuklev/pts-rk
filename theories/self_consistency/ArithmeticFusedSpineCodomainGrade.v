(** Price the lifted codomain read at the original application returning a
    product. Both typed components and the iteration count come from the
    original formation and its observed maximum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticCapturedBinderRows
 ArithmeticFusedCodomainIteration ArithmeticFusedCodomainComparison ArithmeticFusedCodomainProbeLift ArithmeticFusedLowerSortSubstitution ArithmeticFusedSortGradeInduction
 ArithmeticFusedZeroSelection ArithmeticFusedZeroHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedRetainedSelectedDomain ArithmeticFusedMarkedCallerReturn
 ArithmeticDevelopedClassifierNormal ArithmeticTypedSourceTransfer ArithmeticGreedyClassifierGrades ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSpineRigidFormation ArithmeticMaximumFunctionality ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRankStampNodes ArithmeticRankedLookupInterfaces ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedSymbolicFreshLookup.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedSpineCodomainGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation one:=(Succ Zero). Local Abbreviation lit:=(srt(nc 0)). Local Abbreviation quote0:=(unary CVar(atom TSort)).
Local Opaque iterate.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition cost n D A U L:=sum[Succ(Succ n);xt(xt D A)U;Succ n;xt D L;one;lit;quote0;atom CVar;xt D A].
Lemma cost_sub n D A U L f:subst_term f(cost n D A U L)=cost(subst_term f n)(subst_term f D)(subst_term f A)(subst_term f U)(subst_term f L).
Proof. reflexivity. Qed.
Lemma allocate G v n D A U L (small:forall j,derives G(Le(nth j[n;D;A;U;L]Zero)v)):derives G(Le(cost n D A U L)(iterate 128 v)).
Proof. pose proof(expression_bound(cost(Var 0)(Var 1)(Var 2)(Var 3)(Var 4))G _ v small)as h;rewrite cost_sub in h.
 eapply transitive;[exact h|apply height_monotone;vm_compute;lia]. Qed.
Definition rows Q M n y U V L H raised x r dh dr w:=And(raw Q Shift[Zero;y;raised])
 (And(row Q n Zero y U x dh L)(And(row Q(Succ n)one raised V r dr H)(ArithmeticFusedCodomainProbeLift.pair M raised w))).
Lemma rows_ren Q M n y U V L H raised x r dh dr w f:rename_formula f(rows Q M n y U V L H raised x r dh dr w)=
 rows(rename_parameters f Q)(rename_parameters f M)(rn f n)(rn f y)(rn f U)(rn f V)(rn f L)(rn f H)
 (rn f raised)(rn f x)(rn f r)(rn f dh)(rn f dr)(rn f w).
Proof. unfold rows;cbn[rename_formula];rewrite fact_rename,!ArithmeticCapturedBinderRows.row_ren,ArithmeticFusedCodomainProbeLift.pair_ren;reflexivity. Qed.
Theorem at_rows_using G X M v n D f y L H o U V ua ui c a la li d b rank raised x r dh dr twice
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V ua ui c a))(after:derives G(grades(obs X)n D L H la li d b))
 (max0:derives G(raw M Maximum[Succ ui;a;o 5]))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ(o 3))rank))
 (data:derives G(rows(obs X)M n y U V L H raised x r dh dr twice)):derives G(Eq a b).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M v sq paid)).
 pose(parts:=and_left _ _ _ (and_right _ _ _ source)). pose(sh:=and_left _ _ _ data). pose(left:=and_left _ _ _ (and_right _ _ _ data)).
 pose(right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))). pose(pair:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 assert(arg0:derives G(ty Q n D y(o 0)))by field parts.
 pose(input:=fun j=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D y(o 0)j arg0)(and_right _ _ _ sq)).
 pose(op:=fun tag vs i (h:derives G(raw Q tag vs))=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ tag vs i h))(and_left _ _ _ sq)).
 pose(read:=fun n1 t h z i (pr:derives G(ArithmeticTypedSourcePackets.read Q n1 t h z))=>transitive _ _ _ _
 (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n1 t h z i pr)(and_right _ _ _ sq)).
 pose(su:=fun j=>op _ _ j(and_left _ _ _ left)). pose(sv:=fun j=>op _ _ j(and_left _ _ _ right)).
 pose(gl:=fun j=>read _ _ _ _ j(and_right _ _ _ left)). pose(gr:=fun j=>read _ _ _ _ j(and_right _ _ _ right)).
 assert(nb:derives G(num Q(o 4)(o 5)))by field parts. pose(total:=op _ _ 1 nb).
 pose(max1:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ mm)max0).
 pose(max2:=ArithmeticFusedSpineRigidFormation.maximum G X n D f y L H o la li d b mx source after).
 pose(ui0:=ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ max1)). pose(li0:=ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ max2)).
 pose(a0:=and_left _ _ _ (and_right _ _ _ max1)). pose(b0:=and_left _ _ _ (and_right _ _ _ max2)).
 pose(w:=iterate 128 v). pose(top:=increasing 128 G v).
 assert(room:derives G(Le(cost n D(o 0)U L)w)).
 { apply allocate;intros [|[|[|[|[|p]]]]];[exact(input 0)|exact(input 1)|exact(input 3)|exact(su 2)|exact(gl 3)|destruct p;apply zero]. }
 assert(base:ArithmeticFusedCodomainIteration.basis G M w(Succ(Succ n))(xt(xt D(o 0))U)(Succ n)(xt D L)one raised twice).
 { constructor;[exact mm| | | |exact(and_left _ _ _ pair)|exact(and_right _ _ _ pair)].
   - unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|field paid].
   - unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|field paid].
   - intros [|[|[|[|[|[|[|[|[|p]]]]]]]]];try solve[eapply transitive;[|exact room];unfold cost;ArithmeticFusedZeroSelection.pick];
     [eapply transitive;[exact(op _ _ 2 sh)|exact top]|destruct p;apply zero]. }
 assert(arg:derives G(typed M n D y(o 0))).
 {apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ incl arg0)|].
  eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl).
  exact(and_right _ _ _ (ArithmeticFusedZeroHead.children _ Q ArithmeticBinaryConstructors.AppNode n f y mq(and_left _ _ _ (and_left _ _ _ source)))). }
 assert(ann:derives G(sorted M n D(o 0)(o 2)(o 3))).
 { eapply(ArithmeticGreedyClassifierGrades.lift_sort G Q M _ _ _ _ _ incl);apply and_intro;field parts. }
 pose(whole:=ArithmeticDevelopedClassifierNormal.fixed G Q M v n D f(pi(o 0)(o 1))mq mm sq paid ltac:(field parts)).
 pose(children:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm whole).
 assert(product:derives G(nf M(Succ n)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ children)];eqs).
 pose(old:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode(Succ n)U V mm product).
 pose(seen:=ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.PiNode n L H mq ltac:(field parts)).
 pose(ls:=ArithmeticGreedyClassifierGrades.lift_sort G Q M n D L la li incl(and_left _ _ _ after)).
 pose(rs:=ArithmeticGreedyClassifierGrades.lift_sort G Q M(Succ n)(xt D L)H d b incl(and_right _ _ _ after)).
 eapply(ArithmeticFusedCodomainComparison.compare_using G M w n D y(o 0)U L x dh raised twice(o 2)(o 3)ua ui la li a b(o 5)rank V r dr H c d base).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|p]]]]]]]]]]]]]];try solve[eapply transitive;[|exact top];
     first[exact(input 0)|exact(input 1)|exact(input 2)|exact(input 3)|exact(su 2)|exact(gl 1)|exact(gl 2)|exact(gl 3)|exact total|
       exact(transitive _ _ _ _ ui0 total)|exact(transitive _ _ _ _ li0 total)|exact(transitive _ _ _ _ a0 total)|exact(transitive _ _ _ _ b0 total)]];
   [eapply transitive;[|exact room];unfold cost;ArithmeticFusedZeroSelection.pick|destruct p;apply zero].
 - exact ann.
 - exact(and_left _ _ _ children).
 - exact arg.
 - apply and_intro;[field(and_left _ _ _ before)|exact(and_left _ _ _ old)].
 - exact(and_right _ _ _ (and_left _ _ _ before)).
 - apply and_intro;[exact(and_left _ _ _ ls)|eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl);exact(and_left _ _ _ seen)].
 - exact(and_right _ _ _ ls).
 - exact(ArithmeticTypedSourceTransfer.numeric G Q M Shift _ incl sh).
 - exact(ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ incl left).
 - exact(and_left _ _ _ max1).
 - exact(and_left _ _ _ max2).
 - exact ih.
 - exact lower.
 - apply and_intro;[field(and_right _ _ _ before)|exact(and_right _ _ _ old)].
 - exact(and_right _ _ _ (and_right _ _ _ before)).
 - apply and_intro;[exact(and_left _ _ _ rs)|eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl);exact(and_right _ _ _ seen)].
 - exact(and_right _ _ _ rs).
 - exact(ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ incl right).
 - intros [|[|[|[|p]]]];[exact(transitive _ _ _ _ (sv 2)top)|exact(transitive _ _ _ _ (gr 1)top)|exact(transitive _ _ _ _ (gr 2)top)|exact(transitive _ _ _ _ (gr 3)top)|destruct p;apply zero].
Qed.
Theorem at_rows G X M v n D f y L H o U V ua ui c a la li d b rank raised x r dh dr twice
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(grades M(Succ n)(xt D(o 0))U V ua ui c a))(after:derives G(grades(obs X)n D L H la li d b))
 (max0:derives G(raw M Maximum[Succ ui;a;o 5]))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(o 3))rank))
 (data:derives G(rows(obs X)M n y U V L H raised x r dh dr twice)):derives G(Eq a b).
Proof. eapply(at_rows_using G X M v n D f y L H o U V ua ui c a la li d b rank raised x r dh dr twice);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedSpineCodomainGrade.
Print Assumptions ArithmeticFusedSpineCodomainGrade.at_rows.
