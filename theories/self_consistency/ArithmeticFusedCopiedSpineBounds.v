(** A visible application on the original operator spine carries its
    codomain grade in its actual stamp. The next original application
    spends one unit for its domain and can keep its codomain grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticFusedCopiedSpineGrade
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedSpineTotal ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedCallerProductTyping ArithmeticMaximumFunctionality ArithmeticTypedProductGrades ArithmeticLookupFunctionality ArithmeticTypedSourcePackets
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDomainSyntax.
Module ArithmeticFusedCopiedSpineBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation bd:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation price:=ArithmeticFusedCopiedSpineGrade.price. Local Abbreviation label:=ArithmeticFusedSelectedApplication.ArithmeticFusedSelectedApplication.label.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation head:=ArithmeticFusedSelectedSpineSyntax.app_head. Local Abbreviation look Q D k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[D;k;U]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition anchor Q n D k U c rank:=And(look Q D k U)(And(nf Q n U)(sorted Q n D U c rank)).
Lemma anchor_ren Q n D k U c rank f:rename_formula f(anchor Q n D k U c rank)=anchor(rename_parameters f Q)(rn f n)(rn f D)(rn f k)(rn f U)(rn f c)(rn f rank).
Proof. unfold anchor;cbn[rename_formula];rewrite fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticWorkerBodyLabelledLambda.sorted_rename;reflexivity. Qed.
Lemma maximum G Q n D U V c r a i b j (mq:derives G(conditions Q))(normal:derives G(nf Q n(pi U V)))
 (cost:derives G(sorted Q n D(pi U V)c r))(pair:derives G(grades Q n D U V a i b j)):derives G(bd i j r).
Proof.
 pose(m:=ArithmeticFusedCallerProductTyping.maximum G Q Q n D U V a i b j c r mq mq normal cost pair).
 pose(v:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ mq)m).
 apply and_intro;[exact(and_left _ _ _ v)|exact(and_left _ _ _ (and_right _ _ _ v))].
Qed.
Lemma selected G Q n D k U c rank A B da i db j (mq:derives G(conditions Q))(start:derives G(anchor Q n D k U c rank))
 (entry:derives G(look Q D k(pi A B)))(names:derives G(grades Q n D A B da i db j)):derives G(bd i j rank).
Proof.
 pose(same:=ArithmeticLookupFunctionality.lookup_unique G _ _ D k U(pi A B)(original_model _ _ mq)(and_left _ _ _ start)entry).
 pose(before:=and_right _ _ _ (and_right _ _ _ start)).
 eapply(maximum G Q n D A B c rank da i db j mq);[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ start))];eqs|
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ before)];eqs|exact(and_right _ _ _ before)]|exact names].
Qed.

Theorem at_child G X n D f y L H o ca av cb bv mark rank (mq:derives G(conditions(obs X)))(inner:derives G(orig X n D f y(pi L H)o))
 (grades0:derives G(grades(obs X)n D L H ca av cb bv))(stamp:derives G(Eq mark(label o)))(cost:derives G(price mark rank)):derives G(bd av bv rank).
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ inner)).
 assert(sorted0:derives G(sorted(obs X)n D(pi L H)(o 4)(o 5)))by(apply and_intro;field parts).
 eapply(ArithmeticTypedProductGrades.rank_bound G av bv(o 5)rank).
 - eapply maximum;[exact mq|field parts|exact sorted0|exact grades0].
 - exact(ArithmeticFusedCopiedSpineGrade.read G mark o rank stamp cost).
Qed.

Theorem proper G X table n D f L H mark ca av cb bv rank (mx:derives G(ready X))(ct:derives G(chart X table))
 (call:derives G(head f))(node:derives G(signed X table n D f(pi L H)mark))
 (grades0:derives G(grades(obs X)n D L H ca av cb bv))(cost:derives G(price mark rank)):derives G(bd av bv rank).
Proof.
 eapply(ArithmeticFusedSelectedSpineTotal.open_app G f _ call);intros J g fn x m lit.
 pose(X1:=ren g X). pose proof(m _ node)as old;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in old.
 assert(row0:derives J(signed X1(rn g table)(rn g n)(rn g D)(app fn x)(pi(rn g L)(rn g H))(rn g mark)))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 eapply(ArithmeticFusedSelectedTypedMarkView.application J X1(rn g table)(rn g n)(rn g D)fn x(pi(rn g L)(rn g H))(rn g mark)_ ltac:(lift m ct ArithmeticFusedSelectedTypedMarkTable.model_ren)row0).
 intros K h o more tag source _ _;rewrite ArithmeticDomainSyntax.ArithmeticDomainSyntax.rename_formula_comp,ArithmeticTypedProductGrades.bounds_rename.
 pose(full:=fun i=>h(g i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 unfold X1 in source;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in source.
 rewrite rename_term_comp in tag.
 exact(at_child K(ren full X)(rn full n)(rn full D)(rn h fn)(rn h x)(rn full L)(rn full H)o(rn full ca)(rn full av)(rn full cb)(rn full bv)(rn full mark)(rn full rank)
 ltac:(lift both (and_left _ _ _ mx) conditions_rename)source ltac:(lift both grades0 ArithmeticRankedLookupInterfaces.grades_ren)tag ltac:(lift both cost ArithmeticFusedCopiedSpineGrade.price_ren)).
Qed.
End ArithmeticFusedCopiedSpineBounds.
Print Assumptions ArithmeticFusedCopiedSpineBounds.selected.
Print Assumptions ArithmeticFusedCopiedSpineBounds.proper.
