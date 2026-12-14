(** Read the actual operand mark in a copied application.  A non-lambda
    preserves both returned grades. A lambda supplies its original typed body,
    the body's mark, and a strictly smaller domain grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedSelectedGuardedProduct
 ArithmeticFusedSelectedResultCaptured ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedSelectedApplication
 ArithmeticFusedSpineImages ArithmeticTypedSort ArithmeticTypedApplication ArithmeticTypedLiftFresh ArithmeticTypedBinders
 ArithmeticGuardedArgumentWorker ArithmeticFactTransport ArithmeticRankStampGrade ArithmeticTypedProductGrades
 ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticSelectedLambdaComparison
 ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedSelectedSpineSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedPathDeclarationHead ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetEvidence ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer.
Module ArithmeticFusedSelectedProductFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi := (binary TPi). Local Abbreviation lam := (binary TLam). Local Abbreviation xt := (binary GExtend).
Local Abbreviation app := (binary TApp). Local Abbreviation var := (unary TVar).
Local Abbreviation nonlambda t := (Not (ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Abbreviation stamp := ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ranks0 := ArithmeticRankedLookupInterfaces.grades. Local Abbreviation typed := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation signed := ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart := ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation bind := ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation entry := ArithmeticRankStampWitness.entry.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready := ArithmeticSelectedStampLeaves.ready.
Local Abbreviation grades_read X := (ArithmeticFusedOccurrenceCopyInterface.reading (ArithmeticSelectedLambdaComparison.source X)).
Local Ltac eqs := repeat first [split|exact tt|apply eq_reflexivity|assumption].

(** All fields come from one table row. The body height is retained since it
    identifies the rank entry at the very body mark of the operand. *)
Definition functional X Z n D u T l v A t B a i b j g al bl height :=
 And (Eq u (lam A t)) (And (Eq T (pi A B)) (And (Eq l (bind g i al bl))
 (And (ranks0 (obs X) n D A B a i b j) (And (ArithmeticTypedProductGrades.bounds i j v)
 (And (typed (obs X) (Succ n) (xt D A) t B) (And (nf (obs X) (Succ n) t)
 (And (signed X Z (Succ n) (xt D A) t B bl)
 (And (entry (obs X) (ranks X) (Succ n) t bl j height) (grades_read X n (lam A t) l i j))))))))).

Theorem operand G X Z n D u T l code v result
 (mx : derives G (conditions (obs X))) (table : derives G (chart X Z))
 (node : derives G (signed X Z n D u T l)) (normal : derives G (nf (obs X) n u))
 (price : derives G (stamp (obs X) n D T code v))
 (rigid : forall J f, mv G J f -> derives J (nonlambda (rn f u)) -> derives J (rename_formula f result))
 (abstraction : forall J f A t B a i b j g al bl height, mv G J f ->
   derives J (functional (ren f X) (rn f Z) (rn f n) (rn f D) (rn f u) (rn f T) (rn f l) (rn f v)
     A t B a i b j g al bl height) -> derives J (rename_formula f result)) : derives G result.
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.invert; [exact table|exact node|].
 intros J f rule s m en ed et eT el hdr kids.
 destruct rule as [[]|[]|].
 all: try solve [eapply (rigid J f m); eapply ArithmeticFusedSpineImages.transfer; [apply symmetry;exact et|
   first [apply ArithmeticTypedLiftFresh.variable_not_lambda|apply ArithmeticTypedSort.not_lambda|
          apply ArithmeticTypedBinders.product_not_lambda|apply ArithmeticTypedApplication.not_lambda]]].
 pose (Y := ren f X); pose (Q := obs Y).
 pose (basic := and_left _ _ _ hdr); pose (cal := and_right _ _ _ hdr).
 pose (A := s 0); pose (t := s 1); pose (B := s 4).
 pose (product := transitivity _ _ _ _ eT (and_left _ _ _ cal)).
 pose (mQ := ltac:(lift m mx conditions_rename) : derives J (conditions Q)).
 pose proof (m _ normal) as nu; rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu.
 assert (nn : derives J (nf Q (rn f n) (lam A t))) by (eapply ArithmeticFactTransport.transport; [|exact nu]; eqs).
 pose (children := ArithmeticFusedZeroHead.children J Q ArithmeticBinaryConstructors.LamNode (rn f n) A t mQ nn).
 pose (domain := and_left _ _ _ (and_right _ _ _ basic)).
 pose (codomain := and_left _ _ _ (and_right _ _ _ cal)).
 assert (grades : derives J (ranks0 Q (rn f n) (rn f D) A B (s 3) (s 5) (s 9) (s 10))).
 { apply and_intro; eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;
   [apply symmetry;exact en|apply symmetry;exact ed|exact domain|apply successor,symmetry;exact en|
    apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact ed|apply eq_reflexivity]|exact codomain]. }
 pose proof (m _ price) as old; rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in old.
 assert (whole : derives J (stamp Q (rn f n) (rn f D) (pi A B) (rn f code) (rn f v))).
 { apply and_intro; [eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ old)];eqs|exact (and_right _ _ _ old)]. }
 pose (cost := ArithmeticRankStampGrade.product_bounds _ _ _ _ _ _ _ _ _ _ _ _ mQ (and_left _ _ _ children)
   (and_left _ _ _ grades) (and_right _ _ _ grades) whole).
 pose proof (m _ node) as moved; rewrite ArithmeticFusedSelectedTypedMark.row_ren in moved.
 assert (marked : derives J (signed Y (rn f Z) (rn f n) (rn f D) (lam A t) (pi A B) (rn f l))).
 { eapply ArithmeticFactTransport.transport; [|exact moved];eqs. }
 pose (read := ArithmeticFusedPathDeclarationNestedLambda.reading _ _ _ _ _ _ _ _ _ _ _ _ _ _ mQ
   ltac:(lift m table ArithmeticFusedSelectedTypedMarkTable.model_ren) marked grades).
 assert (ctx : derives J (Eq (xt (rn f D) A) (xt (s 18) A))) by (apply ArithmeticBinaryConstructors.binary_equal;[exact ed|apply eq_reflexivity]).
 pose (succn := successor _ _ _ en).
 eapply (abstraction J f A t B (s 3) (s 5) (s 9) (s 10) (s 6) (s 7) (s 8) (s 11) m).
 unfold functional; apply and_intro;[exact et|apply and_intro;[exact product|apply and_intro;[exact el|]]].
 apply and_intro;[exact grades|apply and_intro;[exact cost|apply and_intro]].
 - eapply ArithmeticFactTransport.transport; [|exact (and_right _ _ _ (and_right _ _ _ basic))]; repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
 - apply and_intro;[exact (and_right _ _ _ children)|apply and_intro].
   + eapply ArithmeticFactTransport.transport; [|exact (and_right _ _ _ kids)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
   + apply and_intro; [|exact read].
     eapply ArithmeticFactTransport.transport; [|exact (and_right _ _ _ (and_right _ _ _ cal))];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
Qed.
Local Abbreviation limits := ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation target := ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation point := ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation num := ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation models := ArithmeticTypedSourceTransfer.models.
Local Abbreviation label := ArithmeticFusedSelectedApplication.label.

Theorem at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
 table copy cutoff replacement mark uf ux bl br Y ca i cb j result
 (X := Settings (target F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (limits v) v r p q root s D C)
 (hit : derives G (point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X)) (chart0 : derives G (chart X table))
 (frame : ArithmeticFusedOccurrenceCopySpineFrame.frame G X table (Succ (s 0)) (s 1) copy cutoff replacement mark
              (app (var name) a) x T1 parent uf ux bl br)
 (index : derives G (num (obs X) name (s 2))) (my : derives G (models Y))
 (target0 : derives G (ranks0 Y (Succ (s 0)) (xt D A) B E ca i cb j))
 (priced : forall J f, mv G J f -> derives J (And (Eq (rn f (parent 3)) (rn f i)) (Eq (rn f (parent 5)) (rn f j))) ->
    derives J (rename_formula f result))
 (abstraction : forall J f o A0 t B0 c0 i0 b0 j0 g al bl0 height, mv G J f ->
   derives J (Eq (rn f (parent 10)) (label o)) ->
   derives J (orig (ren f X) (Succ (rn f (s 0))) (rn f (s 1)) (var (rn f name)) (rn f a)
      (pi (rn f (parent 0)) (rn f (parent 1))) o) ->
   derives J (functional (ren f X) (rn f table) (Succ (rn f (s 0))) (rn f (s 1)) (rn f a)
      (o 0) (o 12) (o 3) A0 t B0 c0 i0 b0 j0 g al bl0 height) -> derives J (rename_formula f result)) : derives G result.
Proof.
 destruct frame as [outer child _ _ _ _ _].
 eapply ArithmeticFusedSelectedTypedMarkView.application; [exact chart0|exact child|].
 intros J f o m tag inner _ arg.
 rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in inner.
 pose (Xj := ren f X); pose (n := Succ (rn f (s 0))); pose (D0 := rn f (s 1)).
 pose (mj := ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) : derives J (ready Xj)).
 pose (cfg := and_left _ _ _ mj).
 assert (normal : derives J (nf (obs Xj) n (rn f a))) by
   exact (and_right _ _ _ (ArithmeticFusedZeroHead.children _ (obs Xj) ArithmeticBinaryConstructors.AppNode n _ _ cfg
                     (and_left _ _ _ (and_left _ _ _ inner)))).
 assert (grade : derives J (ranks0 (obs Xj) n D0 (o 0) (o 1) (o 2) (o 3) (o 4) (o 5))) by get (and_left _ _ _ inner).
 eapply (operand J Xj (rn f table) n D0 (rn f a) (o 0) (o 12) (o 2) (o 3) (rename_formula f result)
    cfg ltac:(lift m chart0 ArithmeticFusedSelectedTypedMarkTable.model_ren) arg normal (and_left _ _ _ grade)).
 - intros K z more rigid; rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose (fz := fun k=>z(f k)); pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   pose (basis := ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ both held).
   rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in basis.
   pose proof (both _ shape) as shp; cbn [rename_formula] in shp; rewrite !ArithmeticBinaryConstructors.binary_rename in shp.
   pose proof (both _ target0) as tar; rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in tar.
   pose proof (both _ outer) as out; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
     ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in out.
   pose proof (more _ inner) as it; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
     ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ren_comp in it; repeat rewrite rename_term_comp in it.
   unfold nonlambda in rigid; rewrite rename_term_comp in rigid. unfold num in index.
   eapply (priced K fz both).
   eapply (ArithmeticFusedSelectedGuardedProduct.selected K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     basis ltac:(lift both hit ArithmeticFusedSymbolicOffsetEvidence.point_ren) shp
     ltac:(lift both mx ArithmeticSelectedStampLeaves.ready_ren) out it ltac:(lift both index fact_rename)
     (ArithmeticGuardedArgumentWorker.admissible _ _ _ rigid) ltac:(lift both my ArithmeticTypedSourceTransfer.models_rename) tar).
 - intros K z A0 t B0 c0 i0 b0 j0 g al bl0 height more form.
   rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose (fz := fun k=>z(f k)); pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   pose proof (more _ tag) as actual; cbn [rename_formula] in actual; rewrite ArithmeticFusedSelectedSpineSyntax.label_ren,rename_term_comp in actual.
   pose proof (more _ inner) as it; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
     ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ren_comp in it; repeat rewrite rename_term_comp in it.
   unfold Xj,n,D0 in form; rewrite ren_comp in form; cbn [rename_term] in form; repeat rewrite rename_term_comp in form.
   eapply (abstraction K fz (fun k=>rn z (o k)) A0 t B0 c0 i0 b0 j0 g al bl0 height both); [exact actual|exact it|exact form].
Qed.
End ArithmeticFusedSelectedProductFrame.
Print Assumptions ArithmeticFusedSelectedProductFrame.operand.
Print Assumptions ArithmeticFusedSelectedProductFrame.at_frame.
