(** Two component substitutions and their normal readings at the actual
    application. A literal domain determines the other grade above one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticFusedSelectedResultProduct ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRead ArithmeticRigidReadback ArithmeticOperationLeaves
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedResultCaptured ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticRankStampGrade
 ArithmeticMaximumFunctionality ArithmeticRankedLookupInterfaces ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOccurrenceCopySpineFrame
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedResultComponents.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi := (binary TPi). Local Abbreviation xt := (binary GExtend).
Local Abbreviation app := (binary TApp). Local Abbreviation var := (unary TVar). Local Abbreviation srt := (unary TSort).
Local Abbreviation wit := ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation wm := ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation ready := ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ranks := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation models := ArithmeticTypedSourceTransfer.models.
Local Abbreviation maximum := ArithmeticMaximumFunctionality.view.
Local Abbreviation num := ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation point := ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation wide := ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation dst := ArithmeticFusedSymbolicOffsetRoot.target.
Local Ltac eqs := repeat first [split|exact tt|apply eq_reflexivity|assumption].

Theorem read_components G P n a U V raw script L H result
 (cfg : derives G (conditions P))
 (sub : wit G Substitute [Zero;a;pi U V;raw])
 (rd : derives G (read P n raw script (pi L H)))
 (use : forall J f raised left right dl dr, mv G J f ->
   wit J Shift [Zero;rn f a;raised] ->
   wit J Substitute [Zero;rn f a;rn f U;left] ->
   wit J Substitute [Succ Zero;raised;rn f V;right] ->
   derives J (read (rename_parameters f P) (rn f n) left dl (rn f L)) ->
   derives J (read (rename_parameters f P) (Succ (rn f n)) right dr (rn f H)) ->
   derives J (rename_formula f result)) : derives G result.
Proof.
 eapply (ArithmeticFusedSelectedResultProduct.product G Zero a U V raw _ sub).
 intros J f raised left right m shape sh sl sr.
 pose (Q := rename_parameters f P).
 pose proof (m _ rd) as r; rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r.
 assert (run : derives J (read Q (rn f n) (pi left right) (rn f script) (pi (rn f L) (rn f H)))).
 { eapply ArithmeticFactTransport.transport; [|exact r]; eqs. }
 eapply (ArithmeticCapturedBinderRead.product J Q (rn f n) left right (rn f script)
           (pi (rn f L) (rn f H)) _ ltac:(lift m cfg conditions_rename) run).
 intros K g dl dr A B more ends _ left_read right_read.
 rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in ends.
 pose (first := symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ends)).
 pose (second := symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ends)).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (shifted := wm _ _ _ _ _ more sh); pose (domain := wm _ _ _ _ _ more sl); pose (body := wm _ _ _ _ _ more sr).
 cbn [map rename_term] in shifted,domain,body; repeat rewrite rename_term_comp in shifted; repeat rewrite rename_term_comp in domain; repeat rewrite rename_term_comp in body.
 unfold Q in left_read,right_read; rewrite ArithmeticCapturedBetaEndpoint.model_comp in left_read,right_read.
 rewrite !rename_term_comp in left_read,right_read.
 eapply (use K _ (rn g raised) (rn g left) (rn g right) dl dr
   (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more) shifted domain body);
   eapply ArithmeticFactTransport.transport; [|exact left_read| |exact right_read]; eqs.
Qed.

Lemma above_one G i j v (M : derives G (maximum (Succ i) j v)) (domain : derives G (Eq i Zero))
 (high : derives G (Le (Succ (Succ Zero)) v)) : derives G (Eq v j).
Proof.
 eapply or_elim; [exact (and_right _ _ _ (and_right _ _ _ M))| |apply here].
 apply false_elim; eapply imp_elim; [apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply right_equality; [|apply under;exact high].
 eapply transitivity; [apply here|apply successor,under;exact domain].
Qed.

Lemma application_read G X n D f a L H o U V result (mx : derives G (ready X))
 (origin : derives G (orig X n D f a (pi L H) o))
 (source : derives G (Eq (o 1) (pi U V)))
 (use : forall J g raised left right dl dr, mv G J g ->
   wit J Shift [Zero;rn g a;raised] ->
   wit J Substitute [Zero;rn g a;rn g U;left] ->
   wit J Substitute [Succ Zero;raised;rn g V;right] ->
   derives J (read (rename_parameters g (obs X)) (rn g n) left dl (rn g L)) ->
   derives J (read (rename_parameters g (obs X)) (Succ (rn g n)) right dr (rn g H)) ->
   derives J (rename_formula g result)) : derives G result.
Proof.
 pose (src := and_left _ _ _ (and_right _ _ _ origin)).
 pose (P := obs X); pose (cfg := and_left _ _ _ mx).
 eapply (read_components G P n a U V (o 6) (o 7) L H result cfg); [|get src|exact use].
 exists (syntax_bound P),(syntax_table P); split; [exact (original_model _ _ cfg)|].
 assert (sub : derives G (fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;a;o 1;o 6])) by get src.
 eapply ArithmeticFactTransport.transport; [|exact sub]; eqs.
Qed.

Lemma domain_read G X n D f a L H o level V (mx : derives G (ready X))
 (origin : derives G (orig X n D f a (pi L H) o))
 (source : derives G (Eq (o 1) (pi (srt level) V))) : derives G (Eq L (srt level)).
Proof.
 eapply (application_read G X n D f a L H o (srt level) V _ mx origin source).
 intros J g raised left right dl dr m _ [W [R [mr sub]]] _ run _.
 rewrite ArithmeticArgumentPruning.unary_rename in sub.
 pose (same := ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ mr sub).
 pose (Q := rename_parameters g (obs X)).
 assert (rd : derives J (read Q (rn g n) (srt (rn g level)) dl (rn g L))).
 { eapply ArithmeticFactTransport.transport; [|exact run]; eqs. }
 pose proof (m _ (and_left _ _ _ mx)) as cfg; rewrite conditions_rename in cfg.
 cbn [rename_formula]; rewrite ArithmeticArgumentPruning.unary_rename.
 apply symmetry; exact (ArithmeticRigidReadback.leaf J false _ _ _ _ _ _ _ _ _ (normal_model _ _ cfg) rd).
Qed.

Theorem source_sort_domain G Q F T Z v r p q root s D C V0 A B E PS R W M0
 name a x T1 parent o level body Y ca i cb j (X := Settings (dst F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (wide v) v r p q root s D C)
 (hit : derives G (point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X))
 (outer : derives G (orig X (Succ (s 0)) (s 1) (app (var name) a) x T1 parent))
 (inner : derives G (orig X (Succ (s 0)) (s 1) (var name) a (pi (parent 0) (parent 1)) o))
 (selected : derives G (num (obs X) name (s 2)))
 (source : derives G (Eq (o 1) (pi (srt level) body)))
 (my : derives G (models Y))
 (target : derives G (ranks Y (Succ (s 0)) (xt D A) B E ca i cb j)) :
 derives G (And (Eq (parent 3) i) (Imp (Le (Succ (Succ Zero)) (o 5)) (Eq (parent 5) j))).
Proof.
 pose (cfg := and_left _ _ _ mx).
 pose (shape0 := domain_read _ _ _ _ _ _ _ _ _ _ _ mx inner source).
 assert (old : derives G (ranks (obs X) (Succ (s 0)) (s 1) (parent 0) (parent 1)
       (parent 2) (parent 3) (parent 4) (parent 5))) by get (and_left _ _ _ outer).
 pose (zero0 := ArithmeticFusedSelectedResultCaptured.sort_grade _ _ _ _ _ _ _ _
   (ArithmeticTypedSourceTransfer.joint _ _ cfg) (and_left _ _ _ old) shape0).
 pose (src := and_left _ _ _ (and_right _ _ _ inner)).
 assert (cost : derives G (maximum (Succ (parent 3)) (parent 5) (o 5))).
 { eapply ArithmeticRankStampGrade.product_value; [exact cfg|get src|exact (and_left _ _ _ old)|
     exact (and_right _ _ _ old)|apply and_intro;get src]. }
 eapply (ArithmeticFusedSelectedResultCaptured.at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0
   name a (pi (parent 0) (parent 1)) o Y ca i cb j _ held hit shape mx inner selected my target).
 intros J f U V K c b m recognized mk pair total.
 pose proof (m _ source) as literal; cbn [rename_formula] in literal.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in literal.
 pose (domain := ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _
              (transitivity _ _ _ _ (symmetry _ _ _ recognized) literal)).
 pose (zero1 := ArithmeticFusedSelectedResultCaptured.sort_grade _ _ _ _ _ _ _ _
              (ArithmeticTypedSourceTransfer.joint _ _ mk) (and_left _ _ _ pair) domain).
 cbn [rename_formula]; apply and_intro.
 - eapply transitivity; [exact (m _ zero0)|apply symmetry;exact zero1].
 - apply imp_intro.
   pose proof (m _ cost) as first; rewrite ArithmeticMaximumFunctionality.view_rename in first.
   eapply transitivity; [apply symmetry;eapply above_one;[apply under;exact first|apply under;exact (m _ zero0)|apply here]|
                            eapply above_one;[apply under;exact total|apply under;exact zero1|apply here]].
Qed.
(** Follow the left child issued by the enclosing spine frame. The component
    prices come from the physical classifier and both right-hand readings use
    the substitution recorded at this particular inner application. *)
Theorem at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0
 name a x T1 parent table copy cutoff replacement mark uf ux bl br Y ca i cb j result
 (X := Settings (dst F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (wide v) v r p q root s D C)
 (hit : derives G (point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X)) (chart : derives G (ArithmeticFusedSelectedTypedMarkTable.model X table))
 (frame : ArithmeticFusedOccurrenceCopySpineFrame.frame G X table (Succ (s 0)) (s 1) copy cutoff replacement mark
              (app (var name) a) x T1 parent uf ux bl br)
 (selected : derives G (num (obs X) name (s 2)))
 (my : derives G (models Y)) (target : derives G (ranks Y (Succ (s 0)) (xt D A) B E ca i cb j))
 (use : forall J f o U V P c b raised left right dl dr, mv G J f ->
   derives J (Eq (rn f (parent 10)) (ArithmeticFusedSelectedApplication.label o)) ->
   derives J (orig (ren f X) (Succ (rn f (s 0))) (rn f (s 1)) (var (rn f name))
                   (rn f a) (pi (rn f (parent 0)) (rn f (parent 1))) o) ->
   derives J (Eq (o 1) (pi U V)) -> derives J (conditions P) ->
   derives J (ranks P (Succ (Succ (rn f (s 0)))) (xt (rn f (s 1)) (o 0)) U V c (rn f i) b (rn f j)) ->
   wit J Shift [Zero;rn f a;raised] -> wit J Substitute [Zero;rn f a;U;left] ->
   wit J Substitute [Succ Zero;raised;V;right] ->
   derives J (read (rename_parameters f (obs X)) (Succ (rn f (s 0))) left dl (rn f (parent 0))) ->
   derives J (read (rename_parameters f (obs X)) (Succ (Succ (rn f (s 0)))) right dr (rn f (parent 1))) ->
   derives J (rename_formula f result)) : derives G result.
Proof.
 destruct frame as [outer child _ _ _ _ _].
 eapply ArithmeticFusedSelectedTypedMarkView.application; [exact chart|exact child|].
 intros J f o m tag inner _ _.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in inner.
 pose (basis := ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m held).
 rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in basis.
 pose proof (m _ shape) as nested; cbn [rename_formula] in nested; rewrite !ArithmeticBinaryConstructors.binary_rename in nested.
 pose proof (m _ target) as prices; rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in prices.
 pose proof (m _ mx) as ok; rewrite ArithmeticSelectedStampLeaves.ready_ren in ok.
 unfold num in selected.
 eapply (ArithmeticFusedSelectedResultCaptured.at_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   basis ltac:(lift m hit ArithmeticFusedSymbolicOffsetEvidence.point_ren) nested ok inner ltac:(lift m selected fact_rename)
   ltac:(lift m my ArithmeticTypedSourceTransfer.models_rename) prices).
 intros K g U V P c b more literal cfg pair _.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg := fun l => g (f l)); pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof (more _ inner) as current; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,ren_comp in current.
 repeat rewrite rename_term_comp in current.
 pose (og := fun l => rn g (o l)).
 eapply (application_read K (ren fg X) (Succ (rn fg (s 0))) (rn fg (s 1)) (var (rn fg name)) (rn fg a)
   (rn fg (parent 0)) (rn fg (parent 1)) og U V _ ltac:(lift both mx ArithmeticSelectedStampLeaves.ready_ren) current literal).
 intros L h raised left right dl dr last sh sl sr rl rr.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (all0 := ArithmeticSourceStageSelection.compose _ _ _ _ _ both last).
 pose (fgh := fun l => h (fg l)); pose (gh := fun l => h (g l)).
 pose proof (last _ current) as final; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ren_comp in final.
 repeat rewrite rename_term_comp in final.
 pose proof (last _ literal) as product; cbn [rename_formula] in product; rewrite ArithmeticBinaryConstructors.binary_rename in product.
 pose proof (last _ pair) as formed; rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in formed.
 unfold ArithmeticParallelPassObservation.ren in formed; cbn [rename_term] in formed; repeat rewrite rename_term_comp in formed.
 pose proof (more _ tag) as mark0; cbn [rename_formula] in mark0; rewrite ArithmeticFusedSelectedSpineSyntax.label_ren in mark0.
 pose proof (last _ mark0) as mark1; cbn [rename_formula] in mark1; rewrite ArithmeticFusedSelectedSpineSyntax.label_ren in mark1.
 repeat rewrite rename_term_comp in mark1.
 cbn [rename_term] in rl,rr; repeat rewrite rename_term_comp in rl; repeat rewrite rename_term_comp in rr.
 rewrite rename_term_comp in sh,sl.
 change (derives L (read (rename_parameters h (rename_parameters fg (obs X))) (Succ (rn fgh (s 0))) left dl (rn fgh (parent 0)))) in rl.
 change (derives L (read (rename_parameters h (rename_parameters fg (obs X))) (Succ (Succ (rn fgh (s 0)))) right dr (rn fgh (parent 1)))) in rr.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in rl,rr.
 eapply (use L fgh (fun t => rn h (og t)) (rn h U) (rn h V) (rename_parameters h P) (rn h c) (rn h b)
    raised left right dl dr all0); [exact mark1|exact final|exact product|lift last cfg conditions_rename|
    unfold og; cbn beta; rewrite (rename_term_comp (o 0) h g); exact formed|exact sh|exact sl|exact sr|exact rl|exact rr].
Qed.
End ArithmeticFusedSelectedResultComponents.
Print Assumptions ArithmeticFusedSelectedResultComponents.application_read.
Print Assumptions ArithmeticFusedSelectedResultComponents.source_sort_domain.
Print Assumptions ArithmeticFusedSelectedResultComponents.at_frame.
