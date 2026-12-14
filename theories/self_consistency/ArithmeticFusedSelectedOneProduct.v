(** Both grades at the selected application for every operand of classifier
    grade at most one, including a lambda. The physical reads come from the
    original occurrence and its authenticated product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticFusedSelectedProductWitness ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn ArithmeticFusedSelectedResultCaptured
 ArithmeticFusedSelectedGuardedProduct ArithmeticFusedSelectedProductFrame ArithmeticFusedSelectedResultComponents
 ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationHead
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedOccurrenceCopySpineFrame
 ArithmeticFusedZeroSelection ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticSourceBinderOffsets
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticTypedSourcePackets ArithmeticFusedPathDeclarationSquareRows
 ArithmeticFusedPathDeclarationNeutralSquare ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedProgram
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticSelectedLambdaComparison.
Module ArithmeticFusedSelectedOneProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation one:=(Succ Zero).
Local Abbreviation obs0:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation stamp:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation tn:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation src:=ArithmeticFusedSelectedProductWitness.source.
Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room. Local Abbreviation foot:=ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation val:=ArithmeticTypedSourcePackets.nat_value.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Theorem at_call G X n D f a L H o U V Y ca i cb j l x h y
 (mx:derives G (ready X))(my:derives G(models Y))
 (inner:derives G(orig X n D f a (pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (low:derives G(Le (o 3)one))
 (prior:derives G(grades Y (Succ n)(xt D (o 0))U V ca i cb j))
 (caller:derives G(grades (obs0 X)n D L H l x h y)):derives G(And(Eq x i)(Eq y j)).
Proof.
 pose (Q:=obs0 X). pose (mq:=and_left _ _ _ mx). pose (source0:=and_left _ _ _ (and_right _ _ _ inner)).
 assert (tf:derives G(ty Q n D f (pi (o 0)(o 1)))) by get source0.
 assert (ta:derives G(ty Q n D a (o 0))) by get source0.
 assert (na:derives G(nf Q n a)) by exact (and_right _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f a mq (and_left _ _ _ (and_left _ _ _ inner)))).
 assert (pr:derives G(grades Q n D (o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by get (and_left _ _ _ inner).
 assert (sub:wit G Substitute [Zero;a;pi U V;o 6]).
 { exists (syntax_bound Q),(syntax_table Q);split;[exact (original_model _ _ mq)|].
   assert (step:derives G(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [Zero;a;o 1;o 6])) by get source0.
   eapply ArithmeticFactTransport.transport;[|exact step];eqs. }
 assert (reading:derives G(rd Q n (o 6)(o 7)(pi L H))) by get source0.
 pose (w:=ArithmeticFusedZeroSelection.sum [room Q;foot Q;foot Y]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w);intros J g R N T E m _ _ _ _ cfg.
 pose (M:=ArithmeticTypedModelSyntax.instance (rn g w)R N T E). pose (Q1:=rename_parameters g Q).
 pose (mq1:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 assert (qbound:derives G(Le (foot Q)w)) by (unfold w;ArithmeticFusedZeroSelection.pick).
 assert (ybound:derives G(Le (foot Y)w)) by (unfold w;ArithmeticFusedZeroSelection.pick).
 pose (iq:=ArithmeticGreedyClassifierGrades.inclusion J Q1 _ R N T E mq1 cfg
   (m _ qbound)).
 pose (iy:=ArithmeticRankStampVariableGrade.include_models J (rename_parameters g Y) _ R N T E
   ltac:(lift m my ArithmeticTypedSourceTransfer.models_rename) cfg
   (m _ ybound)).
 assert (fund:derives J(Le (room Q1)(rn g w))).
 { unfold Q1;rewrite <-ArithmeticFusedSymbolicDeclarationRead.room_ren;apply (m (Le (room Q)w));unfold w;ArithmeticFusedZeroSelection.pick. }
 pose (sb:=transitive _ _ _ _ fund (ArithmeticTypedModelSyntax.syntax_cover _ _)).
 pose (nb:=transitive _ _ _ _ fund (ArithmeticTypedModelSyntax.normal_cover _ _)).
 pose proof (m _ tf) as fn;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in fn.
 pose proof (m _ ta) as arg;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in arg.
 pose (nf0:=ArithmeticFusedMarkedCalleeHistory.classifier_normal _ _ _ _ _ _ _ mq1 cfg sb nb fn).
 pose (ann:=ArithmeticFusedMarkedCalleeHistory.classifier_normal _ _ _ _ _ _ _ mq1 cfg sb nb arg).
 pose (cod:=and_right _ _ _ (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.PiNode _ _ _ cfg nf0)).
 pose proof (m _ shape) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 assert (nc:derives J(nf M (Succ(rn g n))(pi(rn g U)(rn g V)))) by
   (eapply ArithmeticFactTransport.transport;[|exact cod];eqs).
 pose (kids:=ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.PiNode _ _ _ cfg nc).
 pose proof (m _ prior) as pp;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in pp.
 pose (pv:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ iy pp).
 pose (pa:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ iq ltac:(lift m pr ArithmeticRankedLookupInterfaces.grades_ren)).
 pose (raw:=wm _ _ _ _ _ m sub);cbn [map] in raw;rewrite ArithmeticBinaryConstructors.binary_rename in raw.
 pose proof (m _ reading) as r0;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r0.
 eapply (ArithmeticFusedSelectedProductWitness.at_read J M Q1 (rn g n)(rn g D)(rn g (o 0))(rn g a)(rn g (o 2))(rn g(o 3))
   (rn g U)(rn g V)(rn g ca)(rn g i)(rn g cb)(rn g j)(rn g L)(rn g H)(rn g l)(rn g x)(rn g h)(rn g y)(rn g(o 6))(rn g(o 7))
   cfg mq1 _ (m _ low) ltac:(lift m caller ArithmeticRankedLookupInterfaces.grades_ren) raw r0).
 Unshelve.
 unfold src,ArithmeticSourceBinderOffsets.input.
 apply and_intro;[apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]]|
   apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|apply and_intro]]].
 - exact (ArithmeticTypedSourceTransfer.auxiliary J Q1 M ArithmeticNormalizedProgram.Typing _ iq arg).
 - exact (ArithmeticTypedSourceTransfer.auxiliary J Q1 M ArithmeticNormalizedProgram.Normal [rn g n;rn g a] iq ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)).
 - get (and_left _ _ _ pa).
 - exact ann.
 - get (and_left _ _ _ pa).
 - get (and_left _ _ _ pv).
 - exact (and_left _ _ _ kids).
 - get (and_right _ _ _ pv).
 - exact (and_right _ _ _ kids).
 - get (and_left _ _ _ pv).
 - get (and_right _ _ _ pv).
Qed.
Theorem selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j
 (X := ArithmeticSelectedStampWitness.Settings (ArithmeticFusedSymbolicOffsetRoot.target F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (ArithmeticFusedPathDeclarationAllocation.wide v) v r p q root s D C)
 (point : derives G (ArithmeticFusedSymbolicOffsetEvidence.point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X))
 (outer : derives G (orig X (Succ (s 0)) (s 1) (binary TApp (unary TVar name) a) x T1 parent))
 (inner : derives G (orig X (Succ (s 0)) (s 1) (unary TVar name) a (pi (parent 0) (parent 1)) o))
 (index : derives G (val (obs0 X) name (s 2))) (low : derives G (Le (o 3) one))
 (my : derives G (models Y)) (target : derives G (grades Y (Succ (s 0)) (xt D A) B E ca i cb j)) :
 derives G (And (Eq (parent 3) i) (Eq (parent 5) j)).
Proof.
 assert (old : derives G (grades (obs0 X) (Succ (s 0)) (s 1)
   (parent 0) (parent 1) (parent 2) (parent 3) (parent 4) (parent 5))) by get (and_left _ _ _ outer).
 eapply (ArithmeticFusedSelectedResultCaptured.at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0
   name a (pi (parent 0) (parent 1)) o Y ca i cb j _ held point shape mx inner index my target).
 intros J f U V P c b m literal cfg components cost.
 pose (gd:=m _ low).
 pose proof (m _ inner) as it; rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
   ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in it.
 exact (at_call J (ArithmeticSelectedStampWitness.ren f X) (Succ (rn f (s 0))) (rn f (s 1))
   (unary TVar (rn f name)) (rn f a) (rn f (parent 0)) (rn f (parent 1)) (fun t=>rn f (o t)) U V P
   c (rn f i) b (rn f j) (rn f (parent 2)) (rn f (parent 3)) (rn f (parent 4)) (rn f (parent 5))
   ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) (ArithmeticTypedSourceTransfer.joint _ _ cfg)
   it literal gd components ltac:(lift m old ArithmeticRankedLookupInterfaces.grades_ren)).
Qed.
Theorem at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
 table copy cutoff replacement mark uf ux bl br Y ca i cb j result
 (X := ArithmeticSelectedStampWitness.Settings (ArithmeticFusedSymbolicOffsetRoot.target F T Z) PS R W M0)
 (held : ArithmeticFusedPathDeclarationHead.basis G Q F T Z (ArithmeticFusedPathDeclarationAllocation.wide v) v r p q root s D C)
 (hit : derives G (ArithmeticFusedSymbolicOffsetEvidence.point Q F r (s 0) (s 2) (s 1) D (s 3) V0))
 (shape : derives G (Eq V0 (pi A (pi B E))))
 (mx : derives G (ready X)) (chart0 : derives G (ArithmeticFusedSelectedTypedMarkTable.model X table))
 (frame : ArithmeticFusedOccurrenceCopySpineFrame.frame G X table (Succ (s 0)) (s 1) copy cutoff replacement mark
              (binary TApp (unary TVar name) a) x T1 parent uf ux bl br)
 (index : derives G (val (obs0 X) name (s 2))) (my : derives G (models Y))
 (target0 : derives G (grades Y (Succ (s 0)) (xt D A) B E ca i cb j))
 (priced : forall J f, mv G J f -> derives J (And (Eq (rn f (parent 3)) (rn f i)) (Eq (rn f (parent 5)) (rn f j))) ->
    derives J (rename_formula f result))
 (abstraction : forall J f o A0 t B0 c0 i0 b0 j0 g al bl0 height, mv G J f ->
   derives J (Eq (rn f (parent 10)) (ArithmeticFusedSelectedApplication.label o)) ->
   derives J (orig (ArithmeticSelectedStampWitness.ren f X) (Succ (rn f (s 0))) (rn f (s 1)) (unary TVar (rn f name)) (rn f a)
      (pi (rn f (parent 0)) (rn f (parent 1))) o) ->
   derives J (ArithmeticFusedSelectedProductFrame.functional (ArithmeticSelectedStampWitness.ren f X) (rn f table) (Succ (rn f (s 0))) (rn f (s 1)) (rn f a)
      (o 0) (o 12) (o 3) A0 t B0 c0 i0 b0 j0 g al bl0 height) -> derives J (Le (Succ one) (o 3)) -> derives J (rename_formula f result)) : derives G result.
Proof.
 pose (outer:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 eapply (ArithmeticFusedSelectedProductFrame.at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
    table copy cutoff replacement mark uf ux bl br Y ca i cb j result held hit shape mx chart0 frame index my target0 priced).
 intros J f o A0 t B0 c0 i0 b0 j0 g al bl0 height m tag inside mark0.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (o 3) one)| |].
 - match goal with |-derives (?H0::?K) _=>pose (m0:=fun Z0 (h0:derives G Z0)=>under J H0 _ (m _ h0));pose (K0:=H0::K) end.
   pose (basis:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 held).
   rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in basis.
   pose proof (m0 _ shape) as shp;cbn [rename_formula] in shp;rewrite !ArithmeticBinaryConstructors.binary_rename in shp.
   pose proof (m0 _ target0) as tar;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in tar.
   pose proof (m0 _ outer) as out;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
     ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in out.
   apply (priced K0 f m0).
   exact (selected K0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (fun t=>rn f (parent t)) o _ _ _ _ _ basis
     ltac:(lift m0 hit ArithmeticFusedSymbolicOffsetEvidence.point_ren) shp
     ltac:(lift m0 mx ArithmeticSelectedStampLeaves.ready_ren) out (under _ _ _ inside)
     ltac:(unfold val in index;lift m0 index fact_rename) (here _ _)
     ltac:(lift m0 my ArithmeticTypedSourceTransfer.models_rename) tar).
 - match goal with |-derives (?H0::?K) _=>pose (m0:=fun Z0 (h0:derives G Z0)=>under J H0 _ (m _ h0));pose (K0:=H0::K) end.
   exact (abstraction K0 f o A0 t B0 c0 i0 b0 j0 g al bl0 height m0 (under _ _ _ tag) (under _ _ _ inside) (under _ _ _ mark0) (here _ _)).
Qed.
End ArithmeticFusedSelectedOneProduct.
Print Assumptions ArithmeticFusedSelectedOneProduct.at_call.
Print Assumptions ArithmeticFusedSelectedOneProduct.selected.
Print Assumptions ArithmeticFusedSelectedOneProduct.at_frame.
