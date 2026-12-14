(** Eliminate an original projected domain edge before offset replay. *)
From SubstitutionBinders Require Import Ops.
From LocalLookup Require PairedEdge ProjectionRows.
From TreePilot Require Complete Assemble Price.
From OriginalCutAllocation Require Price.
From OriginalContext Require Subtree.
From ContextRelabel Require Chart.
From PublicLookupStep Require OriginalEdge SignedLookup SuffixFrame.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticModelCarrier ArithmeticDomainSyntax
 ArithmeticAdditionCancellation ArithmeticSourcePremiseInduction ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticArgumentPruning ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr B R op xs:=(fact R(Succ B)op xs).
Local Abbreviation mem B M j:=(Projected.member M(Succ B)j).

Lemma with_tree G Q P M j Z
 (sm:derives G(model Q P(Succ Q))) (pt:derives G(Projected.model Q P M)) (edge:derives G(mem Q M j))
 (use:forall J f K N c, ArithmeticSourceModelWitnesses.extends G J f ->
    derives J(model(Complete.carrier(rn f Q)) K(Succ(Complete.carrier(rn f Q)))) ->
    derives J(Projected.model(Complete.carrier(rn f Q)) K N) ->
    derives J(rr (Complete.carrier(rn f Q)) K Tree[c;rn f j]) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(PairedEdge.tables G(Complete.carrier Q)). intros J f R T mv md tab.
 rewrite Complete.carrier_ren in md,tab.
 pose proof(mv _ sm)as m1. rewrite model_rename in m1.
 pose proof(mv _ pt)as p1. rewrite Complete.projected_ren in p1.
 pose proof(mv _ edge)as r1. rewrite Complete.member_ren in r1.
 eapply(Assemble.open_has _ _ _ _ _ _ _ (Complete.expand_table _ _ _ _ _ _ m1 p1 r1 md)).
 intros H k c mk _ tree. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use H (fun i=>k(f i)) (rn k R)(rn k T)c).
 - intros F p. pose proof(mk _ (mv _ p))as z. now rewrite ArithmeticDomainSyntax.rename_formula_comp in z.
 - pose proof(mk _ md)as z. rewrite model_rename in z. cbn [rename_term] in z.
   now rewrite !Complete.carrier_ren,!ArithmeticEquality.rename_term_comp in z.
 - pose proof(mk _ tab)as z. rewrite Complete.projected_ren,Complete.carrier_ren,ArithmeticEquality.rename_term_comp in z. exact z.
 - rewrite Complete.carrier_ren,!ArithmeticEquality.rename_term_comp in tree. exact tree.
Qed.

Lemma initial_carrier G v Q (small:derives G(Le Q(iterate 233 v))):
 derives G(Le(Complete.carrier Q)(iterate 281 v)).
Proof. change 281 with (TreePilot.Price.cost+233). rewrite iterate_add. apply TreePilot.Price.fits,small. Qed.

Local Ltac moved mv row :=
 let z:=fresh in pose proof(mv _ row)as z;
 rewrite ?model_rename,?Complete.projected_ren,?Complete.member_ren,?fact_rename,?SignedLookup.chart_ren,?Chart.cell_ren in z;
 cbn [map rename_term rename_formula SuffixFrame.total] in z;
 rewrite ?OriginalCutAllocation.Price.dest_ren,?Complete.carrier_ren,?Subtree.cj_ren,?ArithmeticTypedSourceTreeViews.tj_rename,
   ?ArithmeticTypedSourceApplicationRules.ej_rename,?ArithmeticArgumentPruning.unary_rename in z;exact z.

Theorem signed G Q P M W R T d D n A B g gv dn h L E X Y tab
 (sm:derives G(model Q P(Succ Q)))(pt:derives G(Projected.model Q P M))
 (dm:derives G(model W R(Succ W)))(dt:derives G(Projected.model W R T))
 (room:derives G(Le(OriginalCutAllocation.Price.destination(Complete.carrier Q))W))
 (depth:derives G(rr Q P Natural[d;n]))(ctx:derives G(rr Q P Context[n;D]))
 (sa:derives G(rr Q P Scope[n;A]))(sb:derives G(rr Q P Scope[n;B]))
 (grade:derives G(rr Q P Natural[g;gv]))(label:derives G(Le(tj d D A(U g))Q))
 (depth':derives G(rr Q P Natural[dn;SuffixFrame.total n h]))(ctx':derives G(rr Q P Context[SuffixFrame.total n h;E]))
 (wf:derives G(mem Q M(cj dn E)))(edge:derives G(mem Q M(ej d D A B(U g))))
 (geo:derives G(SignedLookup.chart W tab D A B))(cell:derives G(Chart.cell tab h L E h))
 (oldrow:derives G(rr W R Lookup[L;h;X]))(newrow:derives G(rr W R Lookup[E;h;Y])):
 derives G(mem W T(ej dn E X Y(U g))).
Proof.
 eapply(with_tree G Q P M _ _ sm pt edge). intros J f K N c mv md tab' tree.
 rewrite Complete.member_ren,ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in tree.
 pose proof(mv _ sm)as m1. rewrite model_rename in m1.
 pose proof(mv _ pt)as p1. rewrite Complete.projected_ren in p1.
 pose(inc:=ArithmeticAdditionCancellation.extend_right J (rn f Q) _ : derives J(Le(rn f Q)(Complete.carrier(rn f Q)))).
 eapply(OriginalEdge.signed J _ K N (rn f W)(rn f R)(rn f T)(rn f d)(rn f D)(rn f n)
   (rn f A)(rn f B)(rn f g)(rn f gv)(rn f dn)(rn f h)(rn f L)(rn f E)(rn f X)(rn f Y)(rn f tab)c md tab').
 all: first [exact tree|moved mv dm|moved mv dt|moved mv room|moved mv geo|moved mv cell|moved mv oldrow|moved mv newrow|
   (eapply transitive;[moved mv label|exact inc])|
   (eapply(ProjectionRows.transport _ _ _ _ _ _ _ _ m1 p1 md tab' inc);moved mv wf)|
   (eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc m1 md);
     first[moved mv depth|moved mv ctx|moved mv sa|moved mv sb|moved mv grade|moved mv depth'|moved mv ctx'])].
Qed.
Print Assumptions initial_carrier.
Print Assumptions signed.
