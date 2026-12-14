(** Literal rule_variable in the old public slot. Its classifier X is fixed
    by the source clause. The new classifier is selected inside EA. *)
From SubstitutionBinders Require Import Ops.
Require ContextRelabel.Variable.
From ContextRelabel Require Chart.
From LocalLookup Require LogWidth RuleWidth PassOne PassCallee PublicWidth.
From PublicLookupStep Require PublicRepair OriginalEdge ProjectedEdge SignedLookup SuffixFrame LookupGuards Receipt.
From OriginalContext Require Subtree.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeCarrier ArithmeticModelCarrier
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr B R op xs:=(fact R(Succ B)op xs).
Local Abbreviation mem B M j:=(Projected.member M(Succ B)j).
Local Abbreviation U:=(unary TSort).
Local Abbreviation width v i:=(LogWidth.wide(PublicWidth.base v)i).

Lemma observed G v i Q P M R T d D n A B g gv dn h L E X Y j tab
 (W:=width v(Succ i))(m:=SuffixFrame.total n h)
 (small:derives G(Le Q(iterate 233 v)))
 (sm:derives G(model Q P(Succ Q)))(pt:derives G(Projected.model Q P M))
 (dm:derives G(model W R(Succ W)))(dt:derives G(Projected.model W R T))
 (dep:derives G(rr Q P Natural[d;n]))(ctx:derives G(rr Q P Context[n;D]))
 (sa:derives G(rr Q P Scope[n;A]))(sb:derives G(rr Q P Scope[n;B]))
 (grade:derives G(rr Q P Natural[g;gv]))(label:derives G(Le(tj d D A(U g))Q))
 (dep':derives G(rr Q P Natural[dn;m]))(ctx':derives G(rr Q P Context[m;E]))
 (wf:derives G(mem Q M(cj dn E)))(edge:derives G(mem Q M(ej d D A B(U g))))
 (geo:derives G(SignedLookup.chart W tab D A B))(cell:derives G(Chart.cell tab h L E h))
 (oldrow:derives G(rr W R Lookup[L;h;X]))(newrow:derives G(rr W R Lookup[E;h;Y]))
 (index:derives G(rr Q P Natural[j;h]))(px:derives G(Le X(width v i)))(py:derives G(Le Y(width v i)))
 (sx:derives G(rr W R Scope[m;X]))(sy:derives G(rr W R Scope[m;Y])):
 derives G(Receipt.result W R T dn E j h X g).
Proof.
 pose(cost:=OriginalEdge.initial_price G v i _ (ProjectedEdge.initial_carrier G v Q small)).
 pose(signed:=ProjectedEdge.signed G Q P M W R T d D n A B g gv dn h L E X Y tab sm pt dm dt cost
   dep ctx sa sb grade label dep' ctx' wf edge geo cell oldrow newrow).
 assert(cheap:derives G(Le Q(iterate 281 v)))by(eapply transitive;[exact small|apply height_monotone;lia]).
 pose(limit:=PublicRepair.register_budget G v i Q cheap).
 pose(room:=transitive _ _ _ _ (transitive _ _ _ _ small (height_monotone 233 531 ltac:(lia) G v))
    (PassOne.first G v(Succ i))).
 eapply(Receipt.pack _ _ _ _ _ _ _ _ _ Y _ newrow).
 eapply PublicRepair.close_priced with(Q:=Q)(P:=P)(M:=M)(n:=n)(gv:=gv);eassumption.
Qed.

Local Ltac moved mv row:=
 let z:=fresh in pose proof(mv _ row)as z;
 rewrite ?model_rename,?Complete.projected_ren,?Complete.member_ren,?fact_rename,?SignedLookup.chart_ren,?Chart.cell_ren in z;
 cbn [map rename_term rename_formula SuffixFrame.total] in z;
 rewrite ?Subtree.cj_ren,?ArithmeticTypedSourceTreeViews.tj_rename,?ArithmeticTypedSourceApplicationRules.ej_rename,
 ?ArithmeticArgumentPruning.unary_rename,?PassCallee.time_ren,?iterate_rename in z;exact z.

Theorem at_clause G v i Q P M S0 R T d D n A B g gv dn h L E X j tab r js
 (V:=width v i)(W:=width v(Succ i))(m:=SuffixFrame.total n h)
 (small:derives G(Le Q(iterate 233 v)))
 (sm:derives G(model Q P(Succ Q)))(pt:derives G(Projected.model Q P M))
 (before:derives G(model V S0(Succ V)))(dm:derives G(model W R(Succ W)))(dt:derives G(Projected.model W R T))
 (dep:derives G(rr Q P Natural[d;n]))(ctx:derives G(rr Q P Context[n;D]))
 (sa:derives G(rr Q P Scope[n;A]))(sb:derives G(rr Q P Scope[n;B]))
 (grade:derives G(rr Q P Natural[g;gv]))(label:derives G(Le(tj d D A(U g))Q))
 (dep':derives G(rr Q P Natural[dn;m]))(lc:derives G(rr Q P Context[m;L]))(ec:derives G(rr Q P Context[m;E]))
 (wf:derives G(mem Q M(cj dn E)))(edge:derives G(mem Q M(ej d D A B(U g))))
 (geo:derives G(SignedLookup.chart W tab D A B))(cell:derives G(Chart.cell tab h L E h))
 (index:derives G(rr Q P Natural[j;h]))(cl:derives G(ContextRelabel.Variable.clause V S0 r js dn L j X)):
 derives G(Receipt.result W R T dn E j h X g).
Proof.
 pose(qv:=transitive _ _ _ _ (transitive _ _ _ _ small (height_monotone 233 531 ltac:(lia) G v))(PassOne.first G v i)).
 pose(lift:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs qv sm before).
 pose(site:=ContextRelabel.Variable.fields _ _ _ _ _ _ _ _ _ _ _ before cl (lift _ _ dep')(lift _ _ index)).
 pose(hit:=and_right _ _ _ site). pose(later:=PassOne.later G(PublicWidth.base v)i).
 pose(oldrow:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ later before dm (and_left _ _ _ hit)).
 assert(cheap:derives G(Le Q(iterate 281 v)))by(eapply transitive;[exact small|apply height_monotone;lia]).
 pose(bill:=LookupGuards.work_price G v Q cheap).
 pose(price:=transitive _ _ _ _ (ArithmeticScopeCarrier.carrier_bound _ _ _ bill)(PassOne.first G v i)).
 eapply(LookupGuards.both G Q P V W R m h L E X _ sm dm (transitive _ _ _ _ bill(PassOne.first G v(Succ i)))
   price later lc ec (and_right _ _ _ hit)oldrow).
 intros J f Y mv px py sx sy newrow. unfold W,V,m in *. rewrite Receipt.result_ren,PassCallee.time_ren.
 rewrite PassCallee.time_ren in px,py,sx,sy,newrow.
 eapply(observed J (rn f v)(rn f i)(rn f Q)(rn f P)(rn f M)(rn f R)(rn f T)(rn f d)(rn f D)(rn f n)
  (rn f A)(rn f B)(rn f g)(rn f gv)(rn f dn)(rn f h)(rn f L)(rn f E)(rn f X)Y(rn f j)(rn f tab)).
 all:first[exact px|exact py|exact sx|exact sy|exact newrow|moved mv small|moved mv sm|moved mv pt|moved mv dm|
  moved mv dt|moved mv dep|moved mv ctx|moved mv sa|moved mv sb|moved mv grade|moved mv label|moved mv dep'|
  moved mv ec|moved mv wf|moved mv edge|moved mv geo|moved mv cell|moved mv oldrow|moved mv index].
Qed.
Print Assumptions at_clause.
