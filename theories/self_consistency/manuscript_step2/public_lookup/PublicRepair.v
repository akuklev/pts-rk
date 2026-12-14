(** Signed transport of the affected variable, with both receipts returned at
    the original public deadline. All register bounds come from raw rows. *)
From SubstitutionBinders Require Import Ops.
From PublicLookupStep Require SignedLookup SuffixFrame OriginalEdge ProjectedEdge.
From BinderTransport Require PublicLookup.
From ContextRelabel Require Chart Hit.
From LocalLookup Require PublicWidth LogWidth RuleWidth ProjectionRows.
From OriginalCutAllocation Require Price.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticReplacementCodeBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rr B R op xs:=(fact R(Succ B)op xs).
Local Abbreviation mem B M j:=(Projected.member M(Succ B)j).
Local Abbreviation U:=(unary TSort).

Section Slot.
Context (G:list formula) (v i Q P M R T d D n A B g gv dn h L E X Y j tab:term).
Let b:=PublicWidth.base v.
Let W:=LogWidth.wide b(Succ i).
Let m:=SuffixFrame.total n h.
Context (sm:derives G(model Q P(Succ Q)))(pt:derives G(Projected.model Q P M))
 (dm:derives G(model W R(Succ W)))(dt:derives G(Projected.model W R T))
 (depth:derives G(rr Q P Natural[d;n]))(ctx:derives G(rr Q P Context[n;D]))
 (sa:derives G(rr Q P Scope[n;A]))(sb:derives G(rr Q P Scope[n;B]))
 (grade:derives G(rr Q P Natural[g;gv]))(label:derives G(Le(tj d D A(U g))Q))
 (depth':derives G(rr Q P Natural[dn;m]))(ctx':derives G(rr Q P Context[m;E]))
 (wf:derives G(mem Q M(cj dn E)))
 (geo:derives G(SignedLookup.chart W tab D A B))(cell:derives G(Chart.cell tab h L E h))
 (oldrow:derives G(rr W R Lookup[L;h;X]))(newrow:derives G(rr W R Lookup[E;h;Y]))
 (index:derives G(rr Q P Natural[j;h]))
 (sx:derives G(rr Q P Scope[m;X]))(sy:derives G(rr Q P Scope[m;Y])).

Let answer:=And(mem W T(ej dn E X Y(U g)))(mem W T(tj dn E(unary TVar j)X)).

Lemma close_priced
 (priceX:derives G(Le X(LogWidth.wide b i))) (priceY:derives G(Le Y(LogWidth.wide b i)))
 (scopeX:derives G(rr W R Scope[m;X])) (scopeY:derives G(rr W R Scope[m;Y]))
 (limit:derives G(Le Q(RuleWidth.budget b i))) (room:derives G(Le Q W))
 (signed:derives G(mem W T(ej dn E X Y(U g)))):derives G answer.
Proof.
 pose (bound:=fun op xs k (r:derives G(rr Q P op xs))=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ k r)).
 pose (height:=transitive _ _ _ _ (bound _ _ 1 index)limit).
 assert (current:derives G(Le Q(LogWidth.wide b i))) by (eapply transitive;[exact limit|apply(increasing 2)]).
 pose (fit:=fun op xs k (r:derives G(rr Q P op xs))=>Hit.spread G b i h _ (transitive _ _ _ _ (bound _ _ k r)current)).
 pose (lift:=fun op xs=>ArithmeticModelCarrier.original_fact G Q W P R op xs room sm dm).
 assert (strict:derives G(Le(Succ h)m)).
 { unfold m,SuffixFrame.total. eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
   apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left. }
 apply and_intro;[exact signed|].
 exact(PublicLookup.repair G b i h R (PublicWidth.clock_floor G v) height dm T dn E m j h X Y g gv dt
  (fit _ _ 0 depth')(fit _ _ 1 ctx')(fit _ _ 1 depth')(fit _ _ 0 index)(fit _ _ 1 index)
  (Hit.spread G b i h X priceX)(Hit.spread G b i h Y priceY)(fit _ _ 0 grade)(fit _ _ 1 grade)
  (lift _ _ depth')(lift _ _ ctx')(lift _ _ index) strict newrow scopeX scopeY(lift _ _ grade)
  (ProjectionRows.transport _ _ _ _ _ _ _ _ sm pt dm dt room wf)signed).
Qed.

Lemma close (limit:derives G(Le Q(RuleWidth.budget b i))) (room:derives G(Le Q W))
 (signed:derives G(mem W T(ej dn E X Y(U g)))):derives G answer.
Proof.
 pose (current:=transitive _ _ _ _ limit (increasing 2 G(RuleWidth.budget b i))).
 apply close_priced;try assumption.
 - exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 sx))current).
 - exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 sy))current).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room sm dm sx).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room sm dm sy).
Qed.

Lemma register_budget (small:derives G(Le Q(iterate 281 v))):derives G(Le Q(RuleWidth.budget b i)).
Proof. eapply transitive;[exact small|]. eapply transitive with(t:=b);[apply height_monotone;lia|apply ArithmeticReplacementCodeBudget.input_lower]. Qed.

Theorem physical_at c (limit:derives G(Le Q(RuleWidth.budget b i)))
 (room:derives G(Le(Price.destination Q)W)) (edge:derives G(rr Q P Tree[c;ej d D A B(U g)])):
 derives G answer.
Proof.
 eapply close;[exact limit|eapply transitive;[apply(increasing 250)|exact room]|].
 exact(OriginalEdge.signed G Q P M W R T d D n A B g gv dn h L E X Y tab c sm pt dm dt room
  depth ctx sa sb grade label depth' ctx' wf edge geo cell oldrow newrow).
Qed.

Theorem physical c (small:derives G(Le Q(iterate 281 v))) (edge:derives G(rr Q P Tree[c;ej d D A B(U g)])):
 derives G answer.
Proof. apply(physical_at c (register_budget small)(OriginalEdge.initial_price G v i Q small) edge). Qed.

Theorem projected_at (limit:derives G(Le Q(RuleWidth.budget b i)))
 (room:derives G(Le(Price.destination(Complete.carrier Q))W)) (edge:derives G(mem Q M(ej d D A B(U g)))):
 derives G answer.
Proof.
 eapply close;[exact limit| |].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[apply(increasing 250)|exact room].
 - exact(ProjectedEdge.signed G Q P M W R T d D n A B g gv dn h L E X Y tab sm pt dm dt room
    depth ctx sa sb grade label depth' ctx' wf edge geo cell oldrow newrow).
Qed.

Theorem projected (small:derives G(Le Q(iterate 233 v))) (edge:derives G(mem Q M(ej d D A B(U g)))):
 derives G answer.
Proof.
 apply projected_at;[apply register_budget;eapply transitive;[exact small|apply height_monotone;lia]|
  apply OriginalEdge.initial_price,ProjectedEdge.initial_carrier,small|exact edge].
Qed.
End Slot.
Print Assumptions physical_at.
Print Assumptions physical.
Print Assumptions projected_at.
Print Assumptions projected.
