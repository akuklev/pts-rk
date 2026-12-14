(** Allocate the offset tables from the original signed tree, then discharge
    the suffix frame internally and copy just the resulting signed judgment. *)
From SubstitutionBinders Require Import Ops.
From OriginalCutAllocation Require Root Price.
From OperandFrameWork Require Funding Fixed Tables.
From OperandOffset Require Requests.
From BlockRelay Require Bank.
From CutLocal Require World CutProjection.
From LocalLookup Require ProjectionRows LogWidth PublicWidth RuleWidth.
From ContextRelabel Require Chart.
From TreePilot Require Complete.
From OriginalContext Require Subtree.
From CutTransform Require Import LiveFrames.
From PublicLookupStep Require SuffixFrame SignedLookup.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticSourcePremiseInduction ArithmeticDomainSyntax
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning
 ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticReplacementCodeBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr B R op xs:=(fact R(Succ B)op xs).
Local Abbreviation mem B M j:=(Projected.member M(Succ B)j).

Lemma allocate G B R n d D A g c j Z
 (m:derives G(model B R(Succ B))) (sc:derives G(rr B R Scope[n;A]))
 (label:derives G(Le(tj d D A(U g))B)) (tree:derives G(rr B R Tree[c;j]))
 (use:forall J f e, ext G J f -> e 0=rn f B -> e 1=rn f R -> e 18=rn f n ->
   e 2=Price.destination(rn f B) -> derives J(World.ready e) ->
   derives J(Tables.rows(e 6)(Tables.aux e)) -> derives J(Requests.available Fixed.template e(rn f j)) ->
   derives J(rename_formula f Z)): derives G Z.
Proof.
 eapply (Root.allocate G B R n d D (U g) A _ m sc label).
 intros J f O X S0 C T W H P e mv w fits.
 eapply (Funding.unpack J e). intros K k t mk aux.
 pose(q:=Funding.place(acted k e)t). pose(fk:=fun i=>k(f i)).
 assert (move:ext G K fk).
 { intros F a. pose proof(mk _ (mv _ a))as z. rewrite ArithmeticDomainSyntax.rename_formula_comp in z. exact z. }
 assert (ww:derives K(World.ready q)).
 { pose proof(mk _ w)as z. rewrite World.ready_ren in z. exact z. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp. eapply(use K fk q move).
 - unfold q,e,fk;cbn [Funding.place acted Root.env nth];apply ArithmeticEquality.rename_term_comp.
 - unfold q,e,fk;cbn [Funding.place acted Root.env nth];apply ArithmeticEquality.rename_term_comp.
 - unfold q,e,fk;cbn [Funding.place acted Root.env nth];apply ArithmeticEquality.rename_term_comp.
 - change(rn k(Price.destination(rn f B))=Price.destination(rn fk B)).
   rewrite Price.dest_ren,ArithmeticEquality.rename_term_comp. reflexivity.
 - exact ww.
 - exact aux.
 - apply(Bank.signed_bank _ _ (rn fk c) _ ww).
   pose proof(move _ tree)as row. rewrite fact_rename in row.
   change(derives K(rr(rn k(rn f B))(rn k(rn f R))Tree[rn fk c;rn fk j])).
   rewrite !ArithmeticEquality.rename_term_comp. exact row.
Qed.

Lemma initial_price G v i B (small:derives G(Le B(iterate 281 v))):
 derives G(Le(Price.destination B)(LogWidth.wide(PublicWidth.base v)(Succ i))).
Proof.
 change(derives G(Le (iterate (135+115) B)(LogWidth.wide(PublicWidth.base v)(Succ i)))).
 eapply transitive;[exact(monotone 250 G _ _ small)|]. rewrite <-iterate_add.
 change(derives G(Le(PublicWidth.base v)(LogWidth.wide(PublicWidth.base v)(Succ i)))).
 eapply transitive;[apply PublicWidth.seed|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
Qed.

Lemma signed G Q P M W R T d D n A B g gv dn h L E X Y tab c
 (sm:derives G(model Q P(Succ Q)))(pt:derives G(Projected.model Q P M))
 (dm:derives G(model W R(Succ W)))(dt:derives G(Projected.model W R T))
 (room:derives G(Le(Price.destination Q)W))
 (depth:derives G(rr Q P Natural[d;n]))(ctx:derives G(rr Q P Context[n;D]))
 (sa:derives G(rr Q P Scope[n;A]))(sb:derives G(rr Q P Scope[n;B]))
 (grade:derives G(rr Q P Natural[g;gv]))(label:derives G(Le(tj d D A(U g))Q))
 (depth':derives G(rr Q P Natural[dn;SuffixFrame.total n h]))(ctx':derives G(rr Q P Context[SuffixFrame.total n h;E]))
 (wf:derives G(mem Q M(cj dn E)))(tree:derives G(rr Q P Tree[c;ej d D A B(U g)]))
 (geo:derives G(SignedLookup.chart W tab D A B))(cell:derives G(Chart.cell tab h L E h))
 (oldrow:derives G(rr W R Lookup[L;h;X]))(newrow:derives G(rr W R Lookup[E;h;Y])):
 derives G(mem W T(ej dn E X Y(U g))).
Proof.
 eapply(allocate G Q P n d D A g c _ _ sm sa label tree).
 intros J f e mv eqQ eqP eqN eqW w aux bank.
 rewrite Complete.member_ren,ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in bank.
 pose(sm':=SuffixFrame.old_model _ _ w).
 pose proof(mv _ pt)as pt'. rewrite Complete.projected_ren,<-eqQ,<-eqP in pt'.
 pose proof(mv _ wf)as wf'. rewrite Complete.member_ren,Subtree.cj_ren in wf'. cbn [rename_term] in wf'. rewrite <-eqQ in wf'.
 pose proof(mv _ dm)as dm'. rewrite model_rename in dm'.
 pose proof(mv _ dt)as dt'. rewrite Complete.projected_ren in dt'.
 pose proof(mv _ room)as high. cbn [rename_formula] in high. rewrite Price.dest_ren,<-eqW in high.
 assert (low:derives J(Le(e 0)(e 2))).
 { rewrite eqQ,eqW. change(derives J(Le(rn f Q)(iterate 250(rn f Q)))). apply increasing. }
 pose(md:=ltac:(slot 2 w):derives J(model(e 2)(e 3)(Succ(e 2)))).
 pose(tab':=ltac:(slot 3 w):derives J(Projected.model(e 2)(e 3)(e 4))).
 pose(formed:=ProjectionRows.transport _ _ _ _ _ _ _ _ sm' pt' md tab' low wf').
 eapply(ProjectionRows.transport _ _ _ _ _ _ _ _ md tab' dm' dt' high).
 eapply (SignedLookup.in_world J e (rn f W)(rn f R)(rn f d)(rn f D)(rn f A)(rn f B)(rn f g)(rn f gv)
  (rn f dn)(rn f h)(rn f L)(rn f E)(rn f X)(rn f Y)(rn f tab));try eassumption.
 all: let carry row := let z:=fresh in pose proof(mv _ row)as z;rewrite fact_rename in z;
   cbn [map rename_term SuffixFrame.total] in z;rewrite ?eqN,?eqQ,?eqP;exact z in
 first [carry depth|carry ctx|carry sa|carry sb|carry grade|carry depth'|carry ctx'|carry oldrow|carry newrow|
  (pose proof(mv _ geo)as z;rewrite SignedLookup.chart_ren in z;exact z)|
  (pose proof(mv _ cell)as z;rewrite Chart.cell_ren in z;exact z)|
  (rewrite eqQ; rewrite <-(ArithmeticArgumentPruning.unary_rename _ _ _);
   exact(mv _ (transitive _ _ _ _ (Ops.typed_last _ _ _ _ _)label)))].
Qed.
Print Assumptions initial_price.
Print Assumptions signed.
