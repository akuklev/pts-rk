(** The principal lambda comparison uses the two original annotations and
    the two original body typings. The shifted classifier may be any output
    of the physical Shift row for the original dependent product. *)
From Stdlib Require Import List Lia.
From ManuscriptAssignmentWeakening Require ShiftNodes.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows PhysicalPremise ProductSites StagePrices ProductStep
 ReflexiveStep PriorOccurrence.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticShiftFunctionality ArithmeticTreeCodes
 ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sh:=ShiftNodes.shift.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation packet:=OccurrenceRows.packet.
Local Abbreviation lc:=SubjectTags.lambda_case.
Definition header (a:nat->term):=tj(a 1)(a 2)(lam(a 3)(a 5))(pi(a 3)(a 4)).
Definition result e z n X (b:nat->term):=packet e(it 16384 z)(Succ n)X(pi(b 3)(b 4)).

Theorem classifier G e z n k A B t A' B' t' X
 (sites:=Occurrence.sites e)(raw:derives G(model(e 0)(e 1)(Succ(e 0))))
 (ready:derives G(ProductSites.ready sites))(rw:derives G(Le(sites 2)z))
 (rc:derives G(Le(sites 3)z))(sw:derives G(Le(sites 4)z))
 (subject:derives G(sh(e 0)(e 1)k(lam A t)(lam A' t')))
 (class:derives G(sh(e 0)(e 1)k(pi A B)X))
 (body:forall J f v,mv G J f ->
   derives J(sh(rn f(e 0))(rn f(e 1))(Succ(rn f k))(rn f t)(rn f t')) ->
   derives J(sh(rn f(e 0))(rn f(e 1))(Succ(rn f k))(rn f B)v) ->
   derives J(packet(act f e)(rn f z)(Succ(Succ(rn f n)))v(rn f B'))):
 derives G(packet e(it 16384 z)(Succ n)X(pi A' B')).
Proof.
 pose(children:=ShiftNodes.named G LamNode _ _ k A t A' t' raw subject).
 pose(d:=and_left _ _ _ children). pose(b:=and_right _ _ _ children).
 eapply(ShiftNodes.split G PiNode _ _ _ _ _ _ _ raw class);intros J f A1 B1 m eqn dom cod.
 rewrite PhysicalPremise.packet_ren,ArithmeticTermTowerBounds.iterate_rename,binary_rename.
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ d)as D;pose proof(m _ b)as T;rewrite ShiftNodes.ren in D,T.
 pose(same:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ old dom D).
 pose(family:=body J f B1 m T cod). pose proof(m _ ready)as F;rewrite ProductSites.ready_ren in F.
 pose(z':=rn f z). pose(n':=Succ(rn f n)). pose(env:=act f e).
 change(derives J(ProductSites.ready(Occurrence.sites env)))in F.
 pose(unit:=ReflexiveStep.reflexive J (Occurrence.sites env) z' n' A1(and_left _ _ _ F)(m _ rw)(m _ rc)(m _ sw)).
 pose(width:=ArithmeticTermTowerBounds.increasing StagePrices.storage J z').
 pose(domain:=OccurrenceRows.endpoints J env(it StagePrices.storage z')n' A1 A1 n' A1(rn f A')
   (eq_reflexivity _ _)(eq_reflexivity _ _)same unit).
 pose(joined:=ProductStep.product J (Occurrence.sites env)(it StagePrices.storage z')n' A1 B1 (rn f A')(rn f B')
    F(transitive _ _ _ _(m _ rw)width)domain(PriorOccurrence.widen _ _ _ _ _ _ _ family width)).
 pose(reindexed:=OccurrenceRows.endpoints J env _ n' _ _ n' _ _ (eq_reflexivity _ _)(symmetry _ _ _ eqn)(eq_reflexivity _ _)joined).
 eapply PriorOccurrence.widen;[exact reindexed|rewrite <- ArithmeticTermTowerBounds.iterate_add;
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
Qed.

Theorem physical G e H W R a b z n k X (sites:=Occurrence.sites e)
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(dst:derives G(model W R(Succ W)))
 (space:derives G(Le(Workspace.price(Storage.ceiling(e 0)))W))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))H))
 (ltree:derives G(row(e 0)(e 1)Tree[SubjectTags.node lc a;header a]))
 (rtree:derives G(row(e 0)(e 1)Tree[SubjectTags.node lc b;header b]))
 (lprev:RuleStorage.previous G(e 0)H lc a)(rprev:RuleStorage.previous G(e 0)H lc b)
 (ready:derives G(ProductSites.ready sites))(rw:derives G(Le(sites 2)z))
 (rc:derives G(Le(sites 3)z))(sw:derives G(Le(sites 4)z))
 (subject:derives G(sh(e 0)(e 1)k(lam(a 3)(a 5))(lam(b 3)(b 5))))
 (class:derives G(sh(e 0)(e 1)k(pi(a 3)(a 4))X))
 (domain_tag:derives G(sh W R k(a 11)(b 11)))
 (body_tag:derives G(sh W R(Succ k)(a 13)(b 13)))
 (body:forall J f v,mv G J f ->
   derives J(sh(rn f(e 0))(rn f(e 1))(Succ(rn f k))(rn f(a 5))(rn f(b 5))) ->
   derives J(sh(rn f(e 0))(rn f(e 1))(Succ(rn f k))(rn f(a 4))v) ->
   derives J(packet(act f e)(rn f z)(Succ(Succ(rn f n)))v(rn f(b 4)))):
 derives G(And(SubjectTags.row(Storage.ceiling(e 0))H(SubjectTags.node lc a)(SubjectTags.data lc a)(SubjectTags.marks lc a))
 (And(SubjectTags.row(Storage.ceiling(e 0))H(SubjectTags.node lc b)(SubjectTags.data lc b)(SubjectTags.marks lc b))
 (And(sh W R k(SubjectTags.data lc a)(SubjectTags.data lc b))(result e z n X b)))).
Proof.
 pose(L:=RuleStorage.seal _ _ _ lc a tagger(Payment.within _ _ _ _ _ 0 ltree)lprev).
 pose(T:=RuleStorage.seal _ _ _ lc b tagger(Payment.within _ _ _ _ _ 0 rtree)rprev).
 pose(l:=RuleStorage.present _ _ _ _ _ _ L). pose(r:=RuleStorage.present _ _ _ _ _ _ T).
 apply and_intro;[exact l|apply and_intro;[exact r|apply and_intro]].
 - apply(ArithmeticShiftConstructors.node _ LamNode W R k _ _ _ _ dst domain_tag body_tag).
   exact(ShiftNodes.address _ _ _ _ _ _ (transitive _ _ _ _(Payment.within _ _ _ _ _ 0 subject)(RuleStorage.carrier _ _))
      (Payment.within _ _ _ _ _ 1 l)(Payment.within _ _ _ _ _ 1 r)space).
 - exact(classifier G e z n k _ _ _ _ _ _ _ raw ready rw rc sw subject class body).
Qed.
Print Assumptions physical.
