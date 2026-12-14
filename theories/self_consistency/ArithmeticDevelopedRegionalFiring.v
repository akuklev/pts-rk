(** Pay the two remaining copied-operator cases at the actual beta site.
    For a retained neutral, a further physical pass is admissible at the
    same bounded policy. The source reply still uses the original grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSelectedOperandLookup
 ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedPriceRegion ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyRequests ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySpineDemand ArithmeticDevelopedClassifierOperatorCap
 ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopyActiveLayer
 ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticDevelopedClassifierOperators
 ArithmeticDevelopedClassifierAddressed ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyRootedDeadline
 ArithmeticFusedOccurrenceCopyPositionStart ArithmeticFusedOccurrenceCopyPosition ArithmeticDevelopedQueryInclusion
 ArithmeticDevelopedPhysicalPrice ArithmeticDevelopedNextPassPrice ArithmeticDevelopedPathInvariant
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta
 ArithmeticDevelopedRegisteredPrices ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopySweep
 ArithmeticFusedOccurrenceCopySpineReturn ArithmeticDevelopedNormalReturn ArithmeticDevelopedRigidReturn
 ArithmeticUniformSweepWitness ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticRankedCompactRows
 ArithmeticUniformRankedNodes ArithmeticDevelopedObservedNode ArithmeticDevelopedReturnPrices
 ArithmeticDevelopedReturnCases ArithmeticDevelopedClassifierBinary ArithmeticDevelopedNormalClass ArithmeticFusedOccurrenceCopyDeadline
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFactTransport ElementaryArithmeticSyntax ElementaryArithmetic StructuralCodes EAProofTactics.
Module ArithmeticDevelopedRegionalFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectGet.
Local Abbreviation fs := (nat->term).
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation grant:=ArithmeticDevelopedFilteredDeadline.grant.
Local Abbreviation old:=(grant seed).
Definition region:=ArithmeticDevelopedPriceRegion.policy old.
Definition family:=grant region.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation key R:=(ArithmeticFusedOccurrenceCopyRequests.key (fixed R) true).
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation span:=ArithmeticDevelopedPriceRegion.safe.
Local Abbreviation rn:=rename_term.
Local Abbreviation eligible:=ArithmeticFusedOccurrenceCopySpineDemand.eligible.
Local Abbreviation win:=ArithmeticDevelopedClassifierOperatorCap.window.
Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyOperatorCases.fields.
Local Abbreviation location:=ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation addr:=ArithmeticFusedOccurrenceCopyRootedLayer.at_site.
Local Abbreviation captured:=ArithmeticDevelopedClassifierOperators.captured.
Local Abbreviation retained:=ArithmeticDevelopedClassifierOperators.retained.
Local Abbreviation source_free:=ArithmeticDevelopedClassifierAddressed.source_free.
Local Abbreviation surviving:=ArithmeticDevelopedClassifierAddressed.surviving.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation basis:=ArithmeticFusedOccurrenceCopyRootedDeadline.basis.
Local Abbreviation pos:=ArithmeticFusedOccurrenceCopyPositionStart.seed.
Local Abbreviation bank p Z:=(ArithmeticFusedOccurrenceCopyPosition.model(ArithmeticFusedOccurrenceCopyPosition.size(rank p))Z).
Lemma included:ArithmeticDevelopedQueryInclusion.included seed family.
Proof. intros G p n t l i j ask;apply ArithmeticDevelopedFilteredDeadline.included.
 apply(ArithmeticDevelopedPhysicalPrice.included old(ArithmeticDevelopedPriceRegion.region_credit old)).
 apply ArithmeticDevelopedFilteredDeadline.included;exact ask. Qed.
Definition payment p n t l i j:=Or(key old p n t l i j)
 (And(Not(head t))(And(And(Le n(rank p))(And(Le t(rank p))(Le l(rank p))))
 (ArithmeticDevelopedNextPassPrice.next region p(code n t l)i j))).
Lemma from_region G p n t l i j (fit:ArithmeticDevelopedPathInvariant.bounds G p n t l)
 (earned:derives G(key region p n t l i j)):derives G(payment p n t l i j).
Proof.
 eapply or_elim;[exact(ArithmeticDevelopedPhysicalPrice.classify old
    (ArithmeticDevelopedPriceRegion.region_credit old)G p n t l i j fit earned)|apply or_left,here|].
 destruct fit as [[bn bt] bl];apply or_right,and_intro;[eapply and_left;apply here|].
 apply and_intro;[apply and_intro;[apply under;exact bn|apply and_intro;apply under;assumption]|].
 apply ArithmeticDevelopedPriceRegion.unfold_at;eapply and_right;apply here.
Qed.
Theorem issue G p n t l i j (h:derives G(payment p n t l i j)):derives G(key family p n t l i j).
Proof.
 eapply(ArithmeticDevelopedQueryInclusion.lift region family (ArithmeticDevelopedFilteredDeadline.included region)).
 eapply or_elim;[exact h|eapply(ArithmeticDevelopedQueryInclusion.lift old region (ArithmeticDevelopedPhysicalPrice.included old(ArithmeticDevelopedPriceRegion.region_credit old)));apply here|].
 match goal with |-derives (?F::?K) _=>pose(d:=here K F)end.
 pose(b:=and_left _ _ _ (and_right _ _ _ d)).
 assert(rs:ArithmeticDevelopedPathInvariant.bounds _ p n t l)by(repeat split;first[exact(and_left _ _ _ b)|exact(and_left _ _ _ (and_right _ _ _ b))|exact(and_right _ _ _ (and_right _ _ _ b))]).
 exact(ArithmeticDevelopedPriceRegion.offer _ old p n t l i j rs(and_left _ _ _ d)
   (ArithmeticDevelopedPriceRegion.defer _ old p n t l i j rs(and_right _ _ _ (and_right _ _ _ d)))).
Qed.
Definition payments G p cb P s r Z basis := forall v z f x j i fl xl cap fg fh xg xh k y l g a,
 location G(fixed family) p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g ->
 derives G(addr Z p basis a k false v f x j i fl xl z) ->
 let w:=fields z k y l g f fl cap fg fh v in
 let before:=key family p(Succ(z 1))f fl xg j in
 let due:=And before (win(z 0)(z 6)xg j) in
 (derives G(Imp due (Imp(And (captured p cb w)(And (Not(eligible p(r 6)))(Not(source_free p s))))(payment p(s 1)(s 3)(s 5)xg j))) *
  derives G(Imp due (Imp(And (retained p w)(And (Not(And(eligible p f)(eligible p(r 6))))(Not(surviving p cb k f))))(payment p(z 1)(z 2)(z 4)xg j))))%type.

Lemma discharge G p cb P s r Z base (pay:payments G p cb P s r Z base):
 ArithmeticDevelopedClassifierAddressed.charges_for region G p cb P s r Z base.
Proof.
 intros v z f x j i fl xl cap fg fh xg xh k y l g a loc at0.
 destruct(pay v z f x j i fl xl cap fg fh xg xh k y l g a loc at0) as [pick keep].
 split;apply imp_intro,imp_intro,issue;eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact pick|apply under,here]|apply here|
 eapply imp_elim;[do 2 apply under;exact keep|apply under,here]|apply here].
Qed.
Definition requests G p L s r d C a := forall K f Z, mv G K f ->
 derives K(bank (ren f p) Z) -> derives K(pos(ren f p)(ren f s)(ren f r)(rn f a) Z) ->
 forall J u p' box' L' s' r' Z' base', mv K J u ->
 (forall i,p' i=rn u(ren f p i)) -> (forall i,box' i=rn u(tables(ren f p)(ren f s)(ren f r)(rn f d)(rn f C)i)) ->
 L'=rp u(rp f L) -> (forall i,s' i=rn u(ren f s i)) -> (forall i,r' i=rn u(ren f r i)) -> Z'=rn u Z ->
 (forall i,base' i=rn u(basis(ren f r)(rn f a)i)) -> payments J p' box' L' s' r' Z' base'.

Lemma addressed G p L s r d C a (pay:requests G p L s r d C a):ArithmeticDevelopedClassifierAddressed.requests_for region G p L s r d C a.
Proof. intros K f Z m table start J u p0 cb0 L0 s0 r0 Z0 b0 ext ep eb eL es er eZ eB;apply discharge.
 exact(pay K f Z m table start J u p0 cb0 L0 s0 r0 Z0 b0 ext ep eb eL es er eZ eB). Qed.
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q)Q).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Section Site.
Context {G P p q d v s r L C a h}
 (S:ArithmeticUniformSweepSite.site G(ArithmeticFusedOccurrenceCopyPolicy.observed(fixed family)P)p q d(Application v)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q v s r))
 (V:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed(fixed family)P)p d v s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p v s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h)).
Local Lemma filter_at R (reply:derives G(ArithmeticFusedOccurrenceCopyMotive.answers(fixed R)p(s 1)(app s)(label s)(r 9)a)):
 derives G(ArithmeticFusedOccurrenceCopyMotive.answers(fixed(grant R))p(s 1)(app s)(label s)(r 9)a).
Proof.
 pose(site:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(physical:=ArithmeticDevelopedRegisteredPrices.registered G family p q d v s r L C a h site E kids F cp N).
 pose(graph:=ArithmeticLiftedPassInvariant.graphs _ (ArithmeticFusedOccurrenceCopySweep.enrich(core(fixed family))) _ _ (ArithmeticUniformSweepSite.enabled site)).
 pose(parent:=ArithmeticUniformSweepSite.parent site).
 eapply ArithmeticFusedOccurrenceCopySpineReturn.response;[exact graph|exact physical|exact(and_left _ _ _ parent)|].
 eapply ArithmeticDevelopedNormalReturn.answers;[exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|exact graph|exact physical|exact parent|
 exact(ArithmeticDevelopedRigidReturn.not_lambda _ TApp _ _ ltac:(discriminate)(eq_reflexivity _ (app s)))|exact reply].
Qed.
Lemma from_tree (paid:derives G(ArithmeticFusedOccurrenceCopyTreeLive.good(fixed family)p(s 1)(r 9)a))
 (reply:derives G(ArithmeticFusedOccurrenceCopyMotive.answers(fixed seed)p(s 1)(app s)(label s)(r 9)a)):
 derives G(ArithmeticUniformSweepWitness.transition(core(fixed family))p(s 1)(app s)(label s)(s 10)Zero(r 9)a h).
Proof.
 pose(site:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(physical:=ArithmeticDevelopedRegisteredPrices.registered G family p q d v s r L C a h site E kids F cp N).
 pose(parent:=ArithmeticUniformSweepSite.parent site).
 pose(output:=and_left _ _ _ (and_left _ _ _ N)).
 eapply(ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree G(fixed family)p q d v s r L C a h site kids F cp N).
 - exact paid.
 - apply(filter_at region).
   pose(row:=fun k=>ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)_ _ _ _ _ _ k(and_left _ _ _ parent)).
   pose(out:=fun k=>ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)_ _ _ _ _ _ k output).
   pose(cells:=fun k=>nth k[s 1;app s;label s;s 1;r 9;a](s 1)).
   eapply(ArithmeticDevelopedPhysicalPrice.answer old(ArithmeticDevelopedPriceRegion.region_credit old)G p cells);[|apply and_intro;[exact physical|eapply ArithmeticDevelopedObservedNode.at_entry;exact output]|exact(filter_at seed reply)].
   intros k hk;do 7(destruct k as [|k];[first[exact(row 1)|exact(row 2)|exact(row 3)|exact(out 2)|exact(out 3)]|]);lia.
Qed.
Theorem at_firing (pay:requests G p L s r d C a)
 (reply:derives G(ArithmeticFusedOccurrenceCopyMotive.answers(fixed seed)p(s 1)(app s)(label s)(r 9)a)):
 derives G(ArithmeticUniformSweepWitness.transition(core(fixed family))p(s 1)(app s)(label s)(s 10)Zero(r 9)a h).
Proof. apply from_tree;[exact(ArithmeticDevelopedClassifierAddressed.result_tree_for region S E V F cp N(addressed G p L s r d C a pay))|exact reply]. Qed.
Theorem at_neutral (pay:requests G p L s r d C a)(flat:derives G(Not(head(r 9)))):
 derives G(ArithmeticUniformSweepWitness.transition(core(fixed family))p(s 1)(app s)(label s)(s 10)Zero(r 9)a h).
Proof. apply at_firing;[exact pay|].
 eapply ArithmeticDevelopedReturnPrices.returns;[exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
 exact(and_left _ _ _ N)|apply ArithmeticDevelopedReturnCases.nonlambda;exact flat].
Qed.

Local Abbreviation chosen:=(ArithmeticFusedOccurrenceCopyChoice.picked(tables p s r d C)Zero(r 3)).
Local Abbreviation normal:=(ArithmeticDevelopedNormalClass.normal(rank p)(p 4)(s 1)(r 9)a).
Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good(fixed family)p(s 1)(r 9)a).
Local Abbreviation replies:=(ArithmeticFusedOccurrenceCopyMotive.answers(fixed seed)p(s 1)(app s)(label s)(r 9)a).
Definition needs_tree:=And(Not chosen)(Not normal).
Definition needs_reply:=And(head(r 9))(Not(Eq(s 10)Zero)).

Lemma selected_tree (sel:derives G chosen):derives G good.
Proof.
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 eapply ArithmeticFusedOccurrenceCopyBetaEdge.selected_subtree;
   [exact kids|eapply and_left;exact copy|eapply and_right;exact copy|exact sel].
Qed.
Local Lemma zero_reply:derives G(Imp(Eq(s 10)Zero)replies).
Proof.
 apply imp_intro;eapply(ArithmeticDevelopedReturnPrices.returns _ _ _ d _ _ _ _ _ Zero h).
 - apply under;exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|apply under;do 2 eapply and_left;exact N];
      repeat first[split|exact tt|apply eq_reflexivity|apply here]|apply under;eapply and_right;eapply and_left;exact N].
 - apply ArithmeticDevelopedReturnCases.zero.
Qed.

(** The body can select any zero-grade argument even on a higher-grade
    sweep. The actual copied term and mark identify its output grade. *)
Theorem selected_zero_operand (sel:derives G chosen)(zero:derives G(Eq(s 7)Zero)):
 derives G(ArithmeticUniformSweepWitness.transition(core(fixed family))p(s 1)(app s)(label s)(s 10)Zero(r 9)a h).
Proof.
 apply from_tree;[exact(selected_tree sel)|].
 pose(copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ copy)(and_right _ _ _ copy)sel).
 pose(model:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 pose(arg:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ V)))).
 eapply imp_elim;[exact zero_reply|];eapply transitivity;[|exact zero].
 eapply(ArithmeticDevelopedClassifierOperatorCap.match_grade G (ArithmeticUniformRankedNodes.pars p)(ArithmeticUniformRankedNodes.pars p)
   d(s 1)d(s 1)(r 9)a(r 6)(r 7)(s 10)h(s 7)(r 8));
   [exact model|exact model|do 2 eapply and_left;exact N|exact arg|eapply and_left;exact same|eapply and_right;exact same].
Qed.

(** At a selected body the whole marked operand tree already belongs to the
    right child. A ranked normal output also supplies every descendant. *)
Lemma tree_on_miss (remaining:requests(needs_tree::G)p L s r d C a):derives G good.
Proof.
 pose(model:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 assert(hit:derives G(Imp chosen good)).
 { apply imp_intro;eapply ArithmeticFusedOccurrenceCopyBetaEdge.selected_subtree;
    [apply under;exact kids|apply under;eapply and_left;exact copy|apply under;eapply and_right;exact copy|apply here]. }
 assert(nf:derives G(Imp normal good)).
 { apply imp_intro;eapply ArithmeticDevelopedClassifierBinary.normal_tree_for;[apply under;exact model|apply here]. }
 assert(miss:derives G(Imp needs_tree good)).
 { apply imp_intro;pose(J:=needs_tree::G).
   assert(site0:ArithmeticUniformSweepSite.site J(ArithmeticFusedOccurrenceCopyPolicy.observed(fixed family)P)p q d(Application v)s(r 9)).
   { destruct S as [supply permission [left right] guards cap0 top prev scope obs];constructor;
      first[apply under;assumption|split;apply under;assumption]. }
   eapply(ArithmeticDevelopedClassifierAddressed.result_tree_for region site0 (under _ _ _ E)(under _ _ _ V)
     (ArithmeticFusedOccurrenceCopyDeadline.under_frame _ _ _ _ _ _ _ needs_tree F)(under _ _ _ cp)(under _ _ _ N)).
   exact(addressed _ _ _ _ _ _ _ _ remaining). }
 eapply or_elim;[apply classical with(A:=chosen)|eapply imp_elim;[apply under;exact hit|apply here]|].
 eapply or_elim;[apply classical with(A:=normal)|eapply imp_elim;[do 2 apply under;exact nf|apply here]|].
 eapply imp_elim;[do 2 apply under;exact miss|apply and_intro;[apply under,here|apply here]].
Qed.

(** Only a positive-grade lambda can ask for a formation comparison.
    The source and classifier callers share these two guarded purchases. *)
Theorem selective (remaining:requests(needs_tree::G)p L s r d C a)
 (positive:derives G(Imp needs_reply replies)):
 derives G(ArithmeticUniformSweepWitness.transition(core(fixed family))p(s 1)(app s)(label s)(s 10)Zero(r 9)a h).
Proof.
 apply from_tree;[exact(tree_on_miss remaining)|].
 pose(md:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose(row:=and_left _ _ _ N).
 assert(flat:derives G(Imp(Not(head(r 9)))replies)).
 { apply imp_intro;eapply ArithmeticDevelopedReturnPrices.returns;
    [apply under;exact md|apply under;exact row|apply ArithmeticDevelopedReturnCases.nonlambda,here]. }
 pose(zero:=zero_reply).
 eapply or_elim;[apply classical with(A:=head(r 9))| |eapply imp_elim;[apply under;exact flat|apply here]].
 eapply or_elim;[apply classical with(A:=Eq(s 10)Zero)|eapply imp_elim;[do 2 apply under;exact zero|apply here]|].
 eapply imp_elim;[do 2 apply under;exact positive|apply and_intro;[apply under,here|apply here]].
Qed.
End Site.
End ArithmeticDevelopedRegionalFiring.
Print Assumptions ArithmeticDevelopedRegionalFiring.included.
Print Assumptions ArithmeticDevelopedRegionalFiring.issue.
Print Assumptions ArithmeticDevelopedRegionalFiring.from_region.
Print Assumptions ArithmeticDevelopedRegionalFiring.at_firing.
Print Assumptions ArithmeticDevelopedRegionalFiring.at_neutral.
Print Assumptions ArithmeticDevelopedRegionalFiring.selective.
Print Assumptions ArithmeticDevelopedRegionalFiring.selected_zero_operand.
