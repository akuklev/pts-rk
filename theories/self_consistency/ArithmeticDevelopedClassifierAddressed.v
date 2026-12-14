(** Transport the exact two operator prices through one addressed copy.
    Grade tests here use the rows already stored at this application. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticTreeCodes
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetShiftEnvelopes
 ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampViews
 ArithmeticFusedOccurrenceCopyOperatorView ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopySpineDemand
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopyActiveGrades
 ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests
 ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedNormalDemand ArithmeticFusedSelectedOperandLookup
 ArithmeticDevelopedClassifierOperatorCap ArithmeticDevelopedClassifierOperators ArithmeticDevelopedClassifierRoot
 ArithmeticDevelopedClassifierBinary ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup ArithmeticFusedOccurrenceCopyRootedDeadline
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionStart ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticFusedOccurrenceCopyResidual ArithmeticUniformContractumSupply ArithmeticUniformSweepSite
 ArithmeticUniformSweepWitness ArithmeticUniformSweepProvenance ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyActiveDeadline
 ArithmeticDevelopedReturnPrices ArithmeticDevelopedReturnCases ArithmeticDevelopedRigidReturn ArithmeticOccurrenceRouteAlternatives
 ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopySweep ArithmeticDevelopedRegisteredPrices
 ArithmeticFusedOccurrenceCopySpineReturn ArithmeticDevelopedNormalReturn ArithmeticFusedOccurrenceCopyRigid
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedOccurrenceCopySpinePrefix
 ArithmeticOccurrenceVariableAction ArithmeticRankedOccurrenceInduction ArithmeticDevelopedNormalClass ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticTreeDeductions ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFactTransport ArithmeticBinaryConstructors.
Module ArithmeticDevelopedClassifierAddressed.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectGet.
Local Abbreviation fs := (nat->term).
Local Abbreviation head := ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation win := ArithmeticDevelopedClassifierOperatorCap.window.
Local Abbreviation inert := ArithmeticFusedOccurrenceCopySpineDemand.eligible.
Local Abbreviation frame := ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cm := ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation location := ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation addr := ArithmeticFusedOccurrenceCopyRootedLayer.at_site.
Local Abbreviation fields := ArithmeticFusedOccurrenceCopyOperatorCases.fields.
Local Abbreviation captured := ArithmeticDevelopedClassifierOperators.captured.
Local Abbreviation retained := ArithmeticDevelopedClassifierOperators.retained.
Local Abbreviation cell := ArithmeticFusedOccurrenceCopyOperatorView.cell.
Local Abbreviation subcell := ArithmeticFusedOccurrenceCopyOperatorCases.under_context.

Local Abbreviation carrier := ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Local Abbreviation normal p n t l := (ArithmeticDevelopedNormalClass.normal (ArithmeticUniformStampObservers.rank_size p) (p 4) n t l).
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn := rename_term.
Local Abbreviation rp := ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation cb := ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation rank := ArithmeticUniformStampObservers.rank_size.
Local Abbreviation basis := ArithmeticFusedOccurrenceCopyRootedDeadline.basis.
Local Abbreviation model p Z := (ArithmeticFusedOccurrenceCopyPosition.model (ArithmeticFusedOccurrenceCopyPosition.size(rank p)) Z).
Local Abbreviation seed := ArithmeticFusedOccurrenceCopyPositionStart.seed.
Section Questions.
Variable initial:ArithmeticRankedOccurrenceInduction.motive.
Local Abbreviation raw := (ArithmeticDevelopedNormalDemand.motive initial).
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant initial).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key Q true).
Lemma at_location_for G p cb L s r old d v z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p old s d r L)(M:derives G(cm cb))
 (loc:location G Q p cb L s r false v z f x j i fl xl cap fg fh xg xh k y l g):
 derives G(Or(inert p(z 2))(win(z 0)(z 6)xg j)).
Proof.
 destruct loc as [rt kids prior left right on selected copy].
 pose(obs:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose(parts:=ArithmeticOccurrenceCopyDescent.application G cb k y l f x fl xl j(z 2)(z 3)(z 4)(z 5)(z 10) M ltac:(destruct v;exact copy)).
 pose(lex:=ArithmeticSelectedStampViews.application G(ArithmeticUniformStampObservers.guard_size p)(p 9)
   (ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6)(Succ(z 1))k f x fl xl j g ltac:(get obs) ltac:(destruct v;exact selected)).
 pose(arg:=ArithmeticFusedOccurrenceCopyActiveGrades.child G p old s r L cb d(z 1)k y l g x xl(z 3)(z 5)cap xg xh(z 0)(z 7)(z 8)
   F M (ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 1 rt) on (and_left _ _ _ right)
   ltac:(destruct v;exact(snd kids)) (and_right _ _ _ lex)(and_right _ _ _ (and_right _ _ _ parts))).
 pose(out:=ArithmeticDevelopedClassifierOperatorCap.application G p(z 0)(z 1)(z 2)(z 3)(z 4)(z 5)(z 10)(z 6)
    (first_flag(Application v)z)(z 7)(z 8) ltac:(get obs) ltac:(destruct v;exact rt)
    ltac:(destruct v;exact(fst kids)) ltac:(destruct v;exact(snd kids))).
 eapply or_elim;[exact out|apply or_left,here|apply or_right,and_intro;[|apply and_intro]].
 - eapply left_equality;[apply successor,symmetry,under;exact arg|eapply and_left;apply here].
 - eapply left_equality;[apply symmetry,under;eapply and_left;exact parts|eapply and_left;eapply and_right;apply here].
 - do 2 eapply and_right;apply here.
Qed.

Lemma captured_misses G p cb w (hit:derives G(captured p cb w)):derives G(Not(inert p(w 7))).
Proof.
 apply imp_intro;eapply or_elim;[apply under;exact hit| |].
 - eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda;apply under,here|eapply and_left;apply here].
 - eapply imp_elim;[eapply and_left;eapply and_right;eapply and_left;apply here|apply under,here].
Qed.
Lemma captured_inert G p cb P s r old d w (op:cell G p cb P s r old d w)
 (hit:derives G(captured p cb w))(rhs:derives G(inert p(r 6))):derives G Bot.
Proof.
 assert (same:derives G(Eq(w 7)(w 2))).
 { eapply or_elim;[exact hit| |];eapply and_left;do 3 eapply and_right;apply here. }
 eapply imp_elim;[exact(captured_misses G p cb w hit)|].
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact same|].
 eapply imp_elim;[exact(ArithmeticFusedOccurrenceCopySpineGenerated.offset _ _ _ _ _ _ _ _ _ op rhs)|].
 eapply left_equality;[exact same|];eapply transitive;[|apply ArithmeticLiftedPassRows.rank_room].
 exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 (ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ op)).
Qed.
Definition source_free p (s:fs) :=
 Or (inert p(s 3)) (And(normal p(s 1)(s 3)(s 5))(Not(head true(s 3)))).
Definition source_row G p (s:fs) := derives G(entry(pars p)(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)).
Lemma source_offer_for G p s i j (src:source_row G p s)(offer:derives G(source_free p s)):
 derives G(key p(s 1)(s 3)(s 5)i j).
Proof.
 eapply or_elim;[exact offer|eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[apply under;exact src|apply here]|].
 pose(bounds:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k src).
 eapply ArithmeticFusedOccurrenceCopyShiftQuery.source;[apply under;exact(bounds 1)|apply under;exact(bounds 2)|apply under;exact(bounds 3)|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_left,or_right,and_intro;[apply eq_reflexivity|eapply and_left;apply here]|eapply and_right;apply here].
Qed.

(** A finite witness for an uncaptured head anywhere on the previous
    operator's left spine. The copied arguments can have arbitrary shape. *)
Definition surviving p cb k t :=
 let f:=fun i=>1+i in let D:=carrier(ren f p) in let v:=unary TVar (Var 0) in
 ArithmeticBoundedQuantifierBlocks.exists_block 1 (carrier p)
   (And(Le v D)(And(ArithmeticFusedOccurrenceCopySpinePrefix.prefix D v (rename_term f t))
                   (Not(ArithmeticOccurrenceVariableAction.num (ren f cb)(Var 0)(rename_term f k))))).
Lemma surviving_offer_for G p cb P s r old d w i j (op:cell G p cb P s r old d w)
 (sp:derives G(surviving p cb(w 1)(w 5))):derives G(key p(w 0)(w 7)(w 8)i j).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact sp];unfold ArithmeticQuantifierBlocks.raise,key,ArithmeticFusedOccurrenceCopyRequests.key.
 rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 match goal with |- derives (?A::_) _ => pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G (carrier p) A) end.
 eapply ((ArithmeticDevelopedClassifierOperators.kept_spine_for initial)
   (ArithmeticFusedOccurrenceCopyOperatorView.lift _ _ _ _ _ _ _ _ _ _ _ m op) _ _ (Var 0));
 [eapply and_left;eapply and_right;apply here|eapply and_left;apply here|do 2 eapply and_right;apply here].
Qed.

Definition charges_for G p cb P s r Z basis := forall v z f x j i fl xl cap fg fh xg xh k y l g a,
 location G Q p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g ->
 derives G(addr Z p basis a k false v f x j i fl xl z) ->
 let w:=fields z k y l g f fl cap fg fh v in
 let before:=key p(Succ(z 1))f fl xg j in
 let due:=And before (win(z 0)(z 6)xg j) in
 (derives G(Imp due (Imp(And (captured p cb w)(And (Not(inert p(r 6)))(Not(source_free p s))))(key p(s 1)(s 3)(s 5)xg j))) *
  derives G(Imp due (Imp(And (retained p w)(And (Not(And(inert p f)(inert p(r 6))))(Not(surviving p cb k f))))(key p(z 1)(z 2)(z 4)xg j))))%type.

Lemma discharge_for G p cb P s r old d Z basis (F:frame G p old s d r P)(M:derives G(cm cb))
 (src:source_row G p s)(pay:charges_for G p cb P s r Z basis):(ArithmeticDevelopedClassifierOperators.charges_for initial) G p cb P s r Z basis.
Proof.
 intros v z f x j i fl xl cap fg fh xg xh k y l g a loc pos.
 pose(win0:=at_location_for G p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M loc).
 pose(w:=fields z k y l g f fl cap fg fh v).
 pose(op:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G grant p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M loc).
 destruct(pay v z f x j i fl xl cap fg fh xg xh k y l g a loc pos) as [pick keep].
 split;apply imp_intro,imp_intro.
 - match goal with |- derives ?J _ => assert (room:derives J (win(z 0)(z 6)xg j)) end.
   { eapply or_elim;[do 2 apply under;exact win0|apply false_elim;eapply imp_elim;
       [eapply captured_misses;apply under,here|apply here]|apply here]. }
   eapply or_elim;[apply classical with(A:=source_free p s)|eapply source_offer_for;[do 3 apply under;exact src|apply here]|].
   eapply imp_elim;[eapply imp_elim;[do 3 apply under;exact pick|apply and_intro;[do 2 apply under;apply here|apply under;exact room]]|].
   apply and_intro;[apply under,here|apply and_intro;[|apply here]].
   apply imp_intro;eapply (captured_inert _ p cb P s r old d w);[do 4 eapply subcell;exact op|do 2 apply under;apply here|apply here].
 - match goal with |- derives ?J _ => assert (room:derives J (win(z 0)(z 6)xg j)) end.
   { eapply or_elim;[do 2 apply under;exact win0|apply false_elim;eapply imp_elim;
       [eapply and_left;eapply and_right;eapply and_left;apply under,here|apply here]|apply here]. }
   eapply or_elim;[apply classical with(A:=And(inert p f)(inert p(r 6)))| |].
   + eapply (ArithmeticFusedOccurrenceCopySpineGenerated.retained _ raw p cb P s r old d w xg j);
       [do 3 eapply subcell;exact op|eapply and_left;apply here|eapply and_right;apply here].
   + eapply or_elim;[apply classical with(A:=surviving p cb k f)|eapply (surviving_offer_for _ p cb P s r old d w);
       [do 4 eapply subcell;exact op|apply here]|].
     eapply imp_elim;[eapply imp_elim;[do 4 apply under;exact keep|
       apply and_intro;[do 3 apply under;apply here|do 2 apply under;exact room]]|
       apply and_intro;[do 2 apply under;apply here|apply and_intro;[apply under,here|apply here]]].
Qed.
Definition requests_for G p L s r d C a := forall K f Z, mv G K f ->
 derives K(model (ren f p) Z) -> derives K(seed(ren f p)(ren f s)(ren f r)(rn f a) Z) ->
 forall J u p' box' L' s' r' Z' base', mv K J u ->
 (forall i,p' i=rn u(ren f p i)) -> (forall i,box' i=rn u(cb(ren f p)(ren f s)(ren f r)(rn f d)(rn f C)i)) ->
 L'=rp u(rp f L) -> (forall i,s' i=rn u(ren f s i)) -> (forall i,r' i=rn u(ren f r i)) -> Z'=rn u Z ->
 (forall i,base' i=rn u(basis(ren f r)(rn f a)i)) -> charges_for J p' box' L' s' r' Z' base'.

Section Firing.
Context {G P p q d old s r L C a h}
 (S:ArithmeticUniformSweepSite.site G (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p q d
    (Application old) s (r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V:derives G(ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p d old s r))
 (F:frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified (ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h)).
Local Notation core := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q) Q).
Local Notation result := (ArithmeticUniformSweepWitness.transition core p(s 1)(ArithmeticUniformSweepBetaSource.app s)
   (ArithmeticUniformSweepBetaSource.label s)(s 10)Zero(r 9)a h).

Theorem at_root_for (pay:requests_for G p L s r d C a):(ArithmeticDevelopedClassifierRoot.requests_for initial) G p L s r d C a.
Proof.
 intros K f Z more tbl start J u p' box' L' s' r' Z' base' lift ep eb eL es er eZ eB.
 subst L'. pose(fr:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more F).
 pose proof(more _ cp)as copy;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,
   (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ f)) in copy.
 pose(M:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ fr copy)).
 pose(fr2:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ lift fr).
 eapply discharge_for;[exact(ArithmeticFusedOccurrenceCopyResidual.reframe J _ old _ _ _ _ p' s' r' ep es er fr2)| | |].
 - pose proof(lift _ M)as models;rewrite ArithmeticOccurrenceCopyDescent.models_ren in models.
   unfold cm in *;repeat rewrite eb;exact models.
 - pose(s1:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ more S).
   pose(s2:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ lift s1).
   unfold source_row,entry,pars,ArithmeticUniformStampObservers.rank_size;repeat rewrite ep;repeat rewrite es.
   exact(snd(ArithmeticUniformSweepSite.checked s2)).
 - exact(pay K f Z more tbl start J u p' box' _ s' r' Z' base' lift ep eb eq_refl es er eZ eB).
Qed.

Theorem result_tree_for (pay:requests_for G p L s r d C a):derives G(ArithmeticFusedOccurrenceCopyTreeLive.good Q p(s 1)(r 9)a).
Proof. exact((ArithmeticDevelopedClassifierRoot.result_tree_for initial) S E V F cp N (at_root_for pay)). Qed.

End Firing.
End Questions.
Local Abbreviation raw := (ArithmeticDevelopedNormalDemand.motive ArithmeticFusedSelectedOperandLookup.motive).
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant ArithmeticFusedSelectedOperandLookup.motive).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key Q true).
Definition at_location := @at_location_for ArithmeticFusedSelectedOperandLookup.motive.
Definition source_offer := @source_offer_for ArithmeticFusedSelectedOperandLookup.motive.
Definition surviving_offer := @surviving_offer_for ArithmeticFusedSelectedOperandLookup.motive.
Definition charges := @charges_for ArithmeticFusedSelectedOperandLookup.motive.
Definition discharge := @discharge_for ArithmeticFusedSelectedOperandLookup.motive.
Definition requests := @requests_for ArithmeticFusedSelectedOperandLookup.motive.
Section Firing.
Context {G P p q d old s r L C a h}
 (S:ArithmeticUniformSweepSite.site G (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p q d
    (Application old) s (r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V:derives G(ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p d old s r))
 (F:frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified (ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h)).
Local Notation core := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q) Q).
Local Notation result := (ArithmeticUniformSweepWitness.transition core p(s 1)(ArithmeticUniformSweepBetaSource.app s)
   (ArithmeticUniformSweepBetaSource.label s)(s 10)Zero(r 9)a h).
Definition at_root (pay:requests G p L s r d C a):=
 at_root_for ArithmeticFusedSelectedOperandLookup.motive S F cp pay.
Definition result_tree (pay:requests G p L s r d C a):=
 result_tree_for ArithmeticFusedSelectedOperandLookup.motive S E V F cp N pay.
Lemma input_flat (product:bool) x y
 (entry:derives G(Eq(r 3)(binary (if product then TPi else TApp) x y))):
 derives G(Not(head true(r 9))).
Proof.
 pose (copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 assert (miss:derives G(Not(ArithmeticFusedOccurrenceCopyChoice.picked (cb p s r d C) Zero (r 3)))).
 { apply imp_intro;eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language);[apply here|].
   intros K f z more bounds name.
   pose proof(more _ (under _ _ _ entry)) as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
   pose(eq1:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ name)) eq0).
   destruct product. all: apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq1];discriminate. }
 pose (flat:=ArithmeticDevelopedRigidReturn.not_lambda G (if product then TPi else TApp)(ArithmeticTreeCodes.pair_term x y)(r 3)
       ltac:(destruct product;discriminate) entry).
 apply imp_intro.
 eapply or_elim;[eapply ArithmeticFusedOccurrenceCopyChoice.both_shapes;
    [apply under;exact(and_left _ _ _ copy)|apply under;exact(and_right _ _ _ copy)|apply here]|
    eapply imp_elim;[do 2 apply under;exact flat|apply here]|
    eapply imp_elim;[do 2 apply under;exact miss|eapply and_left;apply here]].
Qed.

Lemma input_from_tree (product:bool) x y
 (entry:derives G(Eq(r 3)(binary (if product then TPi else TApp) x y)))
 (tree:derives G(ArithmeticFusedOccurrenceCopyTreeLive.good Q p(s 1)(r 9)a)):derives G result.
Proof.
 eapply ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree;
 [exact(ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S)|
  exact(ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V)|exact F|exact cp|exact N|exact tree|].
 eapply ArithmeticDevelopedReturnPrices.returns;[exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
   exact(and_left _ _ _ N)|apply ArithmeticDevelopedReturnCases.nonlambda;exact(input_flat product x y entry)].
Qed.

Theorem binary_input (pay:requests G p L s r d C a) (product:bool) x y
 (entry:derives G(Eq(r 3)(binary (if product then TPi else TApp) x y))):derives G result.
Proof. exact(input_from_tree product x y entry (result_tree pay)). Qed.

Theorem zero_binary_input (product:bool) x y (last:derives G(Eq d Zero))
 (entry:derives G(Eq(r 3)(binary (if product then TPi else TApp) x y))):derives G result.
Proof.
 apply(input_from_tree product x y entry).
 eapply ArithmeticDevelopedClassifierBinary.zero_tree;[get (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ N))];
    repeat first[split|exact tt|apply eq_reflexivity|exact last].
Qed.
Theorem normal_binary_input (product:bool) x y
 (entry:derives G(Eq(r 3)(binary (if product then TPi else TApp) x y)))
 (ranked:derives G(normal p(s 1)(r 9)a)):derives G result.
Proof.
 apply(input_from_tree product x y entry).
 eapply ArithmeticDevelopedClassifierBinary.normal_tree;[get (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|exact ranked].
Qed.

(** A retained lambda root needs only its earlier body at the original,
    unfiltered outer price pair. The selected-operand route at this root
    is vacuous. Descendant application charges stay in [requests]. *)
Local Abbreviation app := ArithmeticUniformSweepBetaSource.app.
Local Abbreviation label := ArithmeticUniformSweepBetaSource.label.
Local Abbreviation seed_key := (ArithmeticFusedOccurrenceCopyRequests.key
 (ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive) true).
Definition body_prices := forall J f i j, mv G J f ->
 derives J(Le i(rank(ren f p))) -> derives J(Le j(rank(ren f p))) ->
 derives J(head true(rn f(r 3))) ->
 derives J(seed_key(ren f p)(rn f(s 1))(rn f(app s))(rn f(label s))i j) ->
 derives J(key(ren f p)(Succ(rn f(s 1)))(rn f(r 3))(rn f(r 11))i j).

Theorem unselected_input (pay:requests G p L s r d C a)
 (miss:derives G(Not(ArithmeticFusedOccurrenceCopyChoice.picked (cb p s r d C) Zero (r 3))))
 (body:body_prices):derives G result.
Proof.
 pose(site:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(edge:=ArithmeticDevelopedRegisteredPrices.registered G grant p q d old s r L C a h site E kids F cp N).
 pose(tables:=ArithmeticLiftedPassInvariant.graphs _ (ArithmeticFusedOccurrenceCopySweep.enrich core) _ _ (ArithmeticUniformSweepSite.enabled site)).
 assert(parent:derives G(ArithmeticUniformStampObservers.row p(s 0)(s 1)(app s)(label s)(s 10)Zero)) by exact(ArithmeticUniformSweepSite.parent site).
 pose(copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose(flat:=ArithmeticDevelopedRigidReturn.not_lambda G TApp (ArithmeticTreeCodes.pair_term(s 2)(s 3))(app s) ltac:(discriminate)(eq_reflexivity _ _)).
 eapply ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree;[exact site|exact kids|exact F|exact cp|exact N|exact(result_tree pay)|].
 eapply ArithmeticFusedOccurrenceCopyBetaEdge.from_certificate;[exact site|exact kids|exact F|exact cp|exact N|].
 intros J f i j more bi bj issued;apply and_intro;apply imp_intro.
 - match goal with |- derives (?A::_) _ => pose(m:=fun X(v:derives G X)=>under _ A _ (more X v)) end.
   eapply (body _ f i j m);[apply under;exact bi|apply under;exact bj|apply here|].
   pose(obs:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
   pose proof(m _ obs)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
   pose proof(m _ tables)as tb;rewrite ArithmeticLiftedPassStorage.ready_ren in tb.
   pose proof(m _ edge)as ed;rewrite ArithmeticLiftedPassInvariant.graph_ren in ed.
   pose proof(m _ parent)as row;rewrite ArithmeticUniformStampObservers.row_ren in row.
   pose proof(m _ flat)as oldflat;unfold Not in oldflat;cbn [rename_formula] in oldflat;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in oldflat.
   pose proof(m _ (and_left _ _ _ copy))as model0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in model0.
   pose proof(m _ (and_right _ _ _ copy))as act;rewrite ArithmeticOccurrenceCopyDescent.move_ren in act.
   match goal with |- derives ?K _ => assert(ret:derives K (head true(rn f(r 9)))) end.
   { eapply ArithmeticFusedOccurrenceCopyRigid.body_lambda;[exact model0|exact act|apply here]. }
   eapply ArithmeticDevelopedNormalReturn.fresh;[exact md|exact tb|exact ed|exact row|exact oldflat|exact ret|].
   eapply ArithmeticFusedOccurrenceCopySpineReturn.recover;[exact tb|exact ed|exact(and_left _ _ _ row)|exact ret|apply under;exact issued].
 - apply false_elim;eapply imp_elim;[|apply here].
   pose proof(more _ miss)as no;unfold Not in no;cbn [rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in no;apply under;exact no.
Qed.
End Firing.
End ArithmeticDevelopedClassifierAddressed.
Print Assumptions ArithmeticDevelopedClassifierAddressed.at_location.
Print Assumptions ArithmeticDevelopedClassifierAddressed.captured_inert.
Print Assumptions ArithmeticDevelopedClassifierAddressed.discharge.
Print Assumptions ArithmeticDevelopedClassifierAddressed.at_root.
Print Assumptions ArithmeticDevelopedClassifierAddressed.result_tree.
Print Assumptions ArithmeticDevelopedClassifierAddressed.input_flat.
Print Assumptions ArithmeticDevelopedClassifierAddressed.binary_input.
Print Assumptions ArithmeticDevelopedClassifierAddressed.zero_binary_input.
Print Assumptions ArithmeticDevelopedClassifierAddressed.source_offer.
Print Assumptions ArithmeticDevelopedClassifierAddressed.surviving_offer.
Print Assumptions ArithmeticDevelopedClassifierAddressed.normal_binary_input.
Print Assumptions ArithmeticDevelopedClassifierAddressed.unselected_input.
