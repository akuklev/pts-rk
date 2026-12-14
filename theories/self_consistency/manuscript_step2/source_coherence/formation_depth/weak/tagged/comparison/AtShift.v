(** Source-relative payment and choice-free comparison across one declaration.
    No decoration or numeral witnessing either rank is supplied. *)
From Stdlib Require Import Lists.List.
From ManuscriptShiftComparison Require Recorded Same Replay Changed RankValue.
From ManuscriptStandaloneWeak Require Input Site Lookup.
From ManuscriptFundedBoard Require Board.
From ManuscriptLookupPublish Require Cost.
From ManuscriptFormationOperator Require Staged.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticElaboration Require SourceGrade Classifier.
From ManuscriptArithmeticDecoration Require TagInduction SubjectTags.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticDigitSubstitution ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation sort := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation le G x y := (derives G(Le x y)).
Definition levels := Cost.levels.
Lemma exact_fee: levels=3108. Proof. reflexivity. Qed.

Lemma funded G e W R V H a q
 (entry:derives G(TraceEntry.entry e))(src:Input.source G W R V H a)
 (wc:le G W q)(vc:le G V q)(scheduled:le G(ArithmeticTermTowerBounds.iterate levels q)(e 0))
 (hc:le G(Site.height a)(e 8)): Changed.room G e W V a * le G W(e 0).
Proof.
 pose(fee:=Cost.paid _ _ _ _ _ _ _ _ src wc vc scheduled).
 pose(cap:=ArithmeticScopeCarrier.carrier_bound _ _ _ fee).
 pose(big:=transitive _ _ _ _ (Staged.store_floor _ _)cap).
 assert(depth:le G(Workspace.price(e 0))(e 18)).
 { let rec last r:=first[exact r|let t:=constr:(and_right _ _ _ r)in last t]in last entry. }
 split.
 - constructor.
   + eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|exact big].
   + eapply transitive;[exact big|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact depth]].
   + exact hc.
 - eapply transitive;[exact wc|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact scheduled]].
Qed.

Lemma with_tagger G e Z (entry:derives G(TraceEntry.entry e))(space:derives G(TraceEntry.comparison_room e))
 (use:forall J f,mv G J f->forall tags,Agreement.trace J(act f e)tags->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(raw':=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 eapply ex_elim;[exact(TagInduction.build _ _ _ raw')|].
 match goal with |-derives (?F::?J)_=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F)end.
 apply(use _ S m(Var 0));constructor.
 - rewrite <-TraceEntry.entry_ren;exact(m _ entry).
 - rewrite <-TraceEntry.comparison_room_ren;exact(m _ space).
 - exact(and_left _ _ _ (and_right _ _ _(here _ _))).
Qed.

Definition decoded W R u v := BEx W(And(row (shift_term W)(shift_term R) Natural[shift_term u;Var 0])
 (row (shift_term W)(shift_term R) Natural[shift_term v;Var 0])).
Definition agreement W R u v := And(Eq u v)(decoded W R u v).
Lemma moved W R u v f:rename_formula f(agreement W R u v)=agreement(rn f W)(rn f R)(rn f u)(rn f v).
Proof. unfold agreement,decoded,BEx;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G W R u v g (same:derives G(Eq u v))(num:derives G(row W R Natural[u;g])):
 derives G(agreement W R u v).
Proof.
 apply and_intro;[exact same|]. apply(ex_intro _ _ g);unfold inst;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];
 rewrite !ArithmeticEquality.instantiate_shift_term. apply and_intro;[exact(Workspace.field _ _ _ _ _ 1 num)|].
 exact(and_intro _ _ _ num(two_equal _ _ _ _ _ _ _ _ same(eq_reflexivity _ _)num)).
Qed.

Lemma compare_sorts G e tags d C s n u v (tr:Agreement.trace G e tags)(num:derives G(row(e 0)(e 1)Natural[d;n]))
 (a:Recorded.measured G e d C s(sort u))(b:Recorded.measured G e d C s(sort v)):
 derives G(agreement(e 0)(e 1)u v).
Proof.
 pose(raw':=Resources.original _ _ (Recorded.resources _ _ _ tr)).
 pose(left:=RankValue.from_tree _ _ _ _ _ _ _ _ raw'(Recorded.tree a)).
 pose(right:=RankValue.from_tree _ _ _ _ _ _ _ _ raw'(Recorded.tree b)).
 eapply(Classifier.with_value _ _ _ _ _ left);intros J f mf g first;rewrite moved.
 pose proof(mf _ right)as other;rewrite RankValue.value_ren in other.
 eapply(Classifier.with_value _ _ _ _ _ other);intros I h mh j second;rewrite moved.
 pose(tr':=Recorded.trace_move _ _ _ _ _ mh(Recorded.trace_move _ _ _ _ _ mf tr)).
 pose(a':=Recorded.move _ _ _ _ _ _ _ _ mh(Recorded.move _ _ _ _ _ _ _ _ mf a)).
 pose(b':=Recorded.move _ _ _ _ _ _ _ _ mh(Recorded.move _ _ _ _ _ _ _ _ mf b)).
 pose proof(mh _ (mf _ num))as dn;rewrite !fact_rename in dn.
 pose proof(mh _ first)as nx;rewrite fact_rename in nx.
 refine(put _ _ _ _ _ _ _ nx).
 exact(and_left _ _ _(Same.ranks _ _ _ _ _ _ _ _ _ _ _ tr' dn a' b' nx second)).
Qed.

Theorem formation G e W R V H a X ac Y bc q (b:=Lookup.at_sort a X ac)
 (entry:derives G(TraceEntry.entry e))(space:derives G(TraceEntry.comparison_room e))
 (old_raw:derives G(raw W R))(old_depth:derives G(Depth.model V H))(old:Input.source G W R V H b)
 (wc:le G W q)(vc:le G V q)(scheduled:le G(ArithmeticTermTowerBounds.iterate levels q)(e 0))(hc:le G(Site.height a)(e 8))
 (shift:derives G(row W R Shift[Zero;X;Y]))(target:Recorded.measured G e(a 3)(ext(a 1)(a 4))Y(sort bc)):
 derives G(agreement(e 0)(e 1)ac bc).
Proof.
 destruct(funded _ _ _ _ _ _ _ _ entry old wc vc scheduled hc)as [fund grow].
 pose(received:=Replay.formation _ _ _ _ _ _ _ _ _ old_raw old_depth old shift).
 pose(raw':=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(dn:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow old_raw raw'(Input.successor old)).
 eapply(with_tagger _ _ _ entry space);intros J f mf tags world;rewrite moved.
 pose proof(mf _ received)as receipt;rewrite Replay.moved in receipt.
 pose proof(mf _ (Changed.raw_space fund))as rr;pose proof(mf _ (Changed.depth_space fund))as hr.
 cbn [rename_formula]in rr,hr;rewrite Board.q_ren in rr;rewrite Board.v_ren in hr.
 eapply(Changed.read _ _ _ _ _ _ _ _ _ _ _ world rr hr(mf _ hc)receipt).
 intros I g mg chosen;rewrite moved.
 pose proof(mg _ (mf _ dn))as num;rewrite !fact_rename in num.
 pose(other:=Recorded.move _ _ _ _ _ _ _ _ mg(Recorded.move _ _ _ _ _ _ _ _ mf target)).
 exact(compare_sorts _ _ _ _ _ _ _ _ _ (Recorded.trace_move _ _ _ _ _ mg world)num chosen other).
Qed.

Theorem classifiers G e W R V H a s T U q
 (entry:derives G(TraceEntry.entry e))(space:derives G(TraceEntry.comparison_room e))
 (old_raw:derives G(raw W R))(old_depth:derives G(Depth.model V H))(old:Input.source G W R V H a)
 (wc:le G W q)(vc:le G V q)(scheduled:le G(ArithmeticTermTowerBounds.iterate levels q)(e 0))(hc:le G(Site.height a)(e 8))
 (subject:derives G(row W R Shift[Zero;a 9;s]))(classifier:derives G(row W R Shift[Zero;a 10;T]))
 (target:Recorded.measured G e(a 3)(ext(a 1)(a 4))s U):derives G(Same.family e(Succ(a 2))T U).
Proof.
 eapply(with_tagger _ _ _ entry space);intros J f m tags world;rewrite Same.family_ren.
 pose proof(m _ old_raw)as src;rewrite model_rename in src.
 pose proof(m _ old_depth)as dim;rewrite Depth.model_ren in dim.
 pose proof(m _ scheduled)as cost;cbn [rename_formula]in cost;rewrite ArithmeticTermTowerBounds.iterate_rename in cost.
 pose(D:=Input.move _ _ _ _ _ _ _ _ m old).
 destruct(funded _ _ _ _ _ _ _ _ (Agreement.entry _ _ _ world)D(m _ wc)(m _ vc)cost(m _ hc))as [pay grow].
 pose proof(m _ subject)as left;pose proof(m _ classifier)as right;rewrite fact_rename in left,right.
 exact(Changed.classifiers _ _ _ _ _ _ _ _ _ _ _ world src dim D pay grow left right
  (Recorded.move _ _ _ _ _ _ _ _ m target)).
Qed.
Print Assumptions formation.
Print Assumptions classifiers.
