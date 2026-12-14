(** Track the original marked right child through offsets, retained applications
    and root betas whose returned application selects the operand on the right.
    [from_registered] exhausts an ordinary EA suffix by bounded separation.
    [chosen_price] follows a supplied finite sequence of actual constructors.
    [exception_origins] identifies the remaining replacement addresses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
  ArithmeticDevelopedBetaCrossing ArithmeticDevelopedKeepRight ArithmeticDevelopedPathInvariant
  ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetFrame
  ArithmeticDevelopedOffsetSpine ArithmeticDevelopedPrefixSweep
  ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedKeptFiring
  ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedObservedNode
  ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyTree
  ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice
  ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedPathClosure
  ArithmeticOccurrenceRouteAlternatives ArithmeticLiftedPassInvariant ArithmeticLiftedPassProgram
  ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage
  ArithmeticLiftedPassSupply ArithmeticLiftedPassAgreementEffects ArithmeticUniformSweepInduction
  ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformRankedNodes
  ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticSourceModelWitnesses
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticWitnessAssignments
  ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax
  ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticTreeDeductions ArithmeticContextInsertionSyntax ArithmeticOrderDeductions
  ArithmeticLogicalDeductions ArithmeticEquality ArithmeticSuperdevelopmentSubstitutionInduction
  StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic EAProofTactics.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticLiftedPassRows
 ArithmeticWorkerBodyParallelProgram ArithmeticDevelopedRegisteredChildren ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticDevelopedFilteredDeadline
 ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedTable
 ArithmeticRankedLookupInterfaces ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornCases ArithmeticRelativeHornActions
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning
 ArithmeticOffsetShiftProgram ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedNormalSupply
 ArithmeticDevelopedNormalObserver.
Module ArithmeticDevelopedSelectedCrossingInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation hist:=ArithmeticDevelopedQueryPath.path. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation ready p:=(valid(grid p)). Local Abbreviation bds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation now:=ArithmeticDevelopedObservedNode.now. Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation app:=(binary TApp).
Local Abbreviation exists_block:=ArithmeticBoundedQuantifierBlocks.exists_block. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box p:=(ArithmeticDevelopedBetaCrossing.copy_box(grid p)).
Local Abbreviation record:=ArithmeticDevelopedKeepRight.crossing. Local Abbreviation kids:=ArithmeticDevelopedKeepRight.children.
Local Abbreviation fields:=ArithmeticDevelopedKeepRight.fields. Local Abbreviation width p:=(grid p 0).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass.
Local Abbreviation witness:=ArithmeticWitnessAssignments.witnesses.
Local Ltac moved h z lem:=let a:=fresh in pose proof(h _ z)as a;rewrite lem in a;exact a.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Local Ltac key_eqs:=apply ArithmeticCallCongruence.pair_equal;[|apply ArithmeticCallCongruence.pair_equal];first[apply eq_reflexivity|assumption|apply symmetry;assumption].

(** The only address tested is the immediate right child of the returned application,
    decoded at cutoff zero by the same two checker fields as the physical copy. *)
Local Definition decoder (w r:term)(k:nat):=match k with 0=>w|_=>r end.
Local Definition selected_parts w r t f x:=And(Eq t(app f x))(pick(decoder w r)Zero x).
Definition selected w r t:=exists_block 2 t(selected_parts(up 2 w)(up 2 r)(up 2 t)(Var 1)(Var 0)).
Local Lemma parts_ren w r t f x h:rename_formula h(selected_parts w r t f x)=
 selected_parts(rn h w)(rn h r)(rn h t)(rn h f)(rn h x).
Proof. unfold selected_parts;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedOccurrenceCopyChoice.picked_ren;reflexivity. Qed.
Local Lemma parts_sub w r t f x h:subst_formula h(selected_parts w r t f x)=
 selected_parts(st h w)(st h r)(st h t)(st h f)(st h x).
Proof. unfold selected_parts,ArithmeticFusedOccurrenceCopyChoice.picked;cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticOccurrenceRouteAlternatives.branch_sub;reflexivity. Qed.
Lemma selected_ren w r t h:rename_formula h(selected w r t)=selected(rn h w)(rn h r)(rn h t).
Proof. unfold selected;rewrite ArithmeticBoundedClauseSyntax.block_rename,parts_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma selected_sub w r t h:subst_formula h(selected w r t)=selected(st h w)(st h r)(st h t).
Proof. unfold selected;rewrite ArithmeticGroundHornSyntax.block_subst,parts_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Theorem at_address G p t f x (body:derives G(Eq t(app f x)))(address:derives G(pick(box p)Zero x)):
 derives G(selected(p 11)(p 12)t).
Proof.
 eapply(witness G 2 t _ (fun k=>match k with 0=>x|_=>f end)).
 - intros [|[|k]] b;try lia;eapply right_equality;[apply symmetry;exact body|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|
 apply symmetry;exact body|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - rewrite parts_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Local Lemma open_selected G p t A (hit:derives G(selected(p 11)(p 12)t))
 (go:forall J h f x,ext G J h->derives J(Eq(rn h t)(app f x))->derives J(pick(box(ren h p))Zero x)->derives J(rename_formula h A)):
 derives G A.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact hit];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here].
Qed.

(** An exception records both physical child edges, the parent beta, its suffix,
    and the precise failure of the recurring body-right selection on that beta. *)
Definition other_at p x y end0 (v:fs):=And(record p x y end0 v)(And(now p(v 0)(v 12)(v 13))(Not(selected(p 11)(p 12)(v 11)))).
Definition other p x y end0:=exists_block 18(width p)(other_at(ren(fun i=>18+i)p)(up 18 x)(up 18 y)(up 18 end0)Var).
Local Lemma other_at_ext p q x y e s v(E:forall i,p i=q i)(H:forall i,i<18->s i=v i):
 other_at p x y e s=other_at q x y e v.
Proof. unfold other_at;rewrite(ArithmeticDevelopedKeepRight.crossing_ext p q _ _ _ _ _ E H),(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ E),(E 11),(E 12),!(H _)by lia;reflexivity. Qed.
Local Lemma other_at_ren p x y e s h:rename_formula h(other_at p x y e s)=other_at(ren h p)(rn h x)(rn h y)(rn h e)(ren h s).
Proof. unfold other_at,Not;cbn[rename_formula];rewrite ArithmeticDevelopedKeepRight.crossing_ren,ArithmeticDevelopedObservedNode.now_ren,selected_ren;reflexivity. Qed.
Local Lemma other_at_sub p x y e s h:subst_formula h(other_at p x y e s)=other_at(sub h p)(st h x)(st h y)(st h e)(sub h s).
Proof. unfold other_at,Not;cbn[subst_formula];rewrite ArithmeticDevelopedKeepRight.crossing_sub,ArithmeticDevelopedObservedNode.now_sub,selected_sub;reflexivity. Qed.
Local Lemma other_ext p q x y e(E:forall i,p i=q i):other p x y e=other q x y e.
Proof. unfold other;assert(w:width p=width q)by(unfold grid,ArithmeticLiftedPassStorage.size,ArithmeticLiftedPassStorage.bound,ArithmeticLiftedPassStorage.cost,rank,ArithmeticUniformStampObservers.rank_size;repeat rewrite E;reflexivity).
 rewrite w;f_equal;apply other_at_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Local Lemma other_ren p x y e h:rename_formula h(other p x y e)=other(ren h p)(rn h x)(rn h y)(rn h e).
Proof. unfold other;cbn[grid];rewrite ArithmeticBoundedClauseSyntax.block_rename,other_at_ren,ArithmeticLiftedPassStorage.size_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply other_at_ext;[intro i;apply ArithmeticBoundedClauseSyntax.up_rename|intros i b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Local Lemma other_sub p x y e h:subst_formula h(other p x y e)=other(sub h p)(st h x)(st h y)(st h e).
Proof. unfold other;cbn[grid];rewrite ArithmeticGroundHornSyntax.block_subst,other_at_sub,ArithmeticLiftedPassSupply.size_sub,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply other_at_ext;[intro i;apply ArithmeticGroundHornSyntax.lifted_up|intros i b;unfold sub;cbn[subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact b]. Qed.
Local Lemma other_intro G p x y e v (fit:forall i,i<18->derives G(Le(v i)(width p)))(r:derives G(record p x y e v))
 (post:derives G(now p(v 0)(v 12)(v 13)))(miss:derives G(Not(selected(p 11)(p 12)(v 11)))):derives G(other p x y e).
Proof. eapply(witness G 18 _ _ v fit);rewrite other_at_sub,!ArithmeticLocalAssignments.assign_up.
 erewrite other_at_ext;[exact(and_intro _ _ _ r (and_intro _ _ _ post miss))|intro i;apply ArithmeticLocalAssignments.assign_up|intros i b;apply ArithmeticLocalAssignments.assign_before;exact b]. Qed.
Local Lemma width_ren p f:rn f(width p)=width(ren f p). Proof. apply ArithmeticLiftedPassStorage.size_ren. Qed.
Lemma open_other G p x y e A (r:derives G(other p x y e))
 (go:forall J h v,ext G J h->(forall i,i<18->derives J(Le(v i)(width(ren h p))))->
 derives J(record(ren h p)(rn h x)(rn h y)(rn h e)v)->derives J(now(ren h p)(v 0)(v 12)(v 13))->derives J(Not(selected(rn h(p 11))(rn h(p 12))(v 11)))->derives J(rename_formula h A)):
 derives G A.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18);[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>18+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|intros i b;rewrite <-width_ren;apply under,ArithmeticClauseAssignments.variable_bound;exact b|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Qed.
Local Lemma append_other G p x y e z(r:derives G(other p x y e))(rest:derives G(hist p e z)):derives G(other p x y z).
Proof.
 eapply(open_other _ _ _ _ _ _ r);intros J h v more b at0 post miss;rewrite other_ren;eapply other_intro;[exact b| |exact post|exact miss].
 do 5 (apply and_intro;[EAProofTactics.ProjectField.field at0|]);eapply ArithmeticFusedPathClosure.compose;[EAProofTactics.ProjectField.field at0|moved more rest ArithmeticDevelopedQueryPath.path_ren].
Qed.
Definition tracking p n t l x y:=Or(kids p x y n t l)(other p x y(key n t l)).
(** At each parent vertex, keep both original paths or a nonselected physical beta with its remaining suffix. *)
Local Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun p _ n t l x y=>tracking p n t l x y)
 (fun p d n t l x y=>ltac:(unfold tracking;apply bounded_or;[unfold kids,ArithmeticDevelopedKeepRight.children;apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold fields,ArithmeticDevelopedKeepRight.fields;repeat first[apply ArithmeticDevelopedQueryPath.path_bounded|apply bounded_eq|apply bounded_and]|unfold other;apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold other_at,Not,selected,selected_parts,record,ArithmeticDevelopedKeepRight.crossing;repeat first[apply ArithmeticDevelopedQueryPath.path_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded|apply ArithmeticBoundedQuantifierBlocks.exists_bounded|apply bounded_eq|apply bounded_bot|apply bounded_imp|apply bounded_and]]))
 (fun p q d n t l x y E=>ltac:(unfold tracking;rewrite(ArithmeticDevelopedKeepRight.children_ext p q _ _ _ _ _ E),(other_ext p q _ _ _ E);reflexivity))
 (fun p d n t l x y f=>ltac:(unfold tracking;cbn[rename_formula];rewrite ArithmeticDevelopedKeepRight.children_ren,other_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l x y f=>ltac:(unfold tracking;cbn[subst_formula];rewrite ArithmeticDevelopedKeepRight.children_sub,other_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Local Lemma tracking_ren p n t l x y f:rename_formula f(tracking p n t l x y)=tracking(ren f p)(rn f n)(rn f t)(rn f l)(rn f x)(rn f y).
Proof. apply (ArithmeticRankedOccurrenceInduction.test_rename motive p Zero n t l x y f). Qed.
Local Abbreviation raw v:=(app(v 1)(v 2)). Local Abbreviation stamp v:=(tag(v 5)(v 3)(v 4)).
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Lemma valid_ren p f:rename_formula f(ready p)=ready(ren f p).
Proof.
 rewrite ArithmeticLiftedPassAgreementEffects.valid_ren.
 assert(H:forall i,ren f(grid p)i=grid(ren f p)i).
 {destruct i as [|[|[|[|[|i]]]]];[apply ArithmeticLiftedPassStorage.size_ren|reflexivity|reflexivity|reflexivity|reflexivity|apply ArithmeticLiftedPassStorage.bound_ren]. }
 unfold ArithmeticLiftedPassAgreementEffects.valid,ArithmeticLiftedPassConstructors.tables;rewrite !H;reflexivity.
Qed.
Local Lemma cast_path G p x y z (e:derives G(Eq y z))(route:derives G(hist p x y)):derives G(hist p x z).
Proof.
 pose(tr:=eq_subst G y z(hist(ren S p)(shift_term x)(Var 0))e).
 unfold inst in tr;rewrite !ArithmeticDevelopedQueryPath.path_sub,!instantiate_shift_term in tr.
 match type of tr with derives _ (hist ?a _ _)->derives _ (hist ?b _ _)=>rewrite
 (ArithmeticDevelopedQueryPath.path_ext a p _ _ (fun k=>instantiate_shift_term _ _)),
 (ArithmeticDevelopedQueryPath.path_ext b p _ _ (fun k=>instantiate_shift_term _ _))in tr end.
 exact(tr route).
Qed.
Local Lemma parent_pass G p n t l u a (fit:bds G p n t l)(after:derives G(now p n u a))(edge:derives G(ArithmeticLiftedPassRows.edge p n t l u a)):
 derives G(hist p(key n t l)(key n u a)).
Proof.
 destruct fit as [[bn bt]bl];destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ after)as [[_ bu]ba].
 pose(s:=fun i=>nth i [n;t;l;Zero;u;a;Zero]Zero).
 eapply(ArithmeticDevelopedQueryPath.one G p s false);[intros k hk;unfold s;do 7(destruct k as [|k];[first[assumption|apply zero]|]);lia|exact(and_intro _ _ _ edge after)].
Qed.
Local Lemma rebase G p x y z n t l (fit:bds G p n t l)(parent:derives G(hist p x(key n t l)))(data:derives G(kids p z y n t l)):
 derives G(kids p x y n t l).
Proof.
 destruct fit as [[_ bt]bl];eapply(ArithmeticDevelopedKeepRight.open_children _ _ _ _ _ _ _ _ data);intros J h v more c.
 rewrite ArithmeticDevelopedKeepRight.children_ren.
 eapply(ArithmeticDevelopedKeepRight.pack J(ren h p)(rn h x)(rn h y)_ _ _ (v 0)(v 1)(v 2)(v 3)(v 4));
 [exact(and_left _ _ _ c)|exact(and_left _ _ _ (and_right _ _ _ c))|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bt)|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bl)|pose proof(more _ parent)as path;rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in path;exact path|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ c)))].
Qed.

(** One selected physical beta restores both paths with their original sources.
    The constructor supplies the copy, the projected right edge and its output. *)
Theorem across_beta G p x y v (mp:derives G(bank p))(table:derives G(ready p))
 (before:bds G p(v 0)(raw v)(stamp v))(after:derives G(now p(v 0)(v 12)(v 13)))
 (row:derives G(record p x y(key(v 0)(v 12)(v 13))v))
 (hit:derives G(selected(p 11)(p 12)(v 11))):derives G(kids p x y(v 0)(v 12)(v 13)).
Proof.
 pose(tail0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row)))).
 pose(parent:=ArithmeticFusedPathClosure.compose _ _ _ _ _ _ (and_left _ _ _ row)(parent_pass G p _ _ _ _ _ before after(and_left _ _ _ tail0))).
 pose(src:=ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ before).
 eapply(rebase G p x y(key(v 0)(v 12)(v 13))_ _ _ (ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ after)parent).
 eapply(open_selected G p(v 11)_ hit);intros J h f a more body chosen.
 rewrite ArithmeticDevelopedKeepRight.children_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply(ArithmeticDevelopedBetaCrossing.resume_after_beta J(ren h p)(rn h x)(rn h y)(rn h(key(v 0)(v 12)(v 13)))(ren h v)f a).
 - moved more mp ArithmeticUniformStampObservers.models_ren.
 - moved more table valid_ren.
 - moved more row ArithmeticDevelopedKeepRight.crossing_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src).
 - moved more after ArithmeticDevelopedObservedNode.now_ren.
 - exact body.
 - exact chosen.
Qed.
Local Abbreviation source:=ArithmeticLiftedPassProgram.source. Local Abbreviation old:=ArithmeticLiftedPassProgram.old.
Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations. Local Abbreviation keep:=ArithmeticLiftedPassProgram.Keep.
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Lemma normalize_input G p x y s a v (fit:room G p s)(incoming:derives G(fields p x y(s 0)(s 1)(s 2)a))
 (en:derives G(Eq(v 0)(s 0)))(et:derives G(Eq(raw v)(s 1)))(em:derives G(Eq(stamp v)(s 2))):
 (bds G p(v 0)(raw v)(stamp v)*derives G(hist p x(key(v 0)(raw v)(stamp v)))*
  derives G(hist p y(key(v 0)(v 2)(v 4))))%type.
Proof.
 pose(raw0:=transitivity _ _ _ _ et(and_left _ _ _ incoming)).
 pose(mark0:=transitivity _ _ _ _ em(and_left _ _ _ (and_right _ _ _ incoming))).
 pose(child:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw0).
 pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark0)).
 split;[split|].
 - repeat split;first[exact(left_equality _ _ _ _ (symmetry _ _ _ en)(fit 0 ltac:(lia)))|
     exact(left_equality _ _ _ _ (symmetry _ _ _ et)(fit 1 ltac:(lia)))|
     exact(left_equality _ _ _ _ (symmetry _ _ _ em)(fit 2 ltac:(lia)))].
 - eapply cast_path;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ incoming)))];key_eqs.
 - eapply cast_path;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ incoming)))];key_eqs.
Qed.
Local Lemma named_post G p s n u a (en:derives G(Eq n(s 0)))(eu:derives G(Eq u(s 4)))(el:derives G(Eq a(s 5)))
 (physical:derives G(pass p s)):derives G(now p n u a).
Proof.
 eapply(ArithmeticUniformSweepInduction.move G ArithmeticDevelopedOffsetFrame.observed_motive p (s 0)(s 4)(s 5)Zero Zero Zero n u a Zero Zero Zero);
 [apply symmetry;exact en|apply symmetry;exact eu|apply symmetry;exact el|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(and_right _ _ _ physical)].
Qed.
Local Lemma on_keep G p x y hd v (mp:derives G(bank p))(b:bds G p(v 0)(raw v)(stamp v))
 (pr:derives G(hist p x(key(v 0)(raw v)(stamp v))))(cr:derives G(hist p y(key(v 0)(v 2)(v 4))))
 (data:derives G(obs(grid p)(keep hd)v))(out:derives G(now p(v 0)(dest(keep hd)v)(label(keep hd)v)))
 (edge:derives G(ArithmeticLiftedPassRows.edge p(v 0)(raw v)(stamp v)(dest(keep hd)v)(label(keep hd)v))):
 derives G(kids p x y(v 0)(dest(keep hd)v)(label(keep hd)v)).
Proof.
 destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ out)as [[_ bt]bl].
 eapply(ArithmeticDevelopedKeepRight.pack G p x y _ _ _ (rigid hd(v 7)(v 11))(v 8)(v 5)(v 9)(v 10));
 [apply eq_reflexivity|apply eq_reflexivity|exact bt|exact bl|eapply ArithmeticFusedPathClosure.compose;[exact pr|eapply parent_pass;eassumption]|
 exact(ArithmeticFusedPathClosure.compose _ _ _ _ _ _ cr(ArithmeticDevelopedKeepRight.keep_edge _ _ _ _ mp b data out))].
Qed.
Local Lemma this_beta G p x y v
 (pr:derives G(hist p x(key(v 0)(raw v)(stamp v))))(cr:derives G(hist p y(key(v 0)(v 2)(v 4))))
 (data:derives G(obs(grid p)beta v))(out:derives G(now p(v 0)(v 12)(v 13)))
 (edge:derives G(ArithmeticLiftedPassRows.edge p(v 0)(raw v)(stamp v)(v 12)(v 13))):
 derives G(record p x y(key(v 0)(v 12)(v 13))v).
Proof.
 destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ out)as [[bn bt]bl].
 apply and_intro;[exact pr|apply and_intro;[exact cr|apply and_intro;[exact(and_left _ _ _ data)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ data))|apply and_intro;[exact edge|]]]]].
  apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption.
Qed.
Local Lemma on_beta G p x y v (mp:derives G(bank p))(table:derives G(ready p))(b:bds G p(v 0)(raw v)(stamp v))
 (pr:derives G(hist p x(key(v 0)(raw v)(stamp v))))(cr:derives G(hist p y(key(v 0)(v 2)(v 4))))
 (vfit:forall i,i<18->derives G(Le(v i)(width p)))
 (data:derives G(obs(grid p)beta v))(out:derives G(now p(v 0)(v 12)(v 13)))
 (edge:derives G(ArithmeticLiftedPassRows.edge p(v 0)(raw v)(stamp v)(v 12)(v 13))):
 derives G(tracking p(v 0)(v 12)(v 13)x y).
Proof.
 pose(r:=this_beta G p x y v pr cr data out edge).
 eapply or_elim;[exact(classical G(selected(p 11)(p 12)(v 11)))|apply or_left|apply or_right].
 - destruct b as [[a0 a1]a2];eapply across_beta;[apply under;exact mp|apply under;exact table|repeat split;apply under;assumption|apply under;exact out|apply under;exact r|apply here].
 - eapply other_intro;[intros i h;apply under,vfit;exact h|apply under;exact r|apply under;exact out|apply here].
Qed.
Local Lemma on_row G p x y s a k v (mp:derives G(bank p))(table:derives G(ready p))(fit:room G p s)
 (op:derives G(pass p s))(incoming:derives G(fields p x y(s 0)(s 1)(s 2)a))
 (vfit:forall i,i<ArithmeticLiftedPassProgram.arity k->derives G(Le(v i)(width p)))
 (en:derives G(Eq(v 0)(s 0)))(et:derives G(Eq(source k v)(s 1)))(el:derives G(Eq(old k v)(s 2)))
 (eu:derives G(Eq(dest k v)(s 4)))(em:derives G(Eq(label k v)(s 5)))(data:derives G(obs(grid p)k v)):
 derives G(tracking p(s 0)(s 4)(s 5)x y).
Proof.
 pose(raw0:=transitivity _ _ _ _ et(and_left _ _ _ incoming)).
 destruct k as [[]|[]|hd|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact raw0];discriminate].
 all: destruct(normalize_input G p x y s a v fit incoming en et el)as [[b pr]cr];
 pose(after:=named_post G p s _ _ _ en eu em op).
 all: eapply(ArithmeticUniformSweepInduction.move G motive p Zero (v 0)_ _ x y Zero(s 0)(s 4)(s 5)x y);
 [apply eq_reflexivity|exact en|exact eu|exact em|apply eq_reflexivity|apply eq_reflexivity|].
 - apply or_left;eapply(on_keep G p x y hd v mp b pr cr data after).
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ op)];eqs.
 - eapply(on_beta G p x y v mp table b pr cr vfit data after).
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ op)];eqs.
Qed.
Local Lemma pass_fields G p x y s a (mp:derives G(bank p))(table:derives G(ready p))(fit:room G p s)
 (op:derives G(pass p s))(incoming:derives G(fields p x y(s 0)(s 1)(s 2)a)):
 derives G(tracking p(s 0)(s 4)(s 5)x y).
Proof.
 eapply(ArithmeticLiftedPassCases.invert_bounded G(grid p)(s 0)(s 1)(s 2)(s 4)(s 5));[exact(and_left _ _ _ table)|exact(and_left _ _ _ op)|].
 intros J f more k v bound_v en et el eu em rows;rewrite tracking_ren.
 eapply(on_row J(ren f p)(rn f x)(rn f y)(ren f s)(ren f a)k v).
 - moved more mp ArithmeticUniformStampObservers.models_ren.
 - moved more table valid_ren.
 - exact(ArithmeticDevelopedOffsetSpine.move_room _ _ _ _ _ more fit).
 - moved more op ArithmeticDevelopedQueryPath.pass_ren.
 - moved more incoming ArithmeticDevelopedKeepRight.fields_ren.
 - intros i b;rewrite <-width_ren;exact(bound_v i b).
 - exact en.
 - exact et.
 - exact el.
 - exact eu.
 - exact em.
 - assert(H:forall i,ren f(grid p)i=grid(ren f p)i).
   {destruct i as [|[|[|[|[|i]]]]];[apply ArithmeticLiftedPassStorage.size_ren|reflexivity|reflexivity|reflexivity|reflexivity|apply ArithmeticLiftedPassStorage.bound_ren]. }
   destruct k;unfold obs,ArithmeticLiftedPassCases.observations,ArithmeticLiftedPassConstructors.first,ArithmeticLiftedPassConstructors.second,
    ArithmeticLiftedPassConstructors.seen,ArithmeticLiftedPassConstructors.actual_copy,ArithmeticLiftedPassConstructors.beta_op in rows|-*;rewrite ?H in rows;exact rows.
Qed.
Local Lemma pass_step G p x y s (mp:derives G(bank p))(table:derives G(ready p))(fit:room G p s)
 (op:derives G(pass p s))(old0:derives G(kids p x y(s 0)(s 1)(s 2))):
 derives G(tracking p(s 0)(s 4)(s 5)x y).
Proof.
 eapply(ArithmeticDevelopedKeepRight.open_children _ _ _ _ _ _ _ _ old0);intros J f v more prev;rewrite tracking_ren.
 eapply(pass_fields J(ren f p)(rn f x)(rn f y)(ren f s)v);
 [moved more mp ArithmeticUniformStampObservers.models_ren|moved more table valid_ren|
 exact(ArithmeticDevelopedOffsetSpine.move_room _ _ _ _ _ more fit)|moved more op ArithmeticDevelopedQueryPath.pass_ren|exact prev].
Qed.
Local Lemma advance G p x y s bit(mp:derives G(bank p))(table:derives G(ready p))(fit:room G p s)
 (op:derives G(ArithmeticDevelopedPathInvariant.motion p s bit))(prev:derives G(tracking p(s 0)(s 1)(s 2)x y)):
 derives G(tracking p(ArithmeticDevelopedPathInvariant.depth s bit)(s 4)(ArithmeticDevelopedPathInvariant.label s bit)x y).
Proof.
 destruct bit;cbn[ArithmeticDevelopedPathInvariant.depth ArithmeticDevelopedPathInvariant.label ArithmeticDevelopedPathInvariant.motion]in *.
 - eapply or_elim;[exact prev|apply or_left;eapply ArithmeticDevelopedKeepRight.step;[apply under;exact mp|intros i h;apply under,fit;exact h|apply under;exact op|apply here]|].
   apply or_right;eapply append_other;[apply here|apply under;exact(ArithmeticDevelopedQueryPath.one _ _ s true fit op)].
 - eapply or_elim;[exact prev|eapply pass_step;[apply under;exact mp|apply under;exact table|intros i h;apply under,fit;exact h|apply under;exact op|apply here]|].
   apply or_right;eapply append_other;[apply here|apply under;exact(ArithmeticDevelopedQueryPath.one _ _ s false fit op)].
Qed.
(** Induct on the original bounded physical reachability relation. A selected
    beta restores the invariant in the same induction as a Keep or an offset. *)
Theorem along G p x y n t l m u a
 (mp:derives G(bank p))(table:derives G(ready p))(src:bds G p n t l)(dst:bds G p m u a)
 (path:derives G(hist p(key n t l)(key m u a)))(start:derives G(kids p x y n t l)):
 derives G(tracking p m u a x y).
Proof.
 eapply(ArithmeticDevelopedPathInvariant.along G motive p x y _ _ _ _ _ _ src dst path);[apply or_left;exact start|].
 intros J f one K h s bit more fit op prev.
 pose proof(one _ mp)as M;rewrite ArithmeticUniformStampObservers.models_ren in M.
 pose proof(one _ table)as V;rewrite valid_ren in V.
 eapply(advance K(ren h(ren f p))_ _ s bit);[moved more M ArithmeticUniformStampObservers.models_ren|moved more V valid_ren|exact fit|exact op|exact prev].
Qed.
Local Lemma named_children G p parent child n f x g l b (held:derives G(kids p parent child n(app f x)(tag g l b))):
 (derives G(hist p parent(key n(app f x)(tag g l b)))*derives G(hist p child(key n x b)))%type.
Proof.
 split;eapply(ArithmeticDevelopedKeepRight.open_children _ _ _ _ _ _ _ _ held);intros J h v more data;
 rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 - pose(route:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)));exact route.
 - pose(t:=and_left _ _ _ data);rewrite ArithmeticBinaryConstructors.binary_rename in t.
   pose(a:=and_left _ _ _ (and_right _ _ _ data));rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in a.
   pose(value:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ t).
   pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ a)).
   eapply cast_path;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))];key_eqs.
Qed.
Local Lemma original_children G p n f x g l b (src:bds G p n(app f x)(tag g l b)):
 derives G(kids p(key n(app f x)(tag g l b))(key n x b)n(app f x)(tag g l b)).
Proof.
 destruct(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ src)as [[_ xt]xb];destruct src as [[dn dt]da].
 eapply(ArithmeticDevelopedKeepRight.pack G p _ _ n(app f x)(tag g l b)f x g l b);try apply eq_reflexivity;try assumption;
 apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption.
Qed.
Theorem at_application G p n f x g l b m F X h L B (mp:derives G(bank p))(table:derives G(ready p))
 (src:bds G p n(app f x)(tag g l b))(dst:bds G p m(app F X)(tag h L B))
 (way:derives G(hist p(key n(app f x)(tag g l b))(key m(app F X)(tag h L B)))):
 derives G(Or(hist p(key n x b)(key m X B))(other p(key n(app f x)(tag g l b))(key n x b)(key m(app F X)(tag h L B)))).
Proof.
 pose(start:=original_children G p n f x g l b src).
 pose(result:=along G p _ _ _ _ _ _ _ _ mp table src dst way start).
 eapply or_elim;[exact result|apply or_left|apply or_right,here].
 exact(snd(named_children _ p _ _ m F X h L B (here _ _))).
Qed.
(** A supplied finite history chooses its own local witnesses even when two
    different histories have the same endpoints. The index counts only root
    beta substitutions. No upper bound or strictly decreasing term is supplied. *)
Inductive itinerary (G:list formula)(p:fs):nat->term->term->term->term->term->term->Type:=
| stopped n t l:itinerary G p 0 n t l n t l
| shifted k s m u a:
  room G p s->derives G(ArithmeticDevelopedQueryPath.shift p s)->
  itinerary G p k(s 3)(s 4)(s 2)m u a->itinerary G p k(s 0)(s 1)(s 2)m u a
| retained k hd v m u a:
  bds G p(v 0)(raw v)(stamp v)->derives G(obs(grid p)(keep hd)v)->
  derives G(now p(v 0)(dest(keep hd)v)(label(keep hd)v))->
  derives G(ArithmeticLiftedPassRows.edge p(v 0)(raw v)(stamp v)(dest(keep hd)v)(label(keep hd)v))->
  itinerary G p k(v 0)(dest(keep hd)v)(label(keep hd)v)m u a->itinerary G p k(v 0)(raw v)(stamp v)m u a
| replaced k v m u a:
  bds G p(v 0)(raw v)(stamp v)->derives G(obs(grid p)beta v)->derives G(now p(v 0)(v 12)(v 13))->
  derives G(ArithmeticLiftedPassRows.edge p(v 0)(raw v)(stamp v)(v 12)(v 13))->
  derives G(selected(p 11)(p 12)(v 11))->
  itinerary G p k(v 0)(v 12)(v 13)m u a->itinerary G p (S k)(v 0)(raw v)(stamp v)m u a.
Theorem follow G p k n t l m u a (mp:derives G(bank p))(table:derives G(ready p))
 (path:itinerary G p k n t l m u a):forall parent child,
 derives G(kids p parent child n t l)->derives G(kids p parent child m u a).
Proof.
 induction path as [n t l|k s m u a fit offset path ih|k hd v m u a fit data post edge path ih|
                    k v m u a fit data post edge address path ih];intros parent child held.
 - exact held.
 - apply ih;eapply ArithmeticDevelopedKeepRight.step;[exact mp|exact fit|exact offset|exact held].
 - destruct(named_children G p parent child (v 0)(v 1)(v 2)(v 5)(v 3)(v 4)held)as [pr cr].
   exact(ih parent child(on_keep G p parent child hd v mp fit pr cr data post edge)).
 - destruct(named_children G p parent child (v 0)(v 1)(v 2)(v 5)(v 3)(v 4)held)as [pr cr].
   exact(ih parent child(across_beta G p parent child v mp table fit post(this_beta G p parent child v pr cr data post edge)address)).
Qed.
Theorem chosen_path G p k n f x g l b m F X h L B (mp:derives G(bank p))(table:derives G(ready p))
 (src:bds G p n(app f x)(tag g l b))(path:itinerary G p k n(app f x)(tag g l b)m(app F X)(tag h L B)):
 derives G(hist p(key n x b)(key m X B)).
Proof.
 pose(done0:=follow G p k _ _ _ _ _ _ mp table path _ _ (original_children G p n f x g l b src)).
 exact(snd(named_children G p _ _ m F X h L B done0)).
Qed.
(** This condition only tests the decoded address of actual, bounded physical
    beta records linking the two original sources to this destination. *)
Definition all_selected p x y e:=ArithmeticBoundedQuantifierBlocks.alls 18(width p)
 (Imp(record(ren(fun i=>18+i)p)(up 18 x)(up 18 y)(up 18 e)Var)
     (selected(up 18(p 11))(up 18(p 12))(Var 11))).
Theorem recurring G p x y e A (d:derives G(Or A(other p x y e)))(sel:derives G(all_selected p x y e)):derives G A.
Proof.
 eapply or_elim;[exact d|apply here|apply false_elim].
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18(width p));[|apply here].
 match goal with |-derives (?B::?J) _=>pose(c:=here J B)end.
 pose(all0:=ArithmeticBoundedQuantifierBlocks.fresh 18(width p)(other p x y e::G)_ (under G _ _ sel)).
 eapply imp_elim;[exact(and_right _ _ _ (and_right _ _ _ c))|eapply imp_elim;[apply under;exact all0|exact(and_left _ _ _ c)]].
Qed.
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation grant:=(ArithmeticDevelopedFilteredDeadline.grant ArithmeticFusedSelectedOperandLookup.motive).
Local Lemma carry G Q p n t l m u a i j (issued:derives G(span Q p n t l i j))(path:derives G(hist p(key n t l)(key m u a))):
 derives G(span Q p m u a i j).
Proof.
 apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros J f Z more small laws.
 pose proof(more _ path)as rest;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in rest.
 eapply ArithmeticFusedPathClosure.use_link;[exact(and_right _ _ _ (and_right _ _ _ rest))|exact small| |].
 - rewrite ArithmeticDevelopedQueryPath.condition_at;apply ArithmeticBoundedQuantifierBlocks.introduce.
   exact(and_right _ _ _ (ArithmeticBoundedQuantifierBlocks.fresh 7 _ J _ laws)).
 - eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact small|moved more issued ArithmeticFusedOccurrenceCopyQuerySpan.span_ren|exact laws].
Qed.
Theorem price_along G Q p n f x g l b m F X h L B i j (mp:derives G(bank p))(table:derives G(ready p))
 (src:bds G p n(app f x)(tag g l b))(dst:bds G p m(app F X)(tag h L B))
 (route:derives G(hist p(key n(app f x)(tag g l b))(key m(app F X)(tag h L B))))(seed:derives G(span Q p n x b i j)):
 derives G(Or(span Q p m X B i j)(other p(key n(app f x)(tag g l b))(key n x b)(key m(app F X)(tag h L B)))).
Proof.
 pose(result:=at_application G p n f x g l b m F X h L B mp table src dst route).
 eapply or_elim;[exact result|apply or_left;eapply carry;[apply under;exact seed|apply here]|apply or_right,here].
Qed.
Section Registered.
Context (G:list formula)(p:fs)(n f x g l b m F X h L B i j:term)
 (mp:derives G(bank p))(table:derives G(ready p))(src:bds G p n(app f x)(tag g l b))(dst:bds G p m(app F X)(tag h L B))
 (way:derives G(hist p(key n(app f x)(tag g l b))(key m(app F X)(tag h L B))))
 (Y:ArithmeticSelectedStampWitness.settings)(Z:term)(P:ArithmeticOffsetSubstitutionSetup.parameters)(w z:fs)
 (orig lab u a W ag ah D V ca cb book:term)
 (addr:derives G(Eq(p 29)book))(width0:derives G(Eq(p 30)(ArithmeticFusedSelectedQuerySource.cap Y w)))
 (booked:derives G(ArithmeticFusedSelectedIndexedTable.book Y Z P w book))
 (child:derives G(ArithmeticDevelopedRegisteredChildren.entry Y Z P w z orig lab u a W ag ah))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(z 4)u a n x b)
 (product:derives G(Eq W(binary TPi D V)))
 (grades:derives G(ArithmeticRankedLookupInterfaces.grades(ArithmeticSelectedStampWitness.obs Y)(z 0)(z 1)D V ca i cb j))
 (neutral:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true x))).
Local Notation parent:=(key n(app f x)(tag g l b)).
Local Notation original:=(key n x b).
Local Notation finish:=(key m(app F X)(tag h L B)).
Local Definition original_span:derives G(span grant p n x b i j).
Proof.
 destruct(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ src)as [[bn bt]ba].
 exact(ArithmeticFusedOccurrenceCopyShiftQuery.extract G grant p n x b i j bn bt ba
 (ArithmeticDevelopedBetaCrossing.at_original_row G Y Z P w p z orig lab u a W ag ah n x b D V ca i cb j book addr width0 booked child track product grades neutral)).
Qed.
Theorem from_registered:derives G(Or(span grant p m X B i j)(other p parent original finish)).
Proof.
 exact(price_along G grant p n f x g l b m F X h L B i j mp table src dst way original_span).
Qed.
(** For the unannotated reachability relation, this tests the eligible records
    between those endpoints, including their original right-child prefix. *)
Theorem selected_price (selection:derives G(all_selected p parent original finish)):derives G(span grant p m X B i j).
Proof. exact(recurring G p parent original finish _ from_registered selection). Qed.
(** A chosen finite history needs only its own local selection at each beta. *)
Theorem chosen_price k (path:itinerary G p k n(app f x)(tag g l b)m(app F X)(tag h L B)):
 derives G(span grant p m X B i j).
Proof. exact(carry G grant p n x b m X B i j original_span(chosen_path G p k _ _ _ _ _ _ _ _ _ _ _ _ mp table src path)). Qed.
(** The alternative retains the two issued prices at the actual last right
    input, ready for a proof with a different source or replacement address. *)
Theorem at_exception (v:fs)(encounter:derives G(record p parent original finish v)):
 derives G(span grant p(v 0)(v 2)(v 4)i j).
Proof. eapply carry;[exact original_span|exact(and_left _ _ _ (and_right _ _ _ encounter))]. Qed.
End Registered.
Theorem miss_at_application G p t f x (body:derives G(Eq t(app f x)))(miss:derives G(Not(selected(p 11)(p 12)t))):
 derives G(Not(pick(box p)Zero x)).
Proof. apply imp_intro;eapply imp_elim;[apply under;exact miss|eapply at_address;[apply under;exact body|apply here]]. Qed.
(** A path ending at an application started at an application. A physical
    beta is already an application at input; an offset preserves the root tag. *)
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Definition output_rule:ArithmeticRelativeArgumentPruning.plan Shift 3 TApp ArithmeticOffsetShiftProgram.program
 [ArithmeticOffsetShiftProgram.node_rule ArithmeticBinaryConstructors.AppNode].
Proof.
 do 5(eapply ArithmeticRelativeArgumentPruning.discard;[reflexivity|reflexivity|cbn;lia|]).
 apply ArithmeticRelativeArgumentPruning.keep,ArithmeticRelativeArgumentPruning.done.
Defined.
Local Lemma shift_input G W R T k d t F X
 (model:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)T(Succ W)))
 (step:derives G(ArithmeticOffsetShiftProgram.fact T(Succ W)k d t(app F X))):
 derives G(shape false t).
Proof.
 pose(hit:=ArithmeticRelativeHornCases.member_instance G ArithmeticOffsetShiftProgram.program W R(Succ W)T(Succ W)_ model(and_left _ _ _ step)(and_right _ _ _ step)).
 pose(pruned:=ArithmeticRelativeArgumentPruning.prune Shift 3 TApp _ _ output_rule G W R(Succ W)T(Succ W)[k;d;t;app F X]_ eq_refl hit).
 eapply ArithmeticRelativeHornCases.run;[|exact pruned];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry.
 eapply(ArithmeticRelativeHornArguments.argument _ (ArithmeticOffsetShiftProgram.node_rule ArithmeticBinaryConstructors.AppNode) R(Succ W)T(Succ W)Shift
 [Var 0;Var 1;app(Var 2)(Var 3);app(Var 4)(Var 5)][k;d;t;app F X] 2 eq_refl);apply here.
Qed.
Local Lemma offset_input G p k d t u (step:derives G(ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k d t u))(last:derives G(shape false u)):
 derives G(shape false t).
Proof.
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false u _ last);intros J h F X more value;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(more _ step)as op;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in op.
 pose(edge:=ArithmeticDevelopedOffsetFrame.rename_edge J(ren h p)(rn h k)(rn h d)(rn h t)(rn h u)(rn h t)(app F X)(eq_reflexivity _ _)value op).
 eapply(ArithmeticDevelopedNormalSupply.fresh J(ren h p));intros K z R Z Y U T ext0 bank0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(ext0 _ edge)as scoped;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren,ArithmeticBinaryConstructors.binary_rename in scoped.
 eapply shift_input;[exact(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ bank0)|].
 eapply ArithmeticFusedOccurrenceCopyOffsetEdge.read;[exact(ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ bank0)|
 exact(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ bank0)|exact(ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ bank0)|
 exact(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ bank0)|exact scoped].
Qed.
Local Lemma pass_input G p s (table:derives G(ready p))(op:derives G(pass p s))(last:derives G(shape false(s 4))):
 derives G(shape false(s 1)).
Proof.
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false(s 4)_ last);intros J h F X more value;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(more _ table)as tab;rewrite valid_ren in tab. pose proof(more _ op)as edge;rewrite ArithmeticDevelopedQueryPath.pass_ren in edge.
 eapply(ArithmeticLiftedPassCases.invert J(grid(ren h p))(rn h(s 0))(rn h(s 1))(rn h(s 2))(rn h(s 4))(rn h(s 5)));
 [exact(and_left _ _ _ tab)|exact(and_left _ _ _ edge)|].
 intros K z ext0 kind v en et el eu em cases;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(ext0 _ value)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose(shape0:=transitivity _ _ _ _ eu eq).
 destruct kind as [[]|[]|hd|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact shape0];discriminate].
 all:eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
Qed.
Local Definition nonapp:=ArithmeticRankedOccurrenceInduction.Motive(fun _ _ _ t _ _ _=>Not(shape false t))
 (fun _ _ _ _ _ _ _=>ltac:(apply bounded_imp;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|apply bounded_bot]))
 (fun _ _ _ _ _ _ _ _ _=>eq_refl)
 (fun _ _ _ t _ _ _ h=>ltac:(unfold Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;reflexivity))
 (fun _ _ _ t _ _ _ h=>ltac:(unfold Not;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub;reflexivity)).
Theorem application_before G p n t l m u a (table:derives G(ready p))(src:bds G p n t l)(dst:bds G p m u a)
 (route:derives G(hist p(key n t l)(key m u a)))(endpoint:derives G(shape false u)):derives G(shape false t).
Proof.
 eapply or_elim;[exact(classical G(shape false t))|apply here|apply false_elim].
 destruct src as [[bn bt]bl];destruct dst as [[bm bu]ba].
 match goal with |-derives (?H::G) _=>pose(K:=H::G);
 assert(start:bds K p n t l)by(repeat split;apply under;assumption);
 assert(stop:bds K p m u a)by(repeat split;apply under;assumption);
 pose(walk:=ArithmeticDevelopedPathInvariant.along K nonapp p Zero Zero n t l m u a start stop(under _ H _ route)(here G H))end.
 eapply imp_elim;[apply walk|apply under;exact endpoint].
 intros J f one I h s bit more fit op prior.
 change (derives I(Not(shape false(s 4))));apply imp_intro;eapply imp_elim;[apply under;exact prior|].
 destruct bit.
 - eapply offset_input;[apply under;exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))|apply here].
 - pose proof(one _ (under G (Not(shape false t)) _ table))as tab;rewrite valid_ren in tab.
   pose proof(more _ tab)as table0;rewrite valid_ren in table0.
   eapply pass_input;[apply under;exact table0|apply under;exact op|apply here].
Qed.
(** The recorded exception's own suffix forces an application at its beta
    output. The remaining two origins are literally different. *)
Theorem exception_origins G p parent child v m F X g L B (table:derives G(ready p))(dst:bds G p m(app F X)(tag g L B))
 (row:derives G(record p parent child(key m(app F X)(tag g L B))v))(post:derives G(now p(v 0)(v 12)(v 13))):
 derives G(Or(shape false(v 11))(And(pick(box p)Zero(v 11))(And(shape false(v 8))(And(Eq(v 12)(v 8))(Eq(v 13)(v 10)))))).
Proof.
 pose(suffix:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row))))).
 pose(out:=application_before G p(v 0)(v 12)(v 13)m(app F X)(tag g L B)table
  (ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ post)dst suffix(ArithmeticFusedOccurrenceCopyHead.shape_at G false _ F X(eq_reflexivity _ _))).
 exact(ArithmeticFusedOccurrenceCopyChoice.both_shapes G false(box p)Zero(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)(and_right _ _ _ table)
  (ArithmeticDevelopedBetaCrossing.at_crossing _ _ _ _ _ _ table row)out).
Qed.
End ArithmeticDevelopedSelectedCrossingInduction.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.at_address.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.open_other.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.across_beta.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.along.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.follow.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.chosen_path.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.chosen_price.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.at_application.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.recurring.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.price_along.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.from_registered.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.at_exception.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.miss_at_application.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.selected_price.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.application_before.
Print Assumptions ArithmeticDevelopedSelectedCrossingInduction.exception_origins.
