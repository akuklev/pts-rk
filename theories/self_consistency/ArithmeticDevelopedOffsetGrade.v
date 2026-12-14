(** The grade on a marked argument survives every registered binder offset. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerFacts ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticWitnessAssignments
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticPairDeductions ArithmeticDevelopedObservedNode ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver ArithmeticDevelopedQueryPath ArithmeticFusedOccurrenceCopyOffsetEdge
 ArithmeticOffsetGradeRecovery ArithmeticRankedGradeFunctionality ArithmeticFusedOccurrenceCopyTree ArithmeticFactTransport ArithmeticRankedOccurrenceInduction.
Module ArithmeticDevelopedOffsetGrade.
Import ArithmeticDevelopedObservedNode.ArithmeticDevelopedObservedNode ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition graded p n t l g:=ArithmeticBoundedQuantifierBlocks.exists_block 2(rank p)(atom0(ren(fun k=>2+k)p)(up 2 n)(up 2 t)(up 2 l)(Var 1)(up 2 g)(Var 0)).
Lemma graded_ext p q n t l g(E:forall k,p k=q k):graded p n t l g=graded q n t l g.
Proof. unfold graded;assert(v:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite v;f_equal;apply atom_ext;intro k;unfold ren;rewrite E;reflexivity. Qed.
Lemma graded_ren p n t l g f:rename_formula f(graded p n t l g)=graded(ren f p)(rn f n)(rn f t)(rn f l)(rn f g).
Proof. unfold graded;rewrite block_rename,atom_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply atom_ext;intro k;apply up_rename. Qed.
Lemma graded_sub p n t l g f:subst_formula f(graded p n t l g)=graded(sub f p)(st f n)(st f t)(st f l)(st f g).
Proof. unfold graded;rewrite block_subst,atom_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply atom_ext;intro k;apply lifted_up. Qed.
Lemma graded_bounded p n t l g:bounded(graded p n t l g).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticCheckerFacts.fact_bounded. Qed.
Definition introduce_grade G p d n t l g h (E:derives G(entry(pars p)d n t l g h)):derives G(graded p n t l g).
Proof.
 pose(s:=fun k=>nth k[h;d]Zero). pose(fld:=fun k=>ArithmeticRankedCompactRows.field G(pars p)d n t l g h k E).
 eapply(ArithmeticWitnessAssignments.witnesses G 2(rank p)_ s);[intros [|[|[|k]]] H;first[exact(fld 5)|exact(fld 0)|lia]|].
 rewrite atom_sub,!assign_up,(atom_ext _ p _ _ _ _ _ _ (fun k=>assign_up 2 s(p k)));exact E.
Defined.
Definition open_grade G p n t l g X (E:derives G(graded p n t l g))
 (go:forall J f d h,ext G J f->derives J(entry(pars(ren f p))d(rn f n)(rn f t)(rn f l)(rn f g)h)->derives J(rename_formula f X)):derives G X.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact E];unfold raise;eapply(go _ (fun k=>2+k)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation off:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation bank:=ArithmeticRankedRedexCases.model_at.

Lemma one G W p d n t l g h k amount m u e v b (model:derives G(models p))
 (checker:derives G(bank W))(before:derives G(entry W d n t l g h))(after:derives G(atom0 p m u l e v b))
 (offset:derives G(off p k amount t u)):derives G(Eq g v).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U T more store.
 pose proof(more _ model)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
 pose proof(more _ checker)as bk;unfold bank in bk;rewrite ArithmeticRankedRedexProgram.model_rename in bk.
 pose proof(more _ before)as src;unfold entry in src;rewrite ArithmeticRankedRedexProgram.fact_rename in src. pose proof(more _ after)as dst;rewrite atom_ren in dst.
 pose proof(more _ offset)as es;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in es.
 pose(P:=ren f p).
 pose(act:=ArithmeticFusedOccurrenceCopyOffsetEdge.read J P _ _ _ _ Y U
   (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ store)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ store)
   (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ store)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ store)es).
 pose(sc:=ArithmeticDevelopedNormalObserver.scope J P R Z Y U T _ _ _ _ _ _ store md dst).
 eapply(ArithmeticOffsetGradeRecovery.offset_grade J(ren f W)(pars P));[exact bk|exact src|
   eapply and_left;eapply and_right;exact md|exact dst|exact(ArithmeticDevelopedNormalObserver.source_raw _ _ _ _ _ _ _ store)|
   exact(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ store)|exact act|exact sc].
Qed.

Lemma advance G p s g (model:derives G(models p))(edge:derives G(shift p s))
 (earned:derives G(graded p(s 0)(s 1)(s 2)g)):derives G(graded p(s 3)(s 4)(s 2)g).
Proof.
 eapply(open_grade _ _ _ _ _ _ _ earned);intros J f d h move0 src;rewrite graded_ren.
 pose proof(move0 _ edge)as e;rewrite ArithmeticDevelopedQueryPath.shift_ren in e.
 pose(P:=ren f p);pose(S:=ren f s);pose(op:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ e))).
 pose proof(move0 _ model)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
 eapply(ArithmeticDevelopedObservedNode.open_node J P(S 3)(S 4)(S 2)_
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ e))));intros K z E V B more dst;rewrite graded_ren.
 change(derives J(atom0 P(S 0)(S 1)(S 2)d(rn f g)h))in src.
 pose proof(more _ src)as src0;rewrite atom_ren in src0.
 pose proof(more _ op)as op0;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in op0.
 pose proof(more _ md)as md0;rewrite ArithmeticUniformStampObservers.models_ren in md0.
 pose(same:=one K(pars(ren z P))(ren z P)_ _ _ _ _ _ _ _ _ _ _ _ _ md0 (and_left _ _ _ (and_right _ _ _ md0)) src0 dst op0).
 apply(introduce_grade K(ren z P)E _ _ _ _ B);eapply ArithmeticFactTransport.transport;[|exact dst];
  repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact same].
Qed.

(** The first physical offset may start in a different checker's original
    table. Before this shift the vertex is the source itself. *)
Definition anchored p (_:term) n t l start g:=Or(Eq(vertex n t l)start)(graded p n t l g).
Definition anchor_motive:=ArithmeticRankedOccurrenceInduction.Motive anchored
 (fun _ _ _ _ _ _ _=>bounded_or _ _ (bounded_eq _ _)(graded_bounded _ _ _ _ _))
 (fun p q d n t l x g E=>ltac:(unfold anchored;rewrite(graded_ext p q _ _ _ _ E);reflexivity))
 (fun p d n t l x g f=>ltac:(unfold anchored;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,graded_ren;reflexivity))
 (fun p d n t l x g f=>ltac:(unfold anchored;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_sub,graded_sub;reflexivity)).
Import EAProofTactics.TransportLift.
Local Lemma at_vertex G W cap n t l m u a g h (same:derives G(Eq(vertex m u a)(vertex n t l)))
 (src:derives G(entry W cap n t l g h)):derives G(entry W cap m u a g h).
Proof.
 pose(pair:=ArithmeticPairDeductions.second _ _ _ _ _ same).
 pose(depth:=ArithmeticPairDeductions.first _ _ _ _ _ same).
 pose(subject:=ArithmeticPairDeductions.first _ _ _ _ _ pair).
 pose(stamp:=ArithmeticPairDeductions.second _ _ _ _ _ pair).
 eapply ArithmeticFactTransport.transport;[|exact src];
   repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticEquality.symmetry;assumption].
Qed.

Lemma first_offset G W p cap s n t l g h (md:derives G(models p))(ck:derives G(bank W))
 (src:derives G(entry W cap n t l g h))(same:derives G(Eq(vertex(s 0)(s 1)(s 2))(vertex n t l)))
 (edge:derives G(shift p s)):derives G(graded p(s 3)(s 4)(s 2)g).
Proof.
 unfold bank in ck;unfold entry in src.
 pose proof(at_vertex G W cap n t l(s 0)(s 1)(s 2)g h same src)as raw;unfold entry in raw.
 pose(op:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge))).
 eapply(open_node G p(s 3)(s 4)(s 2)_ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge))));
   intros J f d v b move0 dst;rewrite graded_ren.
 pose(agree:=one J(ren f W)(ren f p)(rn f cap)(rn f(s 0))(rn f(s 1))(rn f(s 2))(rn f g)(rn f h)
   (rn f(s 5))(rn f(s 6))(rn f(s 3))(rn f(s 4))d v b
   ltac:(lift move0 md ArithmeticUniformStampObservers.models_ren)
   ltac:(unfold bank;lift move0 ck ArithmeticRankedRedexProgram.model_rename)
   ltac:(lift move0 raw ArithmeticRankedRedexProgram.fact_rename)dst
   ltac:(lift move0 op ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren)).
 apply(introduce_grade J(ren f p)d _ _ _ _ b);eapply ArithmeticFactTransport.transport;[|exact dst];
   repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact agree].
Qed.

Lemma anchored_step G W p cap n t l g h (md:derives G(models p))(ck:derives G(bank W))
 (src:derives G(entry W cap n t l g h)):
 ArithmeticDevelopedOffsetInduction.advances G anchor_motive p(vertex n t l)g.
Proof.
 unfold bank in ck;unfold entry in src.
 intros J f s move0 limits edge prior.
 change(derives J(anchored(ren f p)Zero(s 0)(s 1)(s 2)(rn f(vertex n t l))(rn f g)))in prior.
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in prior;apply or_right.
 eapply or_elim;[exact prior| |].
 - eapply(first_offset _ (ren f W)(ren f p)(rn f cap)s(rn f n)(rn f t)(rn f l)(rn f g)(rn f h));
   [apply under;lift move0 md ArithmeticUniformStampObservers.models_ren|
    apply under;unfold bank;lift move0 ck ArithmeticRankedRedexProgram.model_rename|
    apply under;unfold entry;lift move0 src ArithmeticRankedRedexProgram.fact_rename|apply here|apply under;exact edge].
 - eapply advance;[apply under;lift move0 md ArithmeticUniformStampObservers.models_ren|apply under;exact edge|apply here].
Qed.

Theorem from_foreign G W p cap n t l g h m u a e v b (md:derives G(models p))(ck:derives G(bank W))
 (src:derives G(entry W cap n t l g h))(dst:derives G(atom0 p m u a e v b))
 (fit:bounds G p n t l)(route:derives G(path p(vertex n t l)(vertex m u a))):derives G(Eq g v).
Proof.
 unfold bank in ck;unfold entry in src.
 pose(bound:=ArithmeticRankedCompactRows.field G(pars p)e m u a v b).
 eapply or_elim.
 - eapply(ArithmeticDevelopedOffsetInduction.along G anchor_motive p(vertex n t l)g n t l m u a);
   [exact fit|repeat split;first[exact(bound 1 dst)|exact(bound 2 dst)|exact(bound 3 dst)]|exact route|apply or_left,eq_reflexivity|].
   intros J f move0;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
   eapply(anchored_step J(ren f W)(ren f p)(rn f cap)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h));
    [lift move0 md ArithmeticUniformStampObservers.models_ren|unfold bank;lift move0 ck ArithmeticRankedRedexProgram.model_rename|
     unfold entry;lift move0 src ArithmeticRankedRedexProgram.fact_rename].
 - pose(raw:=at_vertex _ W cap n t l m u a g h(here _ _)(under _ _ _ src)).
   eapply(ArithmeticRankedGradeFunctionality.unique _ W(pars p));[apply under;exact ck|apply under;eapply and_left;eapply and_right;exact md|exact raw|apply under;exact dst].
 - eapply(open_grade _ p m u a g _ (here _ _));intros J f D H move0 actual.
   assert(mv:ext G J f)by(intros A pf;apply move0,under;exact pf).
   pose proof(mv _ md)as md0;rewrite ArithmeticUniformStampObservers.models_ren in md0.
   pose(mw:=and_left _ _ _ (and_right _ _ _ md0)).
   eapply(ArithmeticRankedGradeFunctionality.unique _ (pars(ren f p))(pars(ren f p)));[exact mw|exact mw|exact actual|lift mv dst atom_ren].
Qed.
Definition from_signed G W p n t l g h m u a e v b:=
 from_foreign G W p Zero n t l g h m u a e v b.
Theorem compare_at G p d n t l g h m u a e v b (model:derives G(models p))
 (src:derives G(atom0 p n t l d g h))(dst:derives G(atom0 p m u a e v b))
 (route:derives G(path p(vertex n t l)(vertex m u a))):derives G(Eq g v).
Proof.
 pose(bound:=ArithmeticRankedCompactRows.field G(pars p)d n t l g h).
 eapply(from_foreign G(pars p)p d n t l g h m u a e v b);
 [exact model|eapply and_left;eapply and_right;exact model|exact src|exact dst|
  exact(pair(pair(bound 1 src)(bound 2 src))(bound 3 src))|exact route].
Qed.
End ArithmeticDevelopedOffsetGrade.
Print Assumptions ArithmeticDevelopedOffsetGrade.compare_at.
Print Assumptions ArithmeticDevelopedOffsetGrade.from_signed.
Print Assumptions ArithmeticDevelopedOffsetGrade.from_foreign.
