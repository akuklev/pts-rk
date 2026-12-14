(** The retained application carries the two marked endpoints of its right
    sweep. Follow that child on a chronological route up to the first beta
    which can replace the whole application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticRankedRedexProgram
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticRankedOccurrenceInduction ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedQueryPath ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedFirstFiring EAProofTactics ArithmeticClauseAssignments ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticUniformSweepSite ArithmeticLiftedPassStorage ArithmeticLiftedPassSupply ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticUniformStampObservers ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticFusedPathClosure ArithmeticDevelopedPathInvariant ArithmeticDevelopedObservedNode ArithmeticDevelopedOffsetFrame ArithmeticDevelopedOffsetApplication ArithmeticDevelopedOffsetChildren ArithmeticDevelopedOffsetSpine ArithmeticUniformSweepInduction ArithmeticDevelopedKeptFiring ArithmeticDevelopedPrefixSweep ArithmeticDevelopedSelectedBody ArithmeticDevelopedNormalMarkedPass ArithmeticDevelopedFiringApplication ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyRequests ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStructural ArithmeticUniformSweep ArithmeticScopeViews ArithmeticInductionSyntax ArithmeticFusedOccurrenceCopyUniform ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredBeta ArithmeticParallelPassObservation ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticFusedSymbolicSweepErasure ArithmeticUniformSweepChildren ArithmeticUniformSweepProvenance ArithmeticUniformSweepWitness ArithmeticLiftedPassFunctionality ArithmeticLiftedPassAgreementEffects ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup ArithmeticDevelopedUnchangedDepth ArithmeticMaximumFunctionality ArithmeticAdditionCancellation ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedPrefixedSpineFrame ArithmeticWorkerBodyParallelProgram ArithmeticTreeDeductions ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply.
Module ArithmeticDevelopedKeepRight.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation hist:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Definition fields p i j n t l (s:fs):=And(Eq t(app(s 0)(s 1)))(And(Eq l(tag(s 2)(s 3)(s 4)))
 (And(hist p i(key n t l))(hist p j(key n(s 1)(s 4))))).
Definition children p i j n t l:=exists_block 5(rank p)(fields(ren(fun k=>5+k)p)(up 5 i)(up 5 j)(up 5 n)(up 5 t)(up 5 l)Var).
Lemma fields_ext p q i j n t l s v(E:forall k,p k=q k)(H:forall k,k<5->s k=v k):fields p i j n t l s=fields q i j n t l v.
Proof. unfold fields;repeat rewrite H by lia;rewrite !(ArithmeticDevelopedQueryPath.path_ext p q _ _ E);reflexivity. Qed.
Lemma fields_ren p i j n t l s f:rename_formula f(fields p i j n t l s)=fields(ren f p)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)(ren f s).
Proof. unfold fields,tag;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename,!ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma fields_sub p i j n t l s f:subst_formula f(fields p i j n t l s)=fields(sub f p)(st f i)(st f j)(st f n)(st f t)(st f l)(sub f s).
Proof. unfold fields,tag;cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst,!ArithmeticDevelopedQueryPath.path_sub,!ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma children_ext p q i j n t l(E:forall k,p k=q k):children p i j n t l=children q i j n t l.
Proof. unfold children;assert(r:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite r;f_equal;apply fields_ext;[intro k;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma children_ren p i j n t l f:rename_formula f(children p i j n t l)=children(ren f p)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l).
Proof. unfold children;rewrite block_rename,fields_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply fields_ext;[intro k;apply up_rename|intros k b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma children_sub p i j n t l f:subst_formula f(children p i j n t l)=children(sub f p)(st f i)(st f j)(st f n)(st f t)(st f l).
Proof. unfold children;rewrite block_subst,fields_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply fields_ext;[intro k;apply lifted_up|intros k b;apply lifts_before;exact b]. Qed.
Local Definition path_motive:=ArithmeticRankedOccurrenceInduction.Motive(fun p _ n t l i j=>children p i j n t l)
 (fun p d n t l i j=>ltac:(apply exists_bounded;unfold fields;repeat first[apply ArithmeticDevelopedQueryPath.path_bounded|apply bounded_eq|apply bounded_and]))
 (fun p q d n t l i j E=>children_ext p q i j n t l E)(fun p d n t l i j f=>children_ren p i j n t l f)(fun p d n t l i j f=>children_sub p i j n t l f).
Lemma pack G p i j n t l f x g a b (et:derives G(Eq t(app f x)))(el:derives G(Eq l(tag g a b)))(tb:derives G(Le t(rank p)))(lb:derives G(Le l(rank p)))
 (first:derives G(hist p i(key n t l)))(second:derives G(hist p j(key n x b))):derives G(children p i j n t l).
Proof.
 pose(P:=ArithmeticBinaryConstructors.AppNode). pose(ta:=left_equality _ _ _ _ et tb). pose(la:=left_equality _ _ _ _ el lb).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)ta)as [fb xb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g Zero a b(rank p)la)as [[[gb _]ab]bb].
 pose(s:=fun k=>nth k[f;x;g;a;b]Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 5(rank p)_ s);[intros [|[|[|[|[|k]]]]] h;first[exact fb|exact xb|exact gb|exact ab|exact bb|lia]|].
 rewrite fields_sub,!assign_up,(fields_ext _ p _ _ _ _ _ _ s (fun k=>assign_up 5 s(p k)));[repeat first[assumption|apply and_intro]|intros k h;apply assign_before;exact h].
Qed.
Lemma open_children G p i j n t l A (data:derives G(children p i j n t l))
 (go:forall J f s,mv G J f->derives J(fields(ren f p)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)s)->derives J(rename_formula f A)):derives G A.
Proof. eapply(eliminate 5);[|exact data];unfold raise;eapply(go _ (fun k=>5+k) Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation keep:=ArithmeticLiftedPassProgram.Keep.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Local Ltac moved h z lem:=let t:=fresh in pose proof(h _ z)as t;rewrite lem in t;exact t.
Local Definition right_input (v:fs):=app(v 1)(v 2).
Local Definition input_mark (v:fs):=tag(v 5)(v 3)(v 4).
Local Definition start_key (v:fs):=key(v 0)(right_input v)(input_mark v).
Local Definition end_key (v:fs):=key(v 0)(v 12)(v 13).
Local Definition width p:=grid p 0.
Local Lemma width_ren p f:rn f(width p)=width(ren f p). Proof. apply ArithmeticLiftedPassStorage.size_ren. Qed.
(** A root beta on this very route. Both child edges, the whole edge and
    the complete continuation are retained. The left child returns a lambda. *)
Definition crossing p source child finish (v:fs):=
 And(hist p source(start_key v))
 (And(hist p child(key(v 0)(v 2)(v 4)))
 (And(edge p(v 0)(v 1)(v 3)(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17)))
 (And(edge p(v 0)(v 2)(v 4)(v 8)(v 10))
 (And(edge p(v 0)(right_input v)(input_mark v)(v 12)(v 13))
 (hist p(end_key v)finish))))).
Definition crossed p source child finish:=exists_block 18(width p)
 (crossing(ren(fun k=>18+k)p)(up 18 source)(up 18 child)(up 18 finish)Var).
Local Ltac expand_keys:=unfold start_key,end_key,right_input,input_mark,tag,bind.
Lemma crossing_ext p q x w0 y s v(E:forall k,p k=q k)(H:forall k,k<18->s k=v k):
 crossing p x w0 y s=crossing q x w0 y v.
Proof. unfold crossing;expand_keys;repeat rewrite H by lia;rewrite !(ArithmeticDevelopedQueryPath.path_ext p q _ _ E),
 !(ArithmeticLiftedPassInvariant.graph_ext p q _ _ _ _ _ E);reflexivity. Qed.
Lemma crossing_ren p x w0 y s f:rename_formula f(crossing p x w0 y s)=crossing(ren f p)(rn f x)(rn f w0)(rn f y)(ren f s).
Proof. unfold crossing;expand_keys;cbn[rename_formula];rewrite !ArithmeticDevelopedQueryPath.path_ren,!ArithmeticLiftedPassInvariant.graph_ren,
 !ArithmeticFusedOccurrenceCopyTree.key_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma crossing_sub p x w0 y s f:subst_formula f(crossing p x w0 y s)=crossing(sub f p)(st f x)(st f w0)(st f y)(sub f s).
Proof. unfold crossing;expand_keys;cbn[subst_formula];rewrite !ArithmeticDevelopedQueryPath.path_sub,!ArithmeticLiftedPassInvariant.graph_sub,
 !ArithmeticFusedOccurrenceCopyTree.key_sub,!ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma crossed_ext p q x w0 y(E:forall k,p k=q k):crossed p x w0 y=crossed q x w0 y.
Proof. unfold crossed;assert(w:width p=width q)by(unfold width,grid,ArithmeticLiftedPassStorage.size,ArithmeticLiftedPassStorage.bound,
 ArithmeticLiftedPassStorage.cost,rank,ArithmeticUniformStampObservers.rank_size;repeat rewrite E;reflexivity).
 rewrite w;f_equal;apply crossing_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma crossed_ren p x w0 y f:rename_formula f(crossed p x w0 y)=crossed(ren f p)(rn f x)(rn f w0)(rn f y).
Proof. unfold crossed,width;cbn[grid];rewrite block_rename,crossing_ren,ArithmeticLiftedPassStorage.size_ren,!up_rename.
 f_equal;apply crossing_ext;[intro i;apply up_rename|intros i b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma crossed_sub p x w0 y f:subst_formula f(crossed p x w0 y)=crossed(sub f p)(st f x)(st f w0)(st f y).
Proof. unfold crossed,width;cbn[grid];rewrite block_subst,crossing_sub,ArithmeticLiftedPassSupply.size_sub,!lifted_up.
 f_equal;apply crossing_ext;[intro i;apply lifted_up|intros i b;unfold sub;cbn[subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact b]. Qed.
Lemma witness G p x w0 y v (fit:forall i,i<18->derives G(Le(v i)(width p)))(h:derives G(crossing p x w0 y v)):derives G(crossed p x w0 y).
Proof. eapply(ArithmeticWitnessAssignments.witnesses _ 18 _ _ v fit);rewrite crossing_sub,!assign_up.
 erewrite crossing_ext;[exact h|intro i;apply assign_up|intros i b;apply assign_before;exact b]. Qed.
Lemma append_crossing G p x w0 y z(h:derives G(crossed p x w0 y))(tail0:derives G(hist p y z)):derives G(crossed p x w0 z).
Proof.
 eapply(eliminate 18(width p));[|exact h];unfold raise;rewrite crossed_ren.
 pose(f:=fun i=>18+i).
 match goal with |-derives (?A::?H) _=>pose(more:=ArithmeticSourceModelWitnesses.under_block 18 G(width p)A);pose(a:=here H A)end.
 eapply(witness _ (ren f p)(rn f x)(rn f w0)(rn f z)Var).
 - intros i b;rewrite <-(width_ren p f);apply under,ArithmeticClauseAssignments.variable_bound;exact b.
 - do 5 (apply and_intro;[EAProofTactics.ProjectField.field a|]);eapply ArithmeticFusedPathClosure.compose;[EAProofTactics.ProjectField.field a|moved more tail0 ArithmeticDevelopedQueryPath.path_ren].
Qed.

Definition projected p n t l x y:=Or(children p x y n t l)(crossed p x y(key n t l)).
Definition tracing:=ArithmeticRankedOccurrenceInduction.Motive(fun p _ n t l x y=>projected p n t l x y)
 (fun p d n t l x y=>ltac:(unfold projected;apply bounded_or;[exact(ArithmeticRankedOccurrenceInduction.test_bounded path_motive p d n t l x y)|unfold crossed;apply exists_bounded;unfold crossing;repeat first[apply ArithmeticDevelopedQueryPath.path_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and]]))
 (fun p q d n t l x y E=>ltac:(unfold projected;rewrite(children_ext p q _ _ _ _ _ E),(crossed_ext p q _ _ _ E);reflexivity))
 (fun p d n t l x y f=>ltac:(unfold projected;cbn[rename_formula];rewrite children_ren,crossed_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l x y f=>ltac:(unfold projected;cbn[subst_formula];rewrite children_sub,crossed_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Lemma finish G p i j s v F X (bank:derives G(bank p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(fields p i j(s 0)(s 1)(s 2)v))(out:derives G(Eq(s 4)(app F X))):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 pose(et:=and_left _ _ _ old). pose(el:=and_left _ _ _ (and_right _ _ _ old)).
 pose(pair:=ArithmeticDevelopedOffsetFrame.children G p s(v 0)(v 1)(v 2)(v 3)(v 4)F X bank fit op et el out).
 eapply(pack G p i j(s 3)(s 4)(s 2)F X(v 2)(v 3)(v 4)out el(fit 4 ltac:(lia))(fit 2 ltac:(lia))).
 - eapply ArithmeticFusedPathClosure.compose;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))|exact(ArithmeticDevelopedQueryPath.one G p s true fit op)].
 - eapply ArithmeticFusedPathClosure.compose;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))|apply ArithmeticDevelopedOffsetPrefix.forget;exact(and_right _ _ _ pair)].
Qed.
Lemma advance G p i j s v (bank:derives G(bank p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(fields p i j(s 0)(s 1)(s 2)v)):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 pose(off:=ArithmeticDevelopedOffsetFrame.rename_edge G p(s 5)(s 6)(s 1)(s 4)(app(v 0)(v 1))(s 4)(and_left _ _ _ old)(eq_reflexivity _ _)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))).
 pose(hd:=ArithmeticDevelopedOffsetApplication.head G p _ _ _ _ _ off).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact hd];unfold ArithmeticQuantifierBlocks.raise;rewrite children_ren.
 match goal with |-derives (?H::?J) _=>pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G(s 4)H);pose(f:=fun k=>2+k);pose(et:=here J H)end.
 eapply(finish _ (rr f p)(rn f i)(rn f j)(rr f s)(rr f v)(Var 1)(Var 0));[|exact(ArithmeticDevelopedOffsetSpine.move_room _ _ _ _ _ ext fit)| | |exact et].
 - pose proof(ext _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - pose proof(ext _ op)as o;rewrite ArithmeticDevelopedQueryPath.shift_ren in o;exact o.
 - pose proof(ext _ old)as v0;rewrite fields_ren in v0;exact v0.
Qed.
Lemma step G p i j s (bank:derives G(bank p))(fit:room G p s)(op:derives G(shift p s))
 (old:derives G(children p i j(s 0)(s 1)(s 2))):derives G(children p i j(s 3)(s 4)(s 2)).
Proof.
 eapply(open_children G p i j(s 0)(s 1)(s 2)_ old);intros K f v ext prior;rewrite children_ren.
 eapply(advance K(rr f p)(rn f i)(rn f j)(rr f s)v);[|exact(ArithmeticDevelopedOffsetSpine.move_room _ _ _ _ _ ext fit)| |exact prior].
 - pose proof(ext _ bank)as b;rewrite ArithmeticUniformStampObservers.models_ren in b;exact b.
 - pose proof(ext _ op)as o;rewrite ArithmeticDevelopedQueryPath.shift_ren in o;exact o.
Qed.
Local Lemma cast_end G p x y z (eq:derives G(Eq y z))(h:derives G(hist p x y)):derives G(hist p x z).
Proof.
 pose(cast:=eq_subst G y z(hist(ren S p)(shift_term x)(Var 0))eq).
 unfold inst in cast;rewrite !ArithmeticDevelopedQueryPath.path_sub,!instantiate_shift_term in cast.
 match type of cast with derives _ (hist ?p0 _ _) -> derives _ (hist ?p1 _ _) =>
 rewrite (ArithmeticDevelopedQueryPath.path_ext p0 p _ _ (fun h=>instantiate_shift_term _ _)),
 (ArithmeticDevelopedQueryPath.path_ext p1 p _ _ (fun h=>instantiate_shift_term _ _)) in cast end.
 exact(cast h).
Qed.
Local Lemma key_eq G n t l m u a(en:derives G(Eq n m))(et:derives G(Eq t u))(el:derives G(Eq l a)):
 derives G(Eq(key n t l)(key m u a)).
Proof. apply ArithmeticCallCongruence.pair_equal;[exact en|apply ArithmeticCallCongruence.pair_equal;assumption]. Qed.
Local Ltac key_eqs:=apply key_eq;first[apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Abbreviation old:=ArithmeticLiftedPassProgram.old.
Local Abbreviation input:=ArithmeticLiftedPassProgram.source.
Local Abbreviation output:=ArithmeticLiftedPassProgram.dest.
Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass.
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.

(** One witnessed kept pass. Its right edge, together with the right
    observation projected from the actual output, is a genuine child history. *)
Theorem keep_edge G p hd v (mp:derives G(bank p))
 (src0:bounds G p(v 0)(right_input v)(input_mark v))
 (data:derives G(obs(grid p)(keep hd)v))
 (post:derives G(now p(v 0)(output(keep hd)v)(label(keep hd)v))):
 derives G(hist p(key(v 0)(v 2)(v 4))(key(v 0)(v 8)(v 10))).
Proof.
 pose(right:=and_right _ _ _ (ArithmeticDevelopedOffsetApplication.observed G p(v 0)
 (rigid hd(v 7)(v 11))(v 8)(v 5)(v 9)(v 10)mp post)).
 destruct(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ src0)as [[dn dt]dm].
 destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ right)as [[_ du]da].
 pose(args:=fun k=>nth k[v 0;v 2;v 4;Zero;v 8;v 10;Zero]Zero).
 eapply(ArithmeticDevelopedQueryPath.one G p args false).
 - intros k hk;unfold args;do 7(destruct k as [|k];[first[assumption|apply zero]|]);lia.
 - exact(and_intro _ _ _ (and_right _ _ _ data)right).
Qed.

Local Lemma on_row G p x y s a k v
 (mp:derives G(bank p))(fit:room G p s)(advance0:derives G(pass p s))
 (held:derives G(fields p x y(s 0)(s 1)(s 2)a))
 (bounded_v:forall i,i<ArithmeticLiftedPassProgram.arity k->derives G(Le(v i)(width p)))
 (en:derives G(Eq(v 0)(s 0)))(et:derives G(Eq(input k v)(s 1)))(el:derives G(Eq(old k v)(s 2)))
 (eu:derives G(Eq(output k v)(s 4)))(em:derives G(Eq(label k v)(s 5)))(data:derives G(obs(grid p)k v)):
 derives G(projected p(s 0)(s 4)(s 5)x y).
Proof.
 pose(raw:=transitivity _ _ _ _ et(and_left _ _ _ held)).
 pose(stamp0:=transitivity _ _ _ _ el(and_left _ _ _ (and_right _ _ _ held))).
 pose(pre:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ held))).
 pose(child:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ held))).
 pose(whole:=ArithmeticDevelopedQueryPath.one G p s false fit advance0).
 destruct k as [[]|[]|hd|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact raw];discriminate].
 - apply or_left.
   assert(start:bounds G p(v 0)(right_input v)(input_mark v)).
   { repeat split;first[exact(left_equality _ _ _ _ (symmetry _ _ _ en)(fit 0 ltac:(lia)))|exact(left_equality _ _ _ _ (symmetry _ _ _ et)(fit 1 ltac:(lia)))|exact(left_equality _ _ _ _ (symmetry _ _ _ el)(fit 2 ltac:(lia)))]. }
   pose(observed:=ArithmeticDevelopedOffsetFrame.named _ _ _ _ _ _ _ (symmetry _ _ _ eu)(symmetry _ _ _ em)(and_right _ _ _ advance0)).
   assert(post:derives G(now p(v 0)(output(keep hd)v)(label(keep hd)v))).
   { eapply(ArithmeticUniformSweepInduction.move G ArithmeticDevelopedOffsetFrame.observed_motive p (s 0)(output(keep hd)v)(label(keep hd)v)Zero Zero Zero(v 0)(output(keep hd)v)(label(keep hd)v)Zero Zero Zero);[apply symmetry;exact en|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact observed]. }
   pose(child_step:=keep_edge G p hd v mp start data post).
   pose(value:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
   pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ stamp0)).
   eapply(pack G p x y _ _ _ (rigid hd(v 7)(v 11))(v 8)(v 5)(v 9)(v 10));
   [apply symmetry;exact eu|apply symmetry;exact em|apply fit;lia|apply fit;lia|exact(ArithmeticFusedPathClosure.compose _ _ _ _ _ _ pre whole)|].
   eapply(cast_end G p y(key(v 0)(v 8)(v 10)) _);[key_eqs|eapply ArithmeticFusedPathClosure.compose;[eapply cast_end;[|exact child]|exact child_step]];key_eqs.
 - apply or_right;eapply(witness G p x y(key(s 0)(s 4)(s 5))v bounded_v).
   apply and_intro;[eapply cast_end;[|exact pre];key_eqs|].
   pose(value:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
   pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ stamp0)).
   apply and_intro;[eapply cast_end;[|exact child];key_eqs|].
   apply and_intro;[exact(and_left _ _ _ data)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ data))|]].
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ advance0)];eqs|].
   eapply(cast_end G p(end_key v)(end_key v)_);[key_eqs|].
   apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;
   first[exact(left_equality _ _ _ _ (symmetry _ _ _ en)(fit 0 ltac:(lia)))|
         exact(left_equality _ _ _ _ (symmetry _ _ _ eu)(fit 4 ltac:(lia)))|
         exact(left_equality _ _ _ _ (symmetry _ _ _ em)(fit 5 ltac:(lia)))].
Qed.
Local Lemma grid_at p f i:ren f(grid p)i=grid(ren f p)i.
Proof. destruct i as [|[|[|[|[|i]]]]];[apply ArithmeticLiftedPassStorage.size_ren|reflexivity|reflexivity|reflexivity|reflexivity|apply ArithmeticLiftedPassStorage.bound_ren]. Qed.
Local Lemma table_ren p f:rename_formula f(tables p)=tables(ren f p).
Proof. unfold tables;rewrite ArithmeticLiftedPassProgram.model_ren;reflexivity. Qed.
Local Lemma table_ext p q(E:forall i,p i=q i):tables p=tables q.
Proof. unfold tables;repeat rewrite E;reflexivity. Qed.
Local Lemma lifted_table G p J f(m:mv G J f)(tab:derives G(tables(grid p))):derives J(tables(grid(ren f p))).
Proof. pose proof(m _ tab)as h;rewrite table_ren,(table_ext _ _ (grid_at p f)) in h;exact h. Qed.
Local Lemma obs_ext p q k v(eq:forall i,p i=q i):obs p k v=obs q k v.
Proof. destruct k as [u|u|u|];unfold obs,ArithmeticLiftedPassConstructors.first,ArithmeticLiftedPassConstructors.second,
 ArithmeticLiftedPassConstructors.actual_copy,ArithmeticLiftedPassConstructors.beta_op,ArithmeticLiftedPassConstructors.seen;repeat rewrite eq;reflexivity. Qed.
Local Lemma observed_grid G p f k v(row:derives G(obs(ren f(grid p))k v)):derives G(obs(grid(ren f p))k v).
Proof. rewrite <-(obs_ext _ _ k v(grid_at p f));exact row. Qed.
Local Lemma pass_fields G p x y s a (mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (fit:room G p s)(physical:derives G(pass p s))(before:derives G(fields p x y(s 0)(s 1)(s 2)a)):
 derives G(projected p(s 0)(s 4)(s 5)x y).
Proof.
 eapply(ArithmeticLiftedPassCases.invert_bounded G(grid p)(s 0)(s 1)(s 2)(s 4)(s 5));[exact tab|exact(and_left _ _ _ physical)|].
 intros J f more k v bound_v en et el eu em rows.
 unfold projected;cbn[rename_formula];rewrite children_ren,crossed_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply(on_row J(ren f p)(rn f x)(rn f y)(ren f s)(ren f a)k v).
 - moved more mp ArithmeticUniformStampObservers.models_ren.
 - exact(ArithmeticDevelopedOffsetSpine.move_room _ _ _ _ _ more fit).
 - moved more physical ArithmeticDevelopedQueryPath.pass_ren.
 - moved more before fields_ren.
 - intros i b;rewrite <-width_ren;exact(bound_v i b).
 - exact en.
 - exact et.
 - exact el.
 - exact eu.
 - exact em.
 - exact(observed_grid J p f k v rows).
Qed.
Local Lemma advance_pass G p x y s (mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (fit:room G p s)(op:derives G(pass p s))(old0:derives G(children p x y(s 0)(s 1)(s 2))):
 derives G(projected p(s 0)(s 4)(s 5)x y).
Proof.
 eapply(open_children G p x y _ _ _ _ old0);intros J f v more before.
 unfold projected;cbn[rename_formula];rewrite children_ren,crossed_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply(pass_fields J(ren f p)(rn f x)(rn f y)(ren f s)v);
 [moved more mp ArithmeticUniformStampObservers.models_ren|exact(lifted_table _ _ _ _ more tab)|
 exact(ArithmeticDevelopedOffsetSpine.move_room _ _ _ _ _ more fit)|moved more op ArithmeticDevelopedQueryPath.pass_ren|exact before].
Qed.
Local Lemma advance_route G p x y s bit(mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (fit:room G p s)(op:derives G(ArithmeticDevelopedPathInvariant.motion p s bit))
 (prev:derives G(projected p(s 0)(s 1)(s 2)x y)):
 derives G(projected p(ArithmeticDevelopedPathInvariant.depth s bit)(s 4)(ArithmeticDevelopedPathInvariant.label s bit)x y).
Proof.
 destruct bit;cbn[ArithmeticDevelopedPathInvariant.depth ArithmeticDevelopedPathInvariant.label ArithmeticDevelopedPathInvariant.motion]in *.
 - eapply or_elim;[exact prev|apply or_left;eapply step;[apply under;exact mp|intros i h;apply under,fit;exact h|apply under;exact op|apply here]|].
   apply or_right;eapply append_crossing;[apply here|apply under;exact(ArithmeticDevelopedQueryPath.one _ _ s true fit op)].
 - eapply or_elim;[exact prev|eapply advance_pass;[apply under;exact mp|apply under;exact tab|intros i h;apply under,fit;exact h|apply under;exact op|apply here]|].
   apply or_right;eapply append_crossing;[apply here|apply under;exact(ArithmeticDevelopedQueryPath.one _ _ s false fit op)].
Qed.
Theorem along_suffix G p n f x g l b m u a
 (mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (source:bounds G p n(app f x)(tag g l b))(dest:bounds G p m u a)
 (way:derives G(hist p(key n(app f x)(tag g l b))(key m u a))):
 derives G(projected p m u a(key n(app f x)(tag g l b))(key n x b)).
Proof.
 eapply(ArithmeticDevelopedPathInvariant.along G tracing p _ _ _ _ _ _ _ _ source dest way).
 - apply or_left;destruct source as [[dn dt]da].
   eapply(pack G p _ _ n(app f x)(tag g l b)f x g l b);try apply eq_reflexivity;try assumption.
   + apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption.
   + destruct(ArithmeticDevelopedPrefixSweep.right_bounds G p n f x g l b (pair(pair dn dt)da))as [[_ xt]xb].
     apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption.
 - intros J f0 one H h s bit more fit op prev.
   pose proof(one _ mp)as M;rewrite ArithmeticUniformStampObservers.models_ren in M.
   eapply(advance_route H(ren h(ren f0 p))_ _ s bit);[moved more M ArithmeticUniformStampObservers.models_ren|
    exact(lifted_table _ _ _ _ more(lifted_table _ _ _ _ one tab))|exact fit|exact op|exact prev].
Qed.
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Lemma seed_price G grant p n x b i j(fit:bounds G p n x b)(issued:derives G(rd(pars p)n x b i j)):
 derives G(span grant p n x b i j).
Proof.
 destruct fit as [[dn dt]da].
 eapply ArithmeticFusedOccurrenceCopyShiftQuery.extract;[exact dn|exact dt|exact da|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;exact issued.
Qed.
Local Lemma price_on_path G Q p n t l m u a i j (issued:derives G(span Q p n t l i j))
 (route:derives G(hist p(key n t l)(key m u a))):derives G(span Q p m u a i j).
Proof.
 apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros J f book more small laws.
 pose proof(more _ route)as route0;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in route0.
 eapply ArithmeticFusedPathClosure.use_link;[exact(and_right _ _ _ (and_right _ _ _ route0))|exact small| |].
 - rewrite ArithmeticDevelopedQueryPath.condition_at;apply ArithmeticBoundedQuantifierBlocks.introduce.
   exact(and_right _ _ _ (ArithmeticBoundedQuantifierBlocks.fresh 7 _ J _ laws)).
 - eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact small|moved more issued ArithmeticFusedOccurrenceCopyQuerySpan.span_ren|exact laws].
Qed.
(** A beta inside the suffix records the actual last right operand
    reached by the Keep/offset prefix, including the two issued prices. *)
Theorem price_before_beta G grant p source n x b finish v i j
 (fit:bounds G p n x b)(issued:derives G(rd(pars p)n x b i j))
 (at_beta:derives G(crossing p source(key n x b)finish v)):
 derives G(span grant p(v 0)(v 2)(v 4)i j).
Proof.
 eapply price_on_path;[exact(seed_price G grant p n x b i j fit issued)|
 exact(and_left _ _ _ (and_right _ _ _ at_beta))].
Qed.
(** At a later application, its own stored right address selects the
    endpoint of the projected route. *)
Theorem right_route G p n f x g l b m F X g1 L B
 (mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (source:bounds G p n(app f x)(tag g l b))(dest:bounds G p m(app F X)(tag g1 L B))
 (way:derives G(hist p(key n(app f x)(tag g l b))(key m(app F X)(tag g1 L B)))):
 derives G(Or(hist p(key n x b)(key m X B))
 (crossed p(key n(app f x)(tag g l b))(key n x b)(key m(app F X)(tag g1 L B)))).
Proof.
 pose(flow:=along_suffix G p n f x g l b m _ _ mp tab source dest way).
 eapply or_elim;[exact flow|apply or_left|apply or_right,here].
 eapply(open_children _ p _ _ _ _ _ _ (here _ _));intros J h v more data.
 rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren.
 pose(term0:=and_left _ _ _ data);rewrite ArithmeticBinaryConstructors.binary_rename in term0.
 pose(label0:=and_left _ _ _ (and_right _ _ _ data));rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in label0.
 pose(term1:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ term0).
 pose(label1:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ label0)).
 pose(path:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in path.
 eapply cast_end;[|exact path];key_eqs.
Qed.
(** The public numerical price traverses the observed right-child history,
    including a changing child. The other arm names a beta on the same route. *)
Theorem price_along G grant p n f x g l b m F X g1 L B i j
 (mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (source:bounds G p n(app f x)(tag g l b))(dest:bounds G p m(app F X)(tag g1 L B))
 (way:derives G(hist p(key n(app f x)(tag g l b))(key m(app F X)(tag g1 L B))))
 (issued:derives G(rd(pars p)n x b i j)):
 derives G(Or(span grant p m X B i j)
 (crossed p(key n(app f x)(tag g l b))(key n x b)(key m(app F X)(tag g1 L B)))).
Proof.
 pose(flow:=right_route G p n f x g l b m F X g1 L B mp tab source dest way).
 pose(start:=seed_price G grant p n x b i j(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ source)issued).
 eapply or_elim;[exact flow|apply or_left|apply or_right,here].
 eapply price_on_path;[apply under;exact start|apply here].
Qed.
(** The chronological branch of the first-firing constructor exposes a
    bounded source observation and the entire suffix to the later input. *)
Theorem at_recorded G grant p n t a f x g l b m F X g1 L B u c i j
 (mp:derives G(bank p))(tab:derives G(tables(grid p)))
 (dest:bounds G p m(app F X)(tag g1 L B))
 (record:ArithmeticDevelopedFirstFiring.recorded G p n t a(app f x)(tag g l b)m(app F X)(tag g1 L B)u c)
 (issued:derives G(rd(pars p)n x b i j)):
 derives G(Or(And(Eq(key n t a)(key m(app F X)(tag g1 L B)))(Eq(key n(app f x)(tag g l b))(key m u c)))
 (Or(span grant p m X B i j)(crossed p(key n(app f x)(tag g l b))(key n x b)(key m(app F X)(tag g1 L B))))).
Proof.
 destruct record as [[same out]|[seen suffix]].
 - apply or_left,and_intro;assumption.
 - apply or_right;eapply price_along;[exact mp|exact tab|exact(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ seen)|exact dest|exact suffix|exact issued].
Qed.
Local Abbreviation res:=ArithmeticUniformSweepSite.results.
Local Abbreviation decorated:=ArithmeticFusedOccurrenceCopySweep.decorated.
(** At the physical retained constructor the right result contains a paid
    lambda packet. It yields a full read even when the right body reduces. *)
Theorem at_physical G A p d old0 s x y l b h j S N i fee
 (mp:derives G(bank p))(ranked:derives G(ArithmeticRankedRedexCases.model_at S))
 (children0:derives G(res(decorated A)p d(ArithmeticRankedRedexProgram.Application old0)s x y l b h j))
 (issued:derives G(rd S N(s 3)(s 5)i fee)):
 derives G(rd(pars p)(s 1)y b i fee).
Proof.
 pose(right:=and_right _ _ _ children0).
 pose(trace:=and_right _ _ _ (and_right _ _ _ right)).
 eapply ArithmeticFusedOccurrenceCopyInterface.sweep;[exact ranked|exact mp|exact issued|].
 eapply ArithmeticFusedOccurrenceCopySweep.edge_out;exact(and_left _ _ _ trace).
Qed.
(** If only the lifted pass was recorded, a normal literal has an exact
    transfer in its own checker, obtained from the right edge alone. *)
Theorem normal_at_keep G p hd v M S N i j
 (cfg:derives G(ArithmeticHereditaryNormalSetup.conditions M))(tab:derives G(tables(grid p)))
 (row0:derives G(obs(grid p)(keep hd)v))(normal:derives G(ArithmeticHereditaryNormalSyntax.normal M(v 0)(v 2)))
 (issued:derives G(rd S N(v 2)(v 4)i j)):
 derives G(rd S N(v 8)(v 10)i j).
Proof.
 pose(fixed:=ArithmeticDevelopedNormalMarkedPass.fixed G M(grid p)(v 0)(v 2)(v 4)(v 8)(v 10)cfg tab normal(and_right _ _ _ row0)).
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[apply symmetry;exact(and_left _ _ _ fixed)|apply symmetry;exact(and_right _ _ _ fixed)|exact issued].
Qed.
Local Abbreviation real:=ArithmeticParallelPassObservation.obs.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Definition twice(p:fs)(j:nat):=match j with 0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S k)))))=>p k end.
Local Lemma real_output G q n t x y (eq:derives G(Eq x y))(paid:derives G(real q n t x)):
 derives G(real q n t y).
Proof.
 eapply or_elim;[exact paid| |apply or_right;eapply ArithmeticFactTransport.transport;[|apply here];repeat first[split|apply eq_reflexivity|apply under;exact eq|exact tt]].
 apply or_left,and_intro;[eapply and_left;apply here|eapply transitivity;[eapply and_right;apply here|apply under;exact eq]].
Qed.
Local Lemma actual_right G grid0 q n f x mark y out
 (ready:derives G(ArithmeticFusedSymbolicSweepErasure.prepared grid0 q))
 (parent:derives G(real q n(app f x)out))(mark1:term)
 (child:derives G(ArithmeticLiftedPassConstructors.seen grid0 n x mark y mark1)):derives G(real q n x y).
Proof.
 pose(fq:=and_right _ _ _ (and_right _ _ _ ready)).
 pose(view:=ArithmeticParallelPassNodeView.node G q ArithmeticBinaryConstructors.AppNode n f x out fq parent).
 eapply(ArithmeticParallelPassNodeAgreement.open_view G q ArithmeticBinaryConstructors.AppNode n f x out _ view).
 intros J h more F X both;rewrite ArithmeticParallelPassObservation.obs_rename.
 pose(right:=and_left _ _ _ (and_right _ _ _ both)).
 eapply real_output;[apply symmetry;eapply ArithmeticFusedSymbolicSweepErasure.agree;[moved more ready ArithmeticFusedSymbolicSweepErasure.prepared_ren|
 moved more child ArithmeticLiftedPassFunctionality.seen_ren|exact right]|exact right].
Qed.
(** Replay the proper child under the enclosing application's ordinary
    structural prefix. The site supplies its physical raw observation. The
    independent marked Keep fixes the returned term and the returned mark. *)
Theorem at_predecessor G Q pol e old0 s out hd v i j
 (p:=ArithmeticUniformSweepInduction.fixed e)(q:=ArithmeticUniformSweepInduction.pass e)(d:=e 4)
 (A:=ArithmeticFusedOccurrenceCopyPolicy.observed Q pol)
 (aligned:ArithmeticUniformSweep.aligned e)
 (site:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application old0)s out)
 (prior:derives G(ArithmeticInductionSyntax.before(ArithmeticRankedOccurrenceInduction.property(ArithmeticUniformSweepInduction.motive A)e)(app(s 2)(s 3))))
 (depth:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(right_input v)(app(s 2)(s 3))))
 (mark_at:derives G(Eq(input_mark v)(tag(s 10)(s 4)(s 5))))
 (recorded:derives G(obs(grid p)(keep hd)v))
 (issued:derives G(rd(pars p)(s 1)(s 3)(s 5)i j)):
 derives G(rd(pars p)(s 1)(v 8)(v 10)i j).
Proof.
 pose(opened:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ site).
 pose(sub:=ArithmeticFusedOccurrenceCopyUniform.descend G Q p q d false old0 s out opened).
 assert(origin:derives G(ArithmeticUniformSweepWitness.origin A p(s 1)(s 3)(s 5)(s 7)(s 8))).
 {apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,ArithmeticFusedOccurrenceCopyPolicy.close_origin;exact(and_right _ _ _ sub). }
 pose(supply:=ArithmeticUniformSweepSite.supplied0 site).
 pose(models:=and_left _ _ _ supply).
 pose(store:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled site)).
 assert(ok:derives G(valid(grid p))).
 {apply and_intro;[EAProofTactics.ProjectField.field store|apply and_intro;[exact(ArithmeticDevelopedRegisteredBeta.raw_table G p q store(and_left _ _ _ (and_right _ _ _ supply)))|EAProofTactics.ProjectField.field store]]. }
 pose(fq:=and_left _ _ _ (and_right _ _ _ supply)).
 pose(ready:=and_intro _ _ _ (and_left _ _ _ ok)(and_intro _ _ _ (and_left _ _ _ (and_right _ _ _ ok))fq)).
 pose(childterm:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ term_at).
 pose(childmark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark_at)).
 assert(right:derives G(edge p(s 1)(s 3)(s 5)(v 8)(v 10))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ recorded)];eqs. }
 pose(pass0:=actual_right G(grid p)q(s 1)(s 2)(s 3)(s 5)(v 8)out ready(ArithmeticUniformSweepSite.real site)(v 10)right).
 pose(rows:=ArithmeticUniformSweepChildren.rows G p false old0 s models(ArithmeticUniformSweepSite.parent site)(ArithmeticUniformSweepSite.checked site)).
 pose(sc:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode(p 1)(p 3)(s 1)(s 2)(s 3)(and_left _ _ _ models)(ArithmeticUniformSweepSite.source_scoped site)).
 destruct aligned as [width0 [table0 rest]].
 assert(row0:derives G(ArithmeticRankedRedexCases.entry e(s 0)(s 1)(s 3)(s 5)(s 7)(s 8))).
 {unfold ArithmeticRankedRedexCases.entry;rewrite width0,table0;exact(snd(ArithmeticUniformSweepSite.checked site)). }
 pose(action:=ArithmeticRankedOccurrenceInduction.child G(ArithmeticUniformSweepInduction.motive A)e(app(s 2)(s 3))(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)prior(ArithmeticBinaryConstructors.second_bound G TApp(s 2)(s 3))row0).
 pose(has:=ArithmeticUniformSweepInduction.use G A e(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)(v 8)action
  (and_intro _ _ _ (ArithmeticUniformSweepSite.cap site)(and_intro _ _ _ (and_intro _ _ _ (and_right _ _ _ rows)origin)(and_intro _ _ _ (and_right _ _ _ sc)pass0)))).
 eapply(ArithmeticUniformSweepWitness.open_output _ _ _ _ _ _ _ _ _ _ _ has);intros J f mark flag more pay.
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(base:=and_right _ _ _ (and_right _ _ _ pay)).
 pose(gen:=ArithmeticLiftedPassInvariant.trace_out _ _ _ _ _ _ _ _ _ _ _ base).
 pose proof(more _ right)as given0;rewrite ArithmeticLiftedPassInvariant.graph_ren in given0.
 pose proof(more _ ok)as valid0;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in valid0.
 assert(ok1:derives J(valid(grid(ren f p)))).
 { assert(ve:forall p q, (forall i,p i=q i)->valid p=valid q)by(intros p0 q0 eq;unfold valid,tables;repeat rewrite eq;reflexivity).
   rewrite (ve _ _ (grid_at p f)) in valid0;exact valid0. }
 pose(same:=ArithmeticLiftedPassFunctionality.agree J(twice(grid(ren f p))) _ _ _ _ _ _ _ (and_intro _ _ _ ok1 ok1)gen given0).
 pose proof(more _ models)as bank1;rewrite ArithmeticUniformStampObservers.models_ren in bank1.
 pose proof(more _ issued)as price0;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in price0.
 assert(pe:forall k, ren f(pars p)k=pars(ren f p)k)by(intros [|[|[|k]]];first[reflexivity|apply ArithmeticUniformStampObservers.rank_ren]).
 rewrite (ArithmeticFusedOccurrenceCopyInterface.reading_ext _ _ _ _ _ _ _ pe) in price0.
 rewrite (ArithmeticFusedOccurrenceCopyInterface.reading_ext _ _ _ _ _ _ _ pe).
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[apply eq_reflexivity|apply symmetry;exact(and_right _ _ _ same)|].
 eapply (ArithmeticFusedOccurrenceCopyInterface.sweep J (pars(ren f p))(ren f p) (rn f(s 1)));[exact(and_left _ _ _ (and_right _ _ _ bank1))|exact bank1|exact price0|].
 eapply ArithmeticFusedOccurrenceCopySweep.edge_out;exact(and_left _ _ _ base).
Qed.
(** On an equal-depth child route a normal literal keeps its exact raw
    term and stamp however many root-keeps are projected by along_suffix. *)
Local Definition at_depth (_:fs)(_ n t l source level:term):=
 And(Le level n)(Imp(Eq n level)(Eq(key n t l)source)).
Local Definition fixed_motive:=ArithmeticRankedOccurrenceInduction.Motive at_depth
 (fun _ _ _ _ _ _ _=>ltac:(apply bounded_and;[constructor|apply bounded_imp;constructor]))
 (fun _ _ _ _ _ _ _ _ _=>eq_refl)
 (fun _ _ _ _ _ _ _ _=>ltac:(unfold at_depth;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun _ _ _ _ _ _ _ _=>ltac:(unfold at_depth;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Local Lemma fixed_step G p M n x b s bit
 (cfg:derives G(ArithmeticHereditaryNormalSetup.conditions M))(tab:derives G(tables(grid p)))
 (normal:derives G(ArithmeticHereditaryNormalSyntax.normal M n x))
 (op:derives G(ArithmeticDevelopedPathInvariant.motion p s bit))
 (prev:derives G(at_depth p Zero(s 0)(s 1)(s 2)(key n x b)n)):
 derives G(at_depth p Zero(ArithmeticDevelopedPathInvariant.depth s bit)(s 4)(ArithmeticDevelopedPathInvariant.label s bit)(key n x b)n).
Proof.
 destruct bit;cbn[ArithmeticDevelopedPathInvariant.motion ArithmeticDevelopedPathInvariant.depth ArithmeticDevelopedPathInvariant.label]in *.
 - pose(next:=and_left _ _ _ op).
   assert(inc:derives G(Le(s 0)(s 3)))by(eapply right_equality;[apply symmetry;exact next|apply ArithmeticAdditionCancellation.extend_right]).
   apply and_intro;[eapply transitive;[exact(and_left _ _ _ prev)|exact inc]|apply imp_intro].
   match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(stop:=here K H)end.
   assert(cur:derives J(Eq(s 0)n))by(apply ArithmeticMaximumFunctionality.antisymmetric;[eapply right_equality;[exact stop|apply under;exact inc]|apply under;exact(and_left _ _ _ prev)]).
   assert(z:derives J(Eq(s 6)Zero)).
   {apply(ArithmeticAdditionCancellation.cancel_left J _ _ (s 0));eapply transitivity;[apply symmetry,under;exact next|].
    eapply transitivity;[exact stop|];eapply transitivity;[apply symmetry;exact cur|apply symmetry,arithmetic,addition_zero]. }
   pose(still:=ArithmeticDevelopedUnchangedDepth.identity J p(s 5)(s 6)(s 1)(s 4)z(under _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op))))).
   eapply transitivity;[eapply key_eq;[eapply transitivity;[exact stop|apply symmetry;exact cur]|exact still|apply eq_reflexivity]|].
   eapply imp_elim;[apply under;exact(and_right _ _ _ prev)|exact cur].
 - apply and_intro;[exact(and_left _ _ _ prev)|apply imp_intro].
   match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(cur:=here K H)end.
   pose(same:=imp_elim J _ _ (under _ _ _ (and_right _ _ _ prev))cur).
   pose(sub:=ArithmeticPairDeductions.second _ _ _ _ _ same).
   pose(raw:=ArithmeticPairDeductions.first _ _ _ _ _ sub).
   assert(nf:derives J(ArithmeticHereditaryNormalSyntax.normal M(s 0)(s 1)))by(eapply ArithmeticFactTransport.transport;[|apply under;exact normal];eqs).
   pose(fixed:=ArithmeticDevelopedNormalMarkedPass.fixed J M(grid p)(s 0)(s 1)(s 2)(s 4)(s 5)(under _ _ _ cfg)(under _ _ _ tab)nf(under _ _ _ (and_left _ _ _ op))).
   eapply transitivity;[|exact same];apply key_eq;[apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ fixed)|apply symmetry;exact(and_right _ _ _ fixed)].
Qed.
Theorem normal_along_child G p M n x b m y a (cfg:derives G(ArithmeticHereditaryNormalSetup.conditions M))
 (tab:derives G(tables(grid p)))(normal:derives G(ArithmeticHereditaryNormalSyntax.normal M n x))
 (src:bounds G p n x b)(dst:bounds G p m y a)(route:derives G(hist p(key n x b)(key m y a)))
 (root:derives G(Eq m n)):derives G(Eq(key m y a)(key n x b)).
Proof.
 assert(result:derives G(at_depth p Zero m y a(key n x b)n)).
 {eapply(ArithmeticDevelopedPathInvariant.along G fixed_motive p(key n x b)n n x b m y a src dst route).
  - apply and_intro;[apply reflexive|apply imp_intro,eq_reflexivity].
  - intros J f one H h s bit more fit op prev.
    rewrite !ArithmeticFusedOccurrenceCopyTree.key_ren in prev|-*.
    pose proof(one _ cfg)as c;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in c.
    pose proof(one _ normal)as v;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in v.
    eapply(fixed_step H(ren h(ren f p)) _ _ _ _ s bit);[moved more c ArithmeticHereditaryNormalSetup.conditions_rename|
     exact(lifted_table _ _ _ _ more(lifted_table _ _ _ _ one tab))|moved more v ArithmeticHereditaryNormalSyntax.normal_rename|exact op|exact prev]. }
 exact(imp_elim _ _ _ (and_right _ _ _ result)root).
Qed.
Theorem normal_price_along G p M S N n f x g l b m F X g1 L B i j
 (mp:derives G(bank p))(tab:derives G(tables(grid p)))(cfg:derives G(ArithmeticHereditaryNormalSetup.conditions M))
 (source:bounds G p n(app f x)(tag g l b))(dest:bounds G p m(app F X)(tag g1 L B))
 (way:derives G(hist p(key n(app f x)(tag g l b))(key m(app F X)(tag g1 L B))))
 (root:derives G(Eq m n))(normal:derives G(ArithmeticHereditaryNormalSyntax.normal M n x))
 (issued:derives G(rd S N x b i j)):
 derives G(Or(rd S N X B i j)
 (crossed p(key n(app f x)(tag g l b))(key n x b)(key m(app F X)(tag g1 L B)))).
Proof.
 pose(flow:=right_route G p n f x g l b m F X g1 L B mp tab source dest way).
 eapply or_elim;[exact flow|apply or_left|apply or_right,here].
 match goal with |-derives (?form::?ctx) _=>pose(J:=form::ctx)end.
 destruct(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ source) as [[sn sx]sb].
 destruct(ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ dest) as [[dn dx]db].
 assert(eq:derives J(Eq(key m X B)(key n x b))).
 {eapply(normal_along_child J p M);[apply under;exact cfg|apply under;exact tab|apply under;exact normal|
    repeat split;apply under;assumption|repeat split;apply under;assumption|apply here|apply under;exact root]. }
 pose(child:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[exact(ArithmeticPairDeductions.first _ _ _ _ _ child)|
 exact(ArithmeticPairDeductions.second _ _ _ _ _ child)|apply under;exact issued].
Qed.
End ArithmeticDevelopedKeepRight.
Print Assumptions ArithmeticDevelopedKeepRight.keep_edge.
Print Assumptions ArithmeticDevelopedKeepRight.along_suffix.
Print Assumptions ArithmeticDevelopedKeepRight.price_along.
Print Assumptions ArithmeticDevelopedKeepRight.at_physical.
Print Assumptions ArithmeticDevelopedKeepRight.normal_at_keep.
Print Assumptions ArithmeticDevelopedKeepRight.at_predecessor.
Print Assumptions ArithmeticDevelopedKeepRight.normal_along_child.
Print Assumptions ArithmeticDevelopedKeepRight.right_route.
Print Assumptions ArithmeticDevelopedKeepRight.normal_price_along.
Print Assumptions ArithmeticDevelopedKeepRight.price_before_beta.
Print Assumptions ArithmeticDevelopedKeepRight.at_recorded.
