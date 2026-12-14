(** The prices demanded of a lambda returned by a physical firing are
    the two formation grades of a particular original product-typed
    occurrence. Its actual offset-and-pass path ends at the firing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticUniformSweepActions ArithmeticClauseRenaming ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticDomainSyntax ArithmeticFactTransport
 ArithmeticCallArguments ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedLookupInterfaces
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepSite
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedTable ArithmeticDevelopedSourceDecode ArithmeticDevelopedIssuedSource ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedIndexedOrigin ArithmeticDevelopedIndexedReturn ArithmeticDevelopedQueryPath ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineReturn
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedSelectedOperandLookup
 ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticRankedOccurrenceInduction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFiringOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation query:=ArithmeticFusedSelectedQuery.code.
Local Abbreviation props:=ArithmeticFusedSelectedIndexedQuery.matrix. Local Abbreviation name:=ArithmeticFusedSelectedIndexedQuery.key.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell. Local Abbreviation store:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation index:=ArithmeticFusedSelectedQuery.motive. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation permitted:=ArithmeticDevelopedSourcePolicy.permission. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.

Definition limits p (s:nat->term):=And(Le(s 4)(rank p))(And(Le(s 8)(rank p))(Le(s 9)(rank p))).
Definition point X Z P w p endpoint i j (s:nat->term):=And(props X Z P w(query Zero(s 4)(s 8)(s 9)i j)s)(And(limits p s)(path p(code(s 4)(s 8)(s 9))endpoint)).
Definition rooted X Z P w p vertex i j:=exists_block 18(width X w)
 (point(ArithmeticSelectedStampWitness.lift 18 X)(up 18 Z)(ArithmeticOffsetSubstitutionSetup.up_parameters 18 P)(ren(fun k=>18+k)w)
 (ren(fun k=>18+k)p)(up 18 vertex)(up 18 i)(up 18 j)Var).
Lemma point_ext X Z P w v p q e i j s a(E:forall k,w k=v k)(H:forall k,p k=q k)(B:forall k,k<18->s k=a k):
 point X Z P w p e i j s=point X Z P v q e i j a.
Proof. assert(bnd:rank p=rank q)by(unfold rank;repeat rewrite H;reflexivity). unfold point,limits;rewrite bnd,(B 4),(B 8),(B 9) by lia;rewrite(ArithmeticFusedSelectedIndexedQuery.matrix_ext X Z P w v _ s a E B),(ArithmeticDevelopedQueryPath.path_ext p q _ _ H);reflexivity. Qed.
Lemma point_ren X Z P w p e i j s f:rename_formula f(point X Z P w p e i j s)=point(rx f X)(rn f Z)(rp f P)(ren f w)(ren f p)(rn f e)(rn f i)(rn f j)(ren f s).
Proof. unfold point,limits;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren,ArithmeticFusedSelectedIndexedQuery.matrix_ren,ArithmeticFusedSelectedQueryTable.code_ren,ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma point_sub X Z P w p e i j s f:subst_formula f(point X Z P w p e i j s)=point(sx f X)(st f Z)(sp f P)(sub f w)(sub f p)(st f e)(st f i)(st f j)(sub f s).
Proof. unfold point,limits;cbn[subst_formula];rewrite ArithmeticUniformSweepActions.rank_sub,ArithmeticFusedSelectedIndexedQuery.matrix_sub,ArithmeticDevelopedQueryPath.path_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;unfold query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma width_ren X w f:rn f(width X w)=width(rx f X)(ren f w).
Proof. reflexivity. Qed.
Lemma rooted_ren X Z P w p e i j f:rename_formula f(rooted X Z P w p e i j)=rooted(rx f X)(rn f Z)(rp f P)(ren f w)(ren f p)(rn f e)(rn f i)(rn f j).
Proof. unfold rooted;rewrite block_rename,point_ren,ArithmeticSelectedStampWitness.ren_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_rename,!up_rename,width_ren;f_equal;apply point_ext;[intro k;apply up_rename|intro k;apply up_rename|intros k b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Definition pack G X Z P w p vertex i j s(bounds:forall h,h<18->derives G(Le(s h)(width X w)))(data:derives G(point X Z P w p vertex i j s)):derives G(rooted X Z P w p vertex i j).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 18(width X w)_ s bounds);rewrite point_sub,ArithmeticSelectedStampWitness.assign_lift,ArithmeticOffsetSubstitutionSetup.parameters_assign,!assign_up.
 erewrite point_ext;[exact data|intro k;apply assign_up|intro k;apply assign_up|intros k b;apply assign_before;exact b]. Defined.
Lemma decoded G X Z P w p B n t l i j endpoint (tab:derives G(book X Z P w B))(eqB:derives G(Eq(p 29)B))(eqV:derives G(Eq(p 30)(cap X w)))
 (bn:derives G(Le n(rank p)))(bt:derives G(Le t(rank p)))(bl:derives G(Le l(rank p)))
 (c:derives G(cell p Zero n t l i j))(reach:derives G(path p(code n t l)endpoint)):derives G(rooted X Z P w p endpoint i j).
Proof.
 pose(k:=query Zero n t l i j). pose(issued:=ArithmeticDevelopedIssuedSource.transferred G p B(cap X w)Zero n t l i j eqB eqV c).
 pose proof(ArithmeticFusedSelectedQuery.read G(store p B(cap X w))(ArithmeticFusedSelectedIndexedTable.predicate X Z P w)Zero n t l i j tab issued)as value.
 rewrite ArithmeticFusedSelectedIndexedTable.pred_inst in value.
 eapply(ArithmeticDevelopedIssuedSource.open_bounded G X Z P w k _ value);intros J f s m ranges contents;rewrite rooted_ren.
 unfold k in contents;rewrite ArithmeticFusedSelectedQueryTable.code_ren in contents;rewrite width_ren in ranges.
 eapply(pack J(rx f X)(rn f Z)(rp f P)(ren f w)(ren f p)(rn f endpoint)(rn f i)(rn f j)s ranges).
 pose(eq:=and_left _ _ _ contents).
 pose(arg:=ArithmeticCallArguments.argument J ArithmeticCheckerProgram.Context ArithmeticCheckerProgram.Context [Zero;rn f n;rn f t;rn f l;rn f i;rn f j][Zero;s 4;s 8;s 9;s 13;s 15]).
 pose(change:=ArithmeticCallCongruence.pair_equal J _ _ _ _(arg 1 eq)(ArithmeticCallCongruence.pair_equal J _ _ _ _(arg 2 eq)(arg 3 eq))).
 apply and_intro.
 - apply and_intro;[|exact(and_right _ _ _ contents)].
   eapply ArithmeticCallArguments.call_equal;[reflexivity|intros [|[|[|[|[|[|k1]]]]]] b;first[apply eq_reflexivity|exact(arg 4 eq)|exact(arg 5 eq)|cbn in b;lia]].
 - apply and_intro.
   {unfold limits;repeat apply and_intro; eapply ArithmeticOrderDeductions.left_equality;
     [exact(arg 1 eq)| |exact(arg 2 eq)| |exact(arg 3 eq)|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(m _ bn)|exact(m _ bt)|exact(m _ bl)]. }
   pose(cast:=eq_subst J _ _(path(ren S(ren f p))(Var 0)(shift_term(rn f endpoint)))change).
   unfold inst in cast;rewrite !ArithmeticDevelopedQueryPath.path_sub,!instantiate_shift_term in cast.
   match type of cast with derives _ (path ?p1 _ _) -> derives _ (path ?p2 _ _) =>
    rewrite (ArithmeticDevelopedQueryPath.path_ext p1 (ren f p) _ _ (fun k=>instantiate_shift_term _ _)),
      (ArithmeticDevelopedQueryPath.path_ext p2 (ren f p) _ _ (fun k=>instantiate_shift_term _ _)) in cast end.
   apply cast;pose proof(m _ reach)as r;rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in r;exact r.
Qed.
Lemma locate G X Z P w p B endpoint i j(tab:derives G(book X Z P w B))(eqB:derives G(Eq(p 29)B))(eqV:derives G(Eq(p 30)(cap X w)))
 (found:derives G(ArithmeticDevelopedIndexedOrigin.source p i j endpoint)):derives G(rooted X Z P w p endpoint i j).
Proof.
 eapply(eliminate 3(rank p));[|exact found];unfold raise;pose(f:=fun k=>3+k);rewrite rooted_ren.
 match goal with |-derives (?H::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(rank p)H);pose(witness:=here J H)end.
 eapply(decoded _ (rx f X)(rn f Z)(rp f P)(ren f w)(ren f p)(rn f B)(Var 2)(Var 1)(Var 0));
 [lift m tab ArithmeticFusedSelectedIndexedTable.book_ren|exact(m _ eqB)|pose proof(m _ eqV)as e;cbn[rename_formula]in e;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in e;exact e| | | |exact(and_left _ _ _ witness)|exact(and_right _ _ _ witness)];
 rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia.
Qed.

Theorem at_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j
 (allow:derives G(ArithmeticUniformSweepSite.allowed(permitted X Z P w base Q U D V T oh th)p q))
 (ready:derives G(ArithmeticLiftedPassStorage.ready p q))(edge:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (row:derives G(ArithmeticRankedRedexCases.entry(pars p)d n t l g h))(neutral:derives G(Not(shape true t)))(lambda:derives G(shape true u))
 (ask:derives G(key(fixed seed)true p n t l i j))(f:=env p):
 derives G(rooted(sx f X)(st f Z)(sp f P)(sub f w)p(code n t l)i j).
Proof.
 pose(fields:=ArithmeticRankedCompactRows.field G(pars p)d n t l g h).
 pose(wide:=ArithmeticDevelopedIndexedReturn.granted X Z P w base Q U D V T oh th G p q n t l i j allow ask).
 pose(narrow:=ArithmeticFusedOccurrenceCopySpineReturn.recover G index p q n t l u a d g h i j ready edge row lambda wide).
 pose(walk:=ArithmeticFusedOccurrenceCopyShiftQuery.extract G index p n t l i j(fields 1 row)(fields 2 row)(fields 3 row)narrow).
 pose(data:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q allow).
 eapply(locate G(sx f X)(st f Z)(sp f P)(sub f w)p(st f Q));[field data|field data|field data|].
 exact(ArithmeticDevelopedIndexedOrigin.recover G p q n t l i j(fields 1 row)(fields 2 row)(fields 3 row)ready walk neutral).
Qed.
End ArithmeticDevelopedFiringOrigin.
Print Assumptions ArithmeticDevelopedFiringOrigin.at_return.
