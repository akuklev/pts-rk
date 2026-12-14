(** Recover the original indexed occurrence even when a price request has
    crossed arbitrarily many physical passes and offsets. The typed source
    and the current occurrence are connected by a single-rooted path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses ArithmeticCheckerFacts
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticRankedOccurrenceInduction ArithmeticLiftedPassStorage
 ArithmeticFusedSelectedQuery ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopySpineImage ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply
 ArithmeticDevelopedLambdaFlow ArithmeticFusedPathClosure ArithmeticDevelopedQueryPath ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedIndexedOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation index:=ArithmeticFusedSelectedQuery.motive.
Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation next:=ArithmeticDevelopedQueryPath.next. Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation book:=ArithmeticFusedOccurrenceCopySpineImage.book.
Definition witness p i j vertex n t l:=And(cell p Zero n t l i j)(path p(code n t l)vertex).
Definition source p i j vertex:=exists_block 3(rank p)(witness(ren(fun k=>3+k)p)(up 3 i)(up 3 j)(up 3 vertex)(Var 2)(Var 1)(Var 0)).
Lemma witness_ext p q i j vertex n t l(eq:forall k,p k=q k):witness p i j vertex n t l=witness q i j vertex n t l.
Proof. unfold witness,cell;rewrite(eq 29),(eq 30),(ArithmeticDevelopedQueryPath.path_ext p q _ _ eq);reflexivity. Qed.
Lemma witness_ren p i j vertex n t l f:rename_formula f(witness p i j vertex n t l)=witness(ren f p)(rn f i)(rn f j)(rn f vertex)(rn f n)(rn f t)(rn f l).
Proof. unfold witness,cell;cbn[rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma witness_sub p i j vertex n t l f:subst_formula f(witness p i j vertex n t l)=witness(sub f p)(st f i)(st f j)(st f vertex)(st f n)(st f t)(st f l).
Proof. unfold witness,cell;cbn[subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticDevelopedQueryPath.path_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma source_ext p q i j vertex(eq:forall k,p k=q k):source p i j vertex=source q i j vertex.
Proof. unfold source;assert(r:rank p=rank q)by(unfold rank;repeat rewrite eq;reflexivity);rewrite r;f_equal;apply witness_ext;intro k;unfold ren;rewrite eq;reflexivity. Qed.
Lemma source_ren p i j vertex f:rename_formula f(source p i j vertex)=source(ren f p)(rn f i)(rn f j)(rn f vertex).
Proof. unfold source;rewrite block_rename,witness_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply witness_ext;intro k;apply up_rename. Qed.
Lemma source_sub p i j vertex f:subst_formula f(source p i j vertex)=source(sub f p)(st f i)(st f j)(st f vertex).
Proof. unfold source;rewrite block_subst,witness_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply witness_ext;intro k;apply lifted_up. Qed.
Definition pack G p i j vertex n t l(N:derives G(Le n(rank p)))(T:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))
 (row:derives G(witness p i j vertex n t l)):derives G(source p i j vertex).
Proof.
 pose(s:=fun k=>nth k[l;t;n]Zero);eapply(ArithmeticWitnessAssignments.witnesses G 3(rank p)_ s);[intros [|[|[|k]]] b;first[exact L|exact T|exact N|lia]|].
 rewrite witness_sub,!assign_up,(witness_ext _ p _ _ _ _ _ _ (fun k=>assign_up 3 s(p k)));exact row.
Defined.
Lemma extend G p i j x y(prev:derives G(source p i j x))(edge:derives G(path p x y)):derives G(source p i j y).
Proof.
 eapply(eliminate 3(rank p));[|exact prev];unfold raise;pose(f:=fun k=>3+k);rewrite source_ren.
 match goal with |-derives (?H::?J) _=>pose(start:=here J H);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(rank p)H)end.
 eapply(pack _ (ren f p)(rn f i)(rn f j)(rn f y)(Var 2)(Var 1)(Var 0));try(rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia).
 apply and_intro;[exact(and_left _ _ _ start)|eapply ArithmeticFusedPathClosure.compose;[exact(and_right _ _ _ start)|lift m edge ArithmeticDevelopedQueryPath.path_ren]].
Qed.
Definition covered p (_:term)n t l i j:=Or(shape true t)(source p i j(code n t l)).
Definition image:=ArithmeticRankedOccurrenceInduction.Motive covered
 (fun p d n t l i j=>ltac:(apply bounded_or;[apply exists_bounded,bounded_eq|apply exists_bounded,bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticDevelopedQueryPath.path_bounded]]))
 (fun p q d n t l i j eq=>ltac:(unfold covered;rewrite(source_ext p q _ _ _ eq);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold covered;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,source_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold covered;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub,source_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Lemma seed G p n t l i j(N:derives G(Le n(rank p)))(T:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))
 (asked:derives G(key(canon index)true p n t l i j)):derives G(covered p Zero n t l i j).
Proof.
 eapply or_elim;[exact asked|apply or_left|apply or_right].
 - eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language _ true(ArithmeticUniformRankedNodes.pars p)t l n i j);[eapply and_right;apply here|].
   intros J f s m b hit;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;exact(and_left _ _ _ hit).
 - eapply(pack _ p i j(code n t l)n t l);[apply under;exact N|apply under;exact T|apply under;exact L|].
   apply and_intro;[eapply and_left;apply here|apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;apply under;assumption].
Qed.
Lemma offset_lambda G p k a t u(edge:derives G(ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k a t u))(head:derives G(shape true t)):
 derives G(shape true u).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U T m b;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose(op:=ArithmeticFusedOccurrenceCopyOffsetEdge.read J(ren f p)(rn f k)(rn f a)(rn f t)(rn f u)Y U
 (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ b)
 (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)
 ltac:(lift m edge ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren)).
 exact(ArithmeticDevelopedLambdaFlow.offset J _ Y U _ _ _ _(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)op
 ltac:(lift m head ArithmeticFusedOccurrenceCopyHead.shape_ren)).
Qed.
Definition retained G p q s i j (offsetting:bool)(ranges:room G p s)(r:derives G(ready p q))
 (op:derives G(if offsetting then ArithmeticDevelopedQueryPath.shift p s else ArithmeticDevelopedQueryPath.pass p s))
 (old:derives G(covered p Zero(s 0)(s 1)(s 2)i j)):
 derives G(Or(shape true(s 4))(source p i j(next offsetting s))).
Proof.
 eapply or_elim;[exact old|apply or_left|apply or_right].
 - destruct offsetting.
   + eapply offset_lambda;[apply under;eapply and_left;do 2 eapply and_right;exact op|apply here].
   + eapply ArithmeticDevelopedLambdaFlow.sweep;[apply under;do 3 eapply and_right;exact r|apply under;eapply and_left;exact op|apply here].
 - eapply extend;[apply here|apply under;exact(ArithmeticDevelopedQueryPath.one G p s offsetting ranges op)].
Defined.
Lemma node G p q s i j B(ranges:room G p s)(r:derives G(ready p q))(table:derives G(book image p i j B)):
 derives G(ArithmeticFusedOccurrenceCopyQuerySpan.point index p B i j s).
Proof.
 apply and_intro.
 - apply imp_intro;eapply ArithmeticFusedOccurrenceCopySpineImage.insert;[apply under;exact table|apply under;apply ranges;lia|apply under;apply ranges;lia|apply under;apply ranges;lia|].
   eapply seed;[apply under;apply ranges;lia|apply under;apply ranges;lia|apply under;apply ranges;lia|apply here].
 - apply and_intro;apply imp_intro,imp_intro.
   all:match goal with |-derives (?incoming::?motion::?prior) _=>pose(J:=incoming::motion::prior);pose(edge:=under _ incoming _ (here prior motion));
        assert(live:derives J(book image p i j B))by(do 2 apply under;exact table);
        assert(b:room J p s)by(intros k lt0;do 2 apply under;apply ranges;exact lt0);
        pose(start:=ArithmeticFusedOccurrenceCopySpineImage.read J image p i j B(s 0)(s 1)(s 2)live(b 0 ltac:(lia))(b 1 ltac:(lia))(b 2 ltac:(lia))(here _ incoming));
        assert(pass0:derives J(ready p q))by(do 2 apply under;exact r)end.
   + exact(ArithmeticFusedOccurrenceCopySpineImage.insert J image p i j B(s 3)(s 4)(s 2)live(b 3 ltac:(lia))(b 4 ltac:(lia))(b 2 ltac:(lia))(retained J p q s i j true b pass0 edge start)).
   + exact(ArithmeticFusedOccurrenceCopySpineImage.insert J image p i j B(s 0)(s 4)(s 5)live(b 0 ltac:(lia))(b 4 ltac:(lia))(b 5 ltac:(lia))(retained J p q s i j false b pass0 edge start)).
Qed.
Lemma closed G p q i j B(table:derives G(book image p i j B))(r:derives G(ready p q)):
 derives G(ArithmeticFusedOccurrenceCopyQuerySpan.laws index p B i j).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k);pose(m:=fun A(v:derives G A)=>push 7(rank p)G A v).
 unfold up;eapply(node _ (ren f p)(ren f q)Var);[intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b| |].
 - pose proof(m _ r)as c;unfold raise in c;rewrite ArithmeticLiftedPassStorage.ready_ren in c;exact c.
 - pose proof(m _ table)as c;unfold raise in c;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in c;exact c.
Qed.
Theorem recover G p q n t l i j(N:derives G(Le n(rank p)))(T:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))
 (r:derives G(ready p q))(history:derives G(span index p n t l i j))(neutral:derives G(Not(shape true t))):
 derives G(source p i j(code n t l)).
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G image p i j);intros J f B m price table;rewrite source_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 pose(cl:=closed J(ren f p)(ren f q)(rn f i)(rn f j)B table ltac:(lift m r ArithmeticLiftedPassStorage.ready_ren)).
 pose(mem:=ArithmeticFusedOccurrenceCopyQuerySpan.specialize J index(ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)B price ltac:(lift m history ArithmeticFusedOccurrenceCopyQuerySpan.span_ren) cl).
 pose(found:=ArithmeticFusedOccurrenceCopySpineImage.read J image(ren f p)(rn f i)(rn f j)B(rn f n)(rn f t)(rn f l)table
 ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ N))ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ T))ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ L))mem).
 eapply or_elim;[exact found|apply false_elim;eapply imp_elim;[apply under;pose proof(m _ neutral)as c;unfold Not in c;cbn[rename_formula]in c;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in c;exact c|apply here]|apply here].
Qed.
End ArithmeticDevelopedIndexedOrigin.
Print Assumptions ArithmeticDevelopedIndexedOrigin.recover.
