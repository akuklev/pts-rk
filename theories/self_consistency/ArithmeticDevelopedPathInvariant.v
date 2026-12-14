(** Bounded induction from an individual indexed origin along the physical
    offsets and passes. The predicate may carry two fixed arithmetic
    parameters, including independent observer tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticClauseFormula
 ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySpineImage ArithmeticFusedOccurrenceCopyTree ArithmeticFusedPathClosure
 ArithmeticDevelopedQueryPath ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPathInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation test A p:=(ArithmeticRankedOccurrenceInduction.test A p Zero).
Local Abbreviation book:=ArithmeticFusedOccurrenceCopySpineImage.book. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition depth (s:nat->term)(offsetting:bool):=if offsetting then s 3 else s 0.
Definition label (s:nat->term)(offsetting:bool):=if offsetting then s 2 else s 5.
Definition motion p s(offsetting:bool):=if offsetting then ArithmeticDevelopedQueryPath.shift p s else ArithmeticDevelopedQueryPath.pass p s.
Definition advances G A p i j:=forall J f s bit,mv G J f->room J(ren f p)s->derives J(motion(ren f p)s bit)->
 derives J(test A(ren f p)(s 0)(s 1)(s 2)(rn f i)(rn f j))->derives J(test A(ren f p)(depth s bit)(s 4)(label s bit)(rn f i)(rn f j)).
Lemma closed G A p i j B (entries:derives G(book A p i j B))(flow:advances G A p i j):derives G(ArithmeticDevelopedQueryPath.closed p B).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k);pose(J:=context 7(rank p)G).
 assert(m:mv G J f)by(intros Z h;exact(push 7(rank p)G Z h)).
 pose proof(m _ entries)as table;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in table.
 assert(r:room J(ren f p)Var)by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 apply and_intro;apply imp_intro,imp_intro.
 all:match goal with |-derives (?incoming::?op::?prior) _=>pose(K:=incoming::op::prior);assert(m0:mv G K f)by(intros Z h;do 2 apply under;apply m;exact h);
     assert(b:room K(ren f p)Var)by(intros k h;do 2 apply under;apply r;exact h);
     pose(tab:=under _ incoming _ (under J op _ table));pose(edge:=under _ incoming _ (here J op));
     pose(start:=ArithmeticFusedOccurrenceCopySpineImage.read K A(ren f p)(rn f i)(rn f j)(rn f B)(Var 0)(Var 1)(Var 2)tab(b 0 ltac:(lia))(b 1 ltac:(lia))(b 2 ltac:(lia))(here _ incoming))end.
 - exact(ArithmeticFusedOccurrenceCopySpineImage.insert K A(ren f p)(rn f i)(rn f j)(rn f B)(Var 3)(Var 4)(Var 2)tab(b 3 ltac:(lia))(b 4 ltac:(lia))(b 2 ltac:(lia))(flow K f Var true m0 b edge start)).
 - exact(ArithmeticFusedOccurrenceCopySpineImage.insert K A(ren f p)(rn f i)(rn f j)(rn f B)(Var 0)(Var 4)(Var 5)tab(b 0 ltac:(lia))(b 4 ltac:(lia))(b 5 ltac:(lia))(flow K f Var false m0 b edge start)).
Qed.
Definition stable G A p i j:=forall J f,mv G J f->advances J A(ren f p)(rn f i)(rn f j).
Definition bounds G p n t l:=(derives G(Le n(rank p))*derives G(Le t(rank p))*derives G(Le l(rank p)))%type.
Theorem along G A p i j n t l m u a (b:bounds G p n t l)(c:bounds G p m u a)
 (path0:derives G(path p(code n t l)(code m u a)))(seed:derives G(test A p n t l i j))(flow:stable G A p i j):derives G(test A p m u a i j).
Proof.
 destruct b as [[bn bt] bl];destruct c as [[cm cu] ca].
 eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G A p i j);intros J f B move price table.
 rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose proof(move _ path0)as route;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in route.
 pose(closure:=closed J A(ren f p)(rn f i)(rn f j)B table(flow J f move)).
 eapply ArithmeticFusedOccurrenceCopySpineImage.read;[exact table|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ cm)|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ cu)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ ca)|].
 eapply ArithmeticFusedPathClosure.use_link;[exact(and_right _ _ _ (and_right _ _ _ route))|exact price|rewrite ArithmeticDevelopedQueryPath.condition_at;exact closure|].
 eapply ArithmeticFusedOccurrenceCopySpineImage.insert;[exact table|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ bn)|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ bt)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ bl)|].
 pose proof(move _ seed)as h;rewrite ArithmeticRankedOccurrenceInduction.test_rename in h;exact h.
Qed.
End ArithmeticDevelopedPathInvariant.
Print Assumptions ArithmeticDevelopedPathInvariant.along.
