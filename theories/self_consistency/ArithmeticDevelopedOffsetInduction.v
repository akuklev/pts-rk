(** EA induction on the registered offset prefix, retaining the depth,
    term and physical mark of each observation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticClauseFormula
 ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySpineImage ArithmeticFusedOccurrenceCopyTree ArithmeticFusedPathClosure
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation test A p:=(ArithmeticRankedOccurrenceInduction.test A p Zero).
Local Abbreviation book:=ArithmeticFusedOccurrenceCopySpineImage.book. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition advances G A p i j:=forall J f s,mv G J f->room J(ren f p)s->derives J(ArithmeticDevelopedQueryPath.shift(ren f p)s)->
 derives J(test A(ren f p)(s 0)(s 1)(s 2)(rn f i)(rn f j))->derives J(test A(ren f p)(s 3)(s 4)(s 2)(rn f i)(rn f j)).
Lemma closed G A p i j B (entries:derives G(book A p i j B))(flow:advances G A p i j):derives G(ArithmeticDevelopedOffsetPrefix.closed p B).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k);pose(J:=context 7(rank p)G).
 assert(m:mv G J f)by(intros Z h;exact(push 7(rank p)G Z h)).
 pose proof(m _ entries)as table;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in table.
 assert(r:room J(ren f p)Var)by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 apply imp_intro,imp_intro.
 all:match goal with |-derives (?incoming::?op::?prior) _=>pose(K:=incoming::op::prior);assert(m0:mv G K f)by(intros Z h;do 2 apply under;apply m;exact h);
     assert(b:room K(ren f p)Var)by(intros k h;do 2 apply under;apply r;exact h);
     pose(tab:=under _ incoming _ (under J op _ table));pose(edge:=under _ incoming _ (here J op));
     pose(start:=ArithmeticFusedOccurrenceCopySpineImage.read K A(ren f p)(rn f i)(rn f j)(rn f B)(Var 0)(Var 1)(Var 2)tab(b 0 ltac:(lia))(b 1 ltac:(lia))(b 2 ltac:(lia))(here _ incoming))end.
 exact(ArithmeticFusedOccurrenceCopySpineImage.insert K A(ren f p)(rn f i)(rn f j)(rn f B)(Var 3)(Var 4)(Var 2)tab(b 3 ltac:(lia))(b 4 ltac:(lia))(b 2 ltac:(lia))(flow K f Var m0 b edge start)).
Qed.
Definition stable G A p i j:=forall J f,mv G J f->advances J A(ren f p)(rn f i)(rn f j).
Definition bounds G p n t l:=(derives G(Le n(rank p))*derives G(Le t(rank p))*derives G(Le l(rank p)))%type.
Theorem along G A p i j n t l m u a (b:bounds G p n t l)(c:bounds G p m u a)
 (path0:derives G(path p(code n t l)(code m u a)))(seed:derives G(test A p n t l i j))(flow:stable G A p i j):derives G(test A p m u a i j).
Proof.
 destruct b as [[bn bt] bl];destruct c as [[cm cu] ca].
 eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G A p i j);intros J f B move price table.
 rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose proof(move _ path0)as route;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in route.
 pose(closure:=closed J A(ren f p)(rn f i)(rn f j)B table(flow J f move)).
 eapply ArithmeticFusedOccurrenceCopySpineImage.read;[exact table|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ cm)|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ cu)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ ca)|].
 eapply ArithmeticFusedPathClosure.use_link;[exact(and_right _ _ _ (and_right _ _ _ route))|exact price|rewrite ArithmeticDevelopedOffsetPrefix.condition_at;exact closure|].
 eapply ArithmeticFusedOccurrenceCopySpineImage.insert;[exact table|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ bn)|
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ bt)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ bl)|].
 pose proof(move _ seed)as h;rewrite ArithmeticRankedOccurrenceInduction.test_rename in h;exact h.
Qed.
Definition mark_test (_:nat->term)(_ _ _ l expected _:term):=Eq l expected.
Definition label_motive:=ArithmeticRankedOccurrenceInduction.Motive mark_test
 (fun _ _ _ _ _ _ _=>bounded_eq _ _)(fun _ _ _ _ _ _ _ _ _=>eq_refl)
 (fun _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl).
Theorem same_label G p n t l m u a (src:bounds G p n t l)(dst:bounds G p m u a)(prefix:derives G(path p(code n t l)(code m u a))):derives G(Eq a l).
Proof. eapply(along G label_motive p l Zero n t l m u a src dst prefix);[apply eq_reflexivity|intros J f ext K g s more fit shifted old;exact old]. Qed.
End ArithmeticDevelopedOffsetInduction.
Print Assumptions ArithmeticDevelopedOffsetInduction.along.
Print Assumptions ArithmeticDevelopedOffsetInduction.same_label.
