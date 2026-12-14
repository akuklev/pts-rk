(** Both children of a lambda through an offset prefix. A zero-length
    prefix preserves the body even when its successor depth lies beyond
    the parent carrier. A nonempty prefix supplies its actual body path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticRankedRedexProgram
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticRankedOccurrenceInduction ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedQueryPath ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedBinderChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation lam:=(binary TLam). Local Abbreviation tag:=ArithmeticRankedRedexProgram.binder_stamp.
Definition body_path p x y:=Or(Eq x y)(prefix p x y).
Definition fields p i j n t l (s:fs):=And(Eq t(lam(s 0)(s 1)))(And(Eq l(tag(s 2)(s 3)(s 4)(s 5)))
 (And(prefix p i(key n(s 0)(s 4)))(body_path p j(key(Succ n)(s 1)(s 5))))).
Definition children p i j n t l:=exists_block 6(rank p)(fields(ren(fun k=>6+k)p)(up 6 i)(up 6 j)(up 6 n)(up 6 t)(up 6 l)Var).
Lemma fields_ext p q i j n t l s v(E:forall k,p k=q k)(H:forall k,k<6->s k=v k):fields p i j n t l s=fields q i j n t l v.
Proof. unfold fields,body_path;repeat rewrite H by lia;rewrite !(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ E);reflexivity. Qed.
Lemma fields_ren p i j n t l s f:rename_formula f(fields p i j n t l s)=fields(ren f p)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)(ren f s).
Proof. unfold fields,body_path,tag;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename,!ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma fields_sub p i j n t l s f:subst_formula f(fields p i j n t l s)=fields(sub f p)(st f i)(st f j)(st f n)(st f t)(st f l)(sub f s).
Proof. unfold fields,body_path,tag;cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst,!ArithmeticDevelopedOffsetPrefix.path_sub,!ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma children_ext p q i j n t l(E:forall k,p k=q k):children p i j n t l=children q i j n t l.
Proof. unfold children;assert(r:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite r;f_equal;apply fields_ext;[intro k;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma children_ren p i j n t l f:rename_formula f(children p i j n t l)=children(ren f p)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l).
Proof. unfold children;rewrite block_rename,fields_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply fields_ext;[intro k;apply up_rename|intros k b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma children_sub p i j n t l f:subst_formula f(children p i j n t l)=children(sub f p)(st f i)(st f j)(st f n)(st f t)(st f l).
Proof. unfold children;rewrite block_subst,fields_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply fields_ext;[intro k;apply lifted_up|intros k b;apply lifts_before;exact b]. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun p _ n t l i j=>children p i j n t l)
 (fun p d n t l i j=>ltac:(apply exists_bounded;unfold fields,body_path;repeat first[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply bounded_eq|apply bounded_and|apply bounded_or]))
 (fun p q d n t l i j E=>children_ext p q i j n t l E)(fun p d n t l i j f=>children_ren p i j n t l f)(fun p d n t l i j f=>children_sub p i j n t l f).
Lemma pack G p i j n t l f x g d a b (et:derives G(Eq t(lam f x)))(el:derives G(Eq l(tag g d a b)))(tb:derives G(Le t(rank p)))(lb:derives G(Le l(rank p)))
 (first:derives G(prefix p i(key n f a)))(second:derives G(body_path p j(key(Succ n)x b))):derives G(children p i j n t l).
Proof.
 pose(P:=ArithmeticBinaryConstructors.LamNode). pose(ta:=left_equality _ _ _ _ et tb). pose(la:=left_equality _ _ _ _ el lb).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)ta)as [fb xb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g d a b(rank p)la)as [[[gb db]ab]bb].
 pose(s:=fun k=>nth k[f;x;g;d;a;b]Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 6(rank p)_ s);[intros [|[|[|[|[|[|k]]]]]] h;first[exact fb|exact xb|exact gb|exact db|exact ab|exact bb|lia]|].
 rewrite fields_sub,!assign_up,(fields_ext _ p _ _ _ _ _ _ s (fun k=>assign_up 6 s(p k)));[repeat first[assumption|apply and_intro]|intros k h;apply assign_before;exact h].
Qed.
Lemma open_children G p i j n t l A (data:derives G(children p i j n t l))
 (go:forall J f s,mv G J f->derives J(fields(ren f p)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)s)->derives J(rename_formula f A)):derives G A.
Proof. eapply(eliminate 6);[|exact data];unfold raise;eapply(go _ (fun k=>6+k) Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End ArithmeticDevelopedBinderChildren.
Print Assumptions ArithmeticDevelopedBinderChildren.pack.
