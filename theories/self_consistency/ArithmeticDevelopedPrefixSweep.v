(** Project a swept offset of an application to the actual shifted
    children and their registered paths from the two original children. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticDevelopedOffsetChildren ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedOffsetSpine ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyPositionTrack
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticSourceModelWitnesses ArithmeticCallSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPrefixSweep.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Lemma left_bounds G p n f x g l b (src:bounds G p n(app f x)(tag g l b)):bounds G p n f l.
Proof.
 destruct src as [[bn bt]bl];pose(P:=ArithmeticBinaryConstructors.AppNode).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)bt)as [bf _].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g Zero l b(rank p)bl)as [[[_ _]fl]_].
 repeat split;assumption.
Qed.
Lemma right_bounds G p n f x g l b (src:bounds G p n(app f x)(tag g l b)):bounds G p n x b.
Proof.
 destruct src as [[bn bt]bl];pose(P:=ArithmeticBinaryConstructors.AppNode).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)bt)as [_ bx].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g Zero l b(rank p)bl)as [[[_ _]_]fb].
 repeat split;assumption.
Qed.
Theorem located G p q n f x g l b m t a level y h X (mp:derives G(ArithmeticUniformStampObservers.models p))
 (src:bounds G p n(app f x)(tag g l b))(dst:bounds G p m t a)(pre:derives G(path p(key n(app f x)(tag g l b))(key m t a)))
 (pass:derives G(seen q level t a y h))
 (go:forall J z s,mv G J z->derives J(Eq(rn z t)(app(s 0)(s 1)))->
 derives J(Eq(rn z a)(tag(s 2)(s 3)(s 4)))->bounds J(ren z p)(rn z n)(rn z f)(rn z l)->bounds J(ren z p)(rn z m)(s 0)(s 3)->
 bounds J(ren z p)(rn z n)(rn z x)(rn z b)->bounds J(ren z p)(rn z m)(s 1)(s 4)->
 derives J(path(ren z p)(key(rn z n)(rn z f)(rn z l))(key(rn z m)(s 0)(s 3)))->
 derives J(path(ren z p)(key(rn z n)(rn z x)(rn z b))(key(rn z m)(s 1)(s 4)))->
 derives J(seen(ren z q)(rn z level)(app(s 0)(s 1))(tag(s 2)(s 3)(s 4))(rn z y)(rn z h))->derives J(rename_formula z X)):derives G X.
Proof.
 pose(data:=ArithmeticDevelopedOffsetSpine.project G p n f x g l b m t a mp src dst pre).
 eapply(ArithmeticDevelopedOffsetChildren.open_children G p(key n f l)(key n x b)m t a _ data);intros J z s ext fields.
 rewrite !ArithmeticFusedOccurrenceCopyTree.key_ren in fields.
 pose(et:=and_left _ _ _ fields). pose(el:=and_left _ _ _ (and_right _ _ _ fields)).
 destruct(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)as [[bm bt]bl].
 assert(c:bounds J(ren z p)(rn z m)(app(s 0)(s 1))(tag(s 2)(s 3)(s 4))).
 { repeat split;[exact bm|exact(left_equality _ _ _ _ et bt)|exact(left_equality _ _ _ _ el bl)]. }
 eapply(go J z s ext et el(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext(left_bounds G p n f x g l b src))
 (left_bounds J(ren z p)(rn z m)(s 0)(s 1)(s 2)(s 3)(s 4)c)
 (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext(right_bounds G p n f x g l b src))
 (right_bounds J(ren z p)(rn z m)(s 0)(s 1)(s 2)(s 3)(s 4)c));[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fields)))|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fields)))|].
 pose proof(ext _ pass)as op;unfold seen in op;rewrite ArithmeticLiftedPassProgram.fact_ren in op.
 eapply ArithmeticFactTransport.transport;[|exact op];repeat first[split|exact tt|apply eq_reflexivity|exact et|exact el].
Qed.
Theorem both_children G p q n f x g l b m t a level y h X (mp:derives G(ArithmeticUniformStampObservers.models p))
 (src:bounds G p n(app f x)(tag g l b))(dst:bounds G p m t a)(pre:derives G(path p(key n(app f x)(tag g l b))(key m t a)))
 (pass:derives G(seen q level t a y h))
 (go:forall J z s,mv G J z->bounds J(ren z p)(rn z n)(rn z f)(rn z l)->bounds J(ren z p)(rn z m)(s 0)(s 3)->
 bounds J(ren z p)(rn z n)(rn z x)(rn z b)->bounds J(ren z p)(rn z m)(s 1)(s 4)->
 derives J(path(ren z p)(key(rn z n)(rn z f)(rn z l))(key(rn z m)(s 0)(s 3)))->
 derives J(path(ren z p)(key(rn z n)(rn z x)(rn z b))(key(rn z m)(s 1)(s 4)))->
 derives J(seen(ren z q)(rn z level)(app(s 0)(s 1))(tag(s 2)(s 3)(s 4))(rn z y)(rn z h))->derives J(rename_formula z X)):derives G X.
Proof.
 eapply(located G p q n f x g l b m t a level y h X mp src dst pre pass).
 intros J z s ext source_term source_mark;exact(go J z s ext).
Qed.
Theorem children G p q n f x g l b m t a level y h X (mp:derives G(ArithmeticUniformStampObservers.models p))
 (src:bounds G p n(app f x)(tag g l b))(dst:bounds G p m t a)(pre:derives G(path p(key n(app f x)(tag g l b))(key m t a)))
 (pass:derives G(seen q level t a y h))
 (go:forall J z s,mv G J z->bounds J(ren z p)(rn z n)(rn z f)(rn z l)->bounds J(ren z p)(rn z m)(s 0)(s 3)->
 derives J(path(ren z p)(key(rn z n)(rn z f)(rn z l))(key(rn z m)(s 0)(s 3)))->
 derives J(path(ren z p)(key(rn z n)(rn z x)(rn z b))(key(rn z m)(s 1)(s 4)))->
 derives J(seen(ren z q)(rn z level)(app(s 0)(s 1))(tag(s 2)(s 3)(s 4))(rn z y)(rn z h))->derives J(rename_formula z X)):derives G X.
Proof.
 eapply(both_children G p q n f x g l b m t a level y h X mp src dst pre pass).
 intros J z s ext start stop arg_start arg_stop;exact(go J z s ext start stop).
Qed.
End ArithmeticDevelopedPrefixSweep.
Print Assumptions ArithmeticDevelopedPrefixSweep.children.
