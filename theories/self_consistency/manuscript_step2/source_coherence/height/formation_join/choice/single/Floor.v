(** Any typed judgment in an extended context has two strict proof edges.
    This lower bound applies to every candidate proof, including conversion. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonNodes Require ClauseView NodeView.
From ManuscriptFormationGraph Require Children RuleGraph CutClause.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticTreeDeductions
 ArithmeticTypedSourceApplicationRules ArithmeticSuccessorDeductions ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation nilctx:=(cj(nc 0)(atom GEmpty)).
Local Abbreviation ext:=(binary GExtend).

Lemma positive G W R V H c j h (raw:derives G(model W R(Succ W)))(measures:derives G(Depth.model V H))
 (old:derives G(row W R Tree[c;j]))(depth:derives G(Depth.tree V H c h))(nonempty:derives G(Imp(Eq nilctx j)Bot)):
 derives G(Le(Succ Zero)h).
Proof.
 apply(CutClause.tree G W R c j _ raw old).
 intros k J f a cs move label canonical kids guard tests.
 destruct k eqn:which;[exact(false_elim _ _ (imp_elim _ _ _ (move _ nonempty)label))|..].
 all: pose proof(move _ raw)as M;rewrite model_rename in M;
   pose proof(move _ measures)as D;rewrite Depth.model_ren in D;
   pose proof(move _ depth)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht.
 all:eapply(Children.open_list _ _ _ _ _ _ _ _ _ _ _ _ M D canonical kids ht);
   intros I g ps more length0 shape rows;
   pose(child:=snd(snd(rows 0 ltac:(cbn;lia))));
   eapply(Children.open_below _ _ _ _ _ _ child);intros K l jh mv0 lower actual;
   exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))lower).
Qed.

Lemma first_nonempty G k a d D A s T
 (label:derives G(Eq(ClauseView.judgment_of k a)(tj d(ext D A)s T))):
 derives G(Imp(Eq nilctx(nth 0(ClauseView.subjudgments k a)Zero))Bot).
Proof.
 destruct k;apply imp_intro;match goal with |-derives (?F::?C) _=>pose(bad:=here C F)end.
 3-6:eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|exact bad].
 all:destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ label)as [_ [C _]];
   pose(fields:=ArithmeticTreeDeductions.unary_injective _ GEmpty _ _ bad);
   pose(eq:=ArithmeticPairDeductions.second _ _ _ _ _ fields);
   eapply ArithmeticTreeDeductions.unary_small with(i:=tag_number GEmpty);[cbn;lia|];
   apply ArithmeticEquality.symmetry;eapply ArithmeticEquality.transitivity;[exact eq|apply under;exact C].
Qed.

Theorem extended G W R V H c d D A s T h (raw:derives G(model W R(Succ W)))(measures:derives G(Depth.model V H))
 (old:derives G(row W R Tree[c;tj d(ext D A)s T]))(depth:derives G(Depth.tree V H c h)):
 derives G(Le(numeral 2)h).
Proof.
 apply(NodeView.from_tree G W R c d(ext D A)s T _ raw old).
 intros k J f a cs move bounds canonical label kids tests guards.
 pose proof(move _ raw)as M;rewrite model_rename in M.
 pose proof(move _ measures)as D0;rewrite Depth.model_ren in D0.
 pose proof(move _ depth)as parent;unfold Depth.tree in parent;rewrite DepthView.row_ren in parent.
 pose(different:=first_nonempty J k a (rn f d)(rn f D)(rn f A)(rn f s)(rn f T)label).
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ _ _ _ M D0 canonical kids parent).
 intros I g ps more len shape rows.
 pose(physical:=rows 0 ltac:(destruct k;cbn;lia)).
 pose proof(more _ M)as M1;rewrite model_rename in M1.
 pose proof(more _ D0)as D1;rewrite Depth.model_ren in D1.
 eapply(Children.open_below _ _ _ _ _ _ (snd(snd physical)));intros K l ch next less actual.
 pose proof(next _ M1)as MK;rewrite model_rename in MK.
 pose proof(next _ D1)as DK;rewrite Depth.model_ren in DK.
 pose proof(next _ (fst physical))as src;rewrite fact_rename in src.
 pose(one:=positive _ _ _ _ _ _ _ _ MK DK src actual(next _ (more _ different))).
 exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ one)less).
Qed.
Print Assumptions extended.
