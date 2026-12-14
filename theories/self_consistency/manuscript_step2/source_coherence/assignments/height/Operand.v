(** Top beta assignment with an independently typed contractum. Specialize
    the same-context induction at its two actual proof heights after
    recovering the contractum's subject from the original variable cut. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require HeightQuery ComparisonQuery.
From ManuscriptFormationBounds Require HeightCredit.
From ManuscriptSourceAssignments Require TopOperand TaggedLeaves.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptUntaggedEquality Require StagePacket Occurrence.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticBoundedDigits ArithmeticTreeCodes.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation var := (unary TVar).
Local Abbreviation ext := (binary GExtend).

Lemma classifier G e z n A B T (eqn:derives G(Eq A B))(packet:derives G(StagePacket.packet e z n A T)):
 derives G(StagePacket.packet e z n B T).
Proof.
 pose(F:=StagePacket.packet(fun i=>shift_term(e i))(shift_term z)(shift_term n)(Var 0)(shift_term T)).
 assert(E:forall v,inst v F=StagePacket.packet e z n v T).
 { intro v;unfold inst,F;rewrite StagePacket.packet_sub,!instantiate_shift_term.
   apply Occurrence.packet_ext;intro i;apply instantiate_shift_term. }
 pose proof(eq_subst G A B F)as change_type. rewrite !E in change_type. exact(change_type eqn packet).
Qed.

Theorem independent G (e:nat->term) W R d d' D A a h u c tag marks p t l q T other labels n hc hq z
 (src:derives G(model(e 0)(e 1)(Succ(e 0)))) (dst:derives G(model W R(Succ W)))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (body:derives G(row(e 0)(e 1)Tree[TaggedLeaves.proof d (ext D A) a h p;tj d (ext D A)(var a) h]))
 (arg:derives G(row(e 0)(e 1)Tree[c;tj d' D u A]))
 (contractum:derives G(row(e 0)(e 1)Tree[q;tj d' D t T]))
 (arg_tag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)c tag marks))
 (other_tag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q other labels))
 (lookup:derives G(row(e 0)(e 1)Lookup[ext D A;Zero;h])) (index:derives G(row W R Natural[a;Zero]))
 (syntax:derives G(row W R Substitute[Zero;u;var a;t])) (cut:derives G(row W R Substitute[Zero;u;h;l]))
 (code:derives G(row W R Code[tag])) (room:derives G(Le(invoke Substitute[Zero;tag;var a;tag])W))
 (depth:derives G(row(e 0)(e 1)Natural[d';n])) (all:derives G(HeightQuery.level e hc hq))
 (cp:derives G(HeightCredit.fits hc c))(cq:derives G(HeightCredit.fits hq q))
 (bound:derives G(Le z(e 7)))
 (digit:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 6)(ComparisonQuery.pos(e 4)(Add hc hq))z)):
 derives G(And(TaggedLeaves.tags(e 0)(e 2)d (ext D A)a h p)
   (And(row W R Substitute[Zero;tag;var a;other])
   (StagePacket.packet(ComparisonQuery.sites e)z n l T))).
Proof.
 pose(found:=TopOperand.selected G(e 0)(e 1)(e 2)W R d d' D A a h u c tag marks p t l
   src dst tagger body arg arg_tag lookup index syntax cut code room).
 pose(fields:=and_right _ _ _ found). pose(both:=and_right _ _ _ (and_right _ _ _ fields)).
 pose(compare:=HeightQuery.read G e hc hq c q d' D t A T n tag marks other labels z all cp cq
   (and_left _ _ _ fields)contractum depth arg_tag other_tag bound digit).
 apply and_intro;[exact(and_left _ _ _ found)|apply and_intro].
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|
   exact(and_left _ _ _ compare)|exact(and_left _ _ _ both)].
 - exact(classifier _ _ _ _ _ _ _ (symmetry _ _ _ (and_right _ _ _ both))(and_right _ _ _ compare)).
Qed.
Print Assumptions independent.
