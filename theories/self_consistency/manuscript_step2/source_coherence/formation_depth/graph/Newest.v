(** Regularity for a physical application at (Pi (U b) (var 0)).
    The result subject is the actual operand. Its typing, tags and depth
    all refer to the second original proof digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require AppView Application Children MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets SubjectTags Storage TagInductionRules.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticStructuralCallBounds ArithmeticTreeDeductions
 ArithmeticSubstitutionVariableValues ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation newest:=(unary TVar(nc 0)).
Definition claim d D f u y:=tj d D(binary TApp f u)y.
Definition code d D b f u y cs:=pair_term(claim d D f u y)(pair_term(AppView.key d D (U b)newest f u)cs).
Lemma selected G W R u y (raw:derives G(model W R(Succ W)))(op:derives G(rr W R Substitute[Zero;u;newest;y])):
 derives G(Eq y u).
Proof.
 assert(z:derives G(rr W R Natural[nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact raw|]. eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ op)].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticTreeDeductions.numeral_order;cbn;lia|].
   do 2 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|]);apply zero. }
 exact(ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ raw z op).
Qed.
Theorem at_height G W R V H K d D b t u y cs h Z
 (c:=code d D b t u y cs)(raw:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (tagger:derives G(SubjectTags.model(Storage.ceiling W)K))
 (src:derives G(rr W R Tree[c;claim d D t u y]))(measured:derives G(Depth.tree V H c h))
 (use:forall J f p q,mv G J f->derives J(Eq(codes[p;q])(rn f cs))->derives J(Eq(rn f y)(rn f u))->
   derives J(rr(rn f W)(rn f R)Tree[q;tj(rn f d)(rn f D)(rn f y)(U(rn f b))])->
   derives J(Le(Succ q)(rn f c))->derives J(DepthView.below(rn f V)(rn f H)q(rn f h))->
   derives J(TagPackets.packet(rn f W)(rn f K)q)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(parts:=AppView.from_tree G W R d D (U b)newest t u y cs raw src).
 pose(sub:=selected _ _ _ _ _ raw(and_right _ _ _ parts)).
 eapply(Children.open_list G W R V H c (claim d D t u y) (AppView.key d D (U b)newest t u) cs
   (Application.goals d D (U b)newest t u) h Z raw height (eq_reflexivity _ _) (and_left _ _ _ parts)measured).
 intros J f ps m size physical rows;destruct ps as [|p [|q [|s ps]]];cbn[Application.goals length]in size;try discriminate.
 destruct(rows 1 ltac:(cbn;lia))as [tr [strict dep]].
 cbn[Application.goals nth]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tr.
 pose proof(m _ raw)as dst;rewrite model_rename in dst;pose proof(m _ tagger)as tags;rewrite TagInductionRules.model_ren in tags.
 apply(use J f p q m physical (m _ sub));[|exact strict|exact dep|exact(TagInduction.typing _ _ _ _ _ _ _ _ _ dst tags tr)].
 eapply two_equal;[apply eq_reflexivity| |exact tr];apply ArithmeticTypedSourceApplicationRules.tj_equal;
 [apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ (m _ sub))|apply eq_reflexivity].
Qed.
Theorem from_original G W R V H K d D b t u y cs Z
 (c:=code d D b t u y cs)(raw:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (tagger:derives G(SubjectTags.model(Storage.ceiling W)K))(room:derives G(Le(Workspace.price W)V))
 (src:derives G(rr W R Tree[c;claim d D t u y]))
 (use:forall J f p q,mv G J f->derives J(Eq(codes[p;q])(rn f cs))->derives J(Eq(rn f y)(rn f u))->
   derives J(rr(rn f W)(rn f R)Tree[q;tj(rn f d)(rn f D)(rn f y)(U(rn f b))])->
   derives J(Le(Succ q)(rn f c))->derives J(Depth.tree(rn f V)(rn f H)q q)->
   derives J(TagPackets.packet(rn f W)(rn f K)q)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(whole:=Original.from_tree _ _ _ _ _ _ _ raw height room src).
 eapply(at_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw height tagger src whole).
 intros J f p q m shape eqy tr lt unused tag;apply(use J f p q m shape eqy tr lt);[|exact tag].
 pose proof(m _ raw)as r;rewrite model_rename in r;pose proof(m _ height)as M;rewrite Depth.model_ren in M.
 pose proof(m _ room)as fee;unfold Workspace.price in fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 exact(Original.from_tree _ _ _ _ _ _ _ r M fee tr).
Qed.
Corollary formation G W R V H K d D b t u y cs
 (c:=code d D b t u y cs)(raw:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (tagger:derives G(SubjectTags.model(Storage.ceiling W)K))(room:derives G(Le(Workspace.price W)V))
 (src:derives G(rr W R Tree[c;claim d D t u y])):
 derives G(MeasuredRow.pack W R V H(tj d D y(U b))c).
Proof.
 eapply(from_original _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw height tagger room src).
 intros J f p q m shape eqy tr lt dep tag;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename.
 exact(MeasuredRow.put _ _ _ _ _ _ _ q q tr dep (ArithmeticCallBounds.forget_successor _ _ _ lt)).
Qed.
Print Assumptions at_height.
Print Assumptions from_original.
Print Assumptions formation.
