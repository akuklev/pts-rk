(** Strip an arbitrary conversion chain at physical slot zero. At its
    principal product the returned ranks, child typings and full wires are
    all read on the same pair of source children. *)
From Stdlib Require Import List Lia.
From ManuscriptTaggedProduct Require Parts Principal.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptSourceStageTyping Require ProductFormation.
From ManuscriptGeneratedComparison Require ApplicationStep.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage TagInductionRules.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require ProductRows.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticHornModelSubstitution ArithmeticCallArguments ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rr e q xs:=(fact(e 1)(Succ(e 0))q xs).
Local Abbreviation tg e:=(SubjectTags.row(Storage.ceiling(e 0))(e 2)).
Definition task (e:env)c T:=Imp(And(Le c(e 9))(And(rr e Tree[c;tj(e 3)(e 4)(pi(e 5)(e 6))T])
 (tg e c(e 7)(e 8))))(Parts.result e).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma instance_at e c v b:instance 1 schema b e c v=task e c(v 0).
Proof. unfold instance,schema,task,SubjectTags.row;cbn [subst_formula];rewrite !fact_subst,Parts.substed;
 cbn [map subst_term];rewrite ProductRows.tj_sub,ArithmeticContextInsertionSyntax.binary_subst,TagPackets.ceiling_sub;reflexivity. Qed.
Definition funds:=And(model(Var 0)(Var 1)(Succ(Var 0)))TagPackets.ambient.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]|apply Parts.small]. Qed.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Lemma step G e c b (F:derives G(subst_formula e funds))(I:derives G(past(both 1 schema)e c)):
 derives G(instance 1 schema b e c Var).
Proof.
 unfold funds in F;cbn [subst_formula] in F;rewrite ArithmeticHornModelSubstitution.original_model_subst,TagPackets.ambient_exact in F.
 rewrite instance_at;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose(held:=here G A);pose(old:=under _ A _ (and_left _ _ _ F));
 pose(tags:=under _ A _ (and_right _ _ _ F));pose(past0:=under _ A _ I)end.
 pose(cap:=and_left _ _ _ held). pose(rows:=and_right _ _ _ held).
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ old tags(and_left _ _ _ rows)(and_right _ _ _ rows)).
 intros J f k a t move view;rewrite Parts.moved.
 change(CaseContext.site J(act f e)((act f e)2)(rename_term f c)((act f e)3)((act f e)4)
  (pi((act f e)5)((act f e)6))(rename_term f(Var 0))((act f e)7)((act f e)8)k a t)in view.
 destruct k.
 1,2,4,5:apply false_elim;let E:=constr:(fst(snd(snd(CaseContext.fields view))))in
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ TSort TPi);[discriminate|exact E]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TPi);[discriminate|exact E]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ TLam TPi);[discriminate|exact E]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ TApp TPi);[discriminate|exact E]].
 - exact(Principal.product _ _ _ _ _ _ view(move _ cap)).
 - destruct(CaseContext.fields view)as [D [C [s _]]].
   pose(tree:=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.children view 0 ltac:(cbn;lia))D C s).
   pose(tag:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
     (SelectedNode.full view)(SelectedNode.labels view)(SelectedNode.tag_rows view 0 _ eq_refl)).
   pose(strict:=Principal.strict _ _ _ _ _ 0(SelectedNode.raw_root view)).
   pose proof(move _ past0)as ih;rewrite past_ren in ih.
   pose(key:=fun _ : nat=>a 5).
   pose proof(BoundedWalk.child J 1 schema true(act f e)(rename_term f c)(t 7)key ih strict
    ltac:(intros i _;exact(ProductFormation.classifier_bound _ _ _ _ _ _ _ _ tree)))as next.
   rewrite instance_at in next. eapply imp_elim;[exact next|].
   exact(and_intro _ _ _ (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)(move _ cap))(and_intro _ _ _ tree tag)).
Qed.
Definition frame W R H d D A B x l c (i:nat):=nth i[W;R;H;d;D;A;B;x;l;c]Zero.
Theorem from_tree G W R H c d D A B T x l (e:=frame W R H d D A B x l c)
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (tree:derives G(fact R(Succ W)Tree[c;tj d D(pi A B)T]))
 (selected:derives G(SubjectTags.row(Storage.ceiling W)H c x l)):derives G(Parts.result e).
Proof.
 assert(F:derives G(subst_formula e funds))by(unfold funds;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,TagPackets.ambient_exact;exact(and_intro _ _ _ raw tags)).
 pose proof(all_elim _ _ c(BoundedWalk.all 1 schema funds small step G e F))as A0;rewrite prop_inst in A0.
 pose proof(BoundedWalk.read _ 1 schema true e c(fun _=>T)A0
  ltac:(intros i _;exact(ProductFormation.classifier_bound _ _ _ _ _ _ _ _ tree)))as item.
 rewrite instance_at in item;exact(imp_elim _ _ _ item(and_intro _ _ _ (reflexive _ _)(and_intro _ _ _ tree selected))).
Qed.
Print Assumptions from_tree.
