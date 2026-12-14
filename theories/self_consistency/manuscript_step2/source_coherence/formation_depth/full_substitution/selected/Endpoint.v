(** Replace the actual selected variable, including every retained binder.
    Both original proof tags are read at their physical keys. The output
    key is the same one used for the height, destination tag and full cut. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptFullCutSelected Require Context Raised Write Packet.
From ManuscriptFormationGraph Require CutState CutBranches RuleGraph CutClause.
From ManuscriptFundedStructural Require Stage.
From ManuscriptFundedVariable Require Visit.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags.
From ManuscriptShiftNodes Require Node Space.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation target w := (tj(w 2)(w 3)(w 16)(w 17)).
Local Abbreviation var := (unary TVar).

Lemma models_move G J f e (mv0:mv G J f) (tables:derives G(Models.models e)):
 derives J(Models.models(act f e)).
Proof.
 rewrite <-Models.applied in *;pose proof(mv0 _ tables)as t.
 rewrite ArithmeticFormulaActions.rename_subst_formula in t;exact t.
Qed.
Lemma donor_move G J f e full marks (mv0:mv G J f) (tag:derives G(Schema.tag e true(e 9)full marks)):
 derives J(Schema.tag(act f e)true(rn f(e 9))(rn f full)(rn f marks)).
Proof.
 pose proof(mv0 _ tag)as t;unfold Schema.tag,SubjectTags.row in t;rewrite fact_rename in t;
 cbn [rename_term map]in t;rewrite TagPackets.ceiling_ren in t;exact t.
Qed.
Lemma fee_move G J f e (mv0:mv G J f)(fee:le G(Space.width(e 1)(e 5))(e 25)):
 le J(Space.width(rn f(e 1))(rn f(e 5)))(rn f(e 25)).
Proof.
 pose proof(mv0 _ fee)as v;unfold Space.width,Workspace.price,Space.fields in v.
 cbn [rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;
 cbn [rename_term]in v;rewrite !TagPackets.ceiling_ren in v;exact v.
Qed.

Section BorrowedVariable.
Context {G e v s a ps n g tape w m} (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:derives G(Eq(a 5)(w 5))) (tables:derives G(Models.models e))
 (out:derives G(model(e 25)(e 26)(Succ(e 25)))) (fee:le G(Space.width(e 1)(e 5))(e 25)).
Context {full marks old:term} (tag:derives G(Schema.tag e true(e 9)full marks)).

Lemma written p h (src_name:derives G(Eq(var(a 4))old))
 (ctx:derives G(CutState.stored e(cj(w 2)(w 3))p h))(credit:le G(Add h(e 11))s):
 derives G(Packet.result e (target w)(w 5)full old s).
Proof.
 pose(bound:=and_right _ _ _(CutBranches.bounds _ _ _ _ _ _ (Stage.ready D))).
 pose(cap:=transitive _ _ _ _ credit bound).
 pose(room:=transitive _ _ _ _ bound(CutBranches.cap_width _ _ (Stage.setup D))).
 pose(num:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)hit(Visit.number D)).
 assert(old_fit:le G(var(a 4))(e 5)) by exact(Workspace.field _ _ _ _ _ 2(Visit.subject D)).
 eapply(Raised.from_context D hit p h full marks _ tables tag ctx cap).
 intros J f mv0 q height y l stored paid ready edge.
 rewrite Packet.moved,ArithmeticTypedSourceTreeViews.tj_rename.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in stored.
 pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 pose proof(mv0 _ out)as dest;rewrite model_rename in dest.
 pose proof(mv0 _ src_name)as nm;cbn [rename_formula]in nm;rewrite ArithmeticArgumentPruning.unary_rename in nm.
 pose proof(mv0 _ old_fit)as fit;cbn [rename_formula]in fit;rewrite ArithmeticArgumentPruning.unary_rename in fit.
 pose proof(mv0 _ num)as idx;rewrite fact_rename in idx;cbn[map rename_term]in idx.
 apply(Packet.put _ _ _ _ _ _ _ q height y l stored(transitive _ _ _ _ paid(mv0 _ credit))(mv0 _ room)ready edge).
 exact(Write.selected J (rn f(e 1)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (Stage.dest d)(Models.fresh _ _(models_move _ _ _ _ mv0 tables))dest(fee_move _ _ _ _ mv0 fee)
   (and_left _ _ _(and_right _ _ _ stored))(Stage.num d)ready idx fit nm).
Qed.

End BorrowedVariable.

Section PhysicalSite.
Context {G e v s a ps n g tape w m} (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:derives G(Eq(a 5)(w 5))) (tables:derives G(Models.models e))
 (out:derives G(model(e 25)(e 26)(Succ(e 25)))) (fee:le G(Space.width(e 1)(e 5))(e 25)).
Context {full marks old:term} (tag:derives G(Schema.tag e true(e 9)full marks)).

Theorem from_site old_marks (arity:length ps=1)
 (old_tag:derives G(Schema.tag e true(Node.key SubjectTags.variable_case a ps)old old_marks)):
 derives G(Packet.result e (target w)(w 5)full old s).
Proof.
 pose(name:=Write.name G (e 1)(e 21)a ps old old_marks arity(Models.original _ _ tables)old_tag).
 eapply(Context.open_child D);intros J f mv0 p h ctx credit.
 rewrite Packet.moved,ArithmeticTypedSourceTreeViews.tj_rename.
 pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 pose proof(mv0 _ name)as nm;cbn [rename_formula]in nm;rewrite ArithmeticArgumentPruning.unary_rename in nm.
 pose proof(mv0 _ out)as dest;rewrite model_rename in dest.
 unfold cj in ctx;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename in ctx.
 exact(@written J _ _ _ _ _ _ _ _ _ _ d (mv0 _ hit)(models_move _ _ _ _ mv0 tables)dest(fee_move _ _ _ _ mv0 fee)
  _ _ _ (donor_move _ _ _ _ _ _ mv0 tag)p h nm ctx credit).
Qed.
End PhysicalSite.
Print Assumptions from_site.
