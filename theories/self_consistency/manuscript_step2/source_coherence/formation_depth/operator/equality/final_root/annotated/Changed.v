(** Recover the measured right body in the extended right context and
    read its actual tag. Its full wire agrees with an independent typing
    of the same term there, even when either typing ends in conversion. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Query.
From ManuscriptFinalSort Require Universe.
From ManuscriptBinderChangeInput Require Inputs.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptChangedDomain Require Guards.
From ManuscriptChangedBinders Require Change Typed Funding Window.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptFormationOperator Require Side.
From ManuscriptShiftComparison Require Recorded.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr t op xs:=(fact(t 1)(Succ(t 0))op xs).
Local Abbreviation ext:=(binary GExtend).

Definition use G e tags d C s x T cap Z:=forall J f,mv G J f->forall p l h,
 derives J(Query.side(act f e)(rn f tags)(rn f d)(rn f C)(rn f s)(rn f x)p(rn f T)l h)->
 le J h(rn f cap)->derives J(rename_formula f Z).

Lemma at_tree G e tags d C n s T x c h cap Z (world:Agreement.trace G e tags)
 (depth:derives G(rr e Natural[d;n]))(chosen:Agreement.occurrence G e tags d C s x)
 (old:Recorded.measured G e d C s T)(key:Recorded.key old=c)(clock:Recorded.height old=h)
 (pay:le G h cap)(next:use G e tags d C s x T cap Z):derives G Z.
Proof.
 destruct key,clock. eapply(Recorded.choose _ _ _ _ _ _ _ _ world old).
 intros J f m full label tags0.
 pose(seen:=Recorded.move _ _ _ _ _ _ _ _ m old).
 pose(tr:=Recorded.trace_move _ _ _ _ _ m world).
 pose(fresh:=Agreement.Occurrence J(act f e)(rn f tags)(rn f d)(rn f C)(rn f s)full
    (Recorded.key seen)(rn f T)label(Recorded.height seen)(Recorded.tree seen)(and_left _ _ _ tags0)
    (Recorded.depth seen)(Recorded.paid seen)).
 pose proof(m _ depth)as dn;rewrite fact_rename in dn.
 pose(same:=Agreement.wires _ _ _ _ _ _ _ _ _ tr dn fresh (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m chosen)).
 pose(row:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)same(eq_reflexivity _ _)(and_left _ _ _ tags0)).
 apply(next J f m (Recorded.key seen)label(Recorded.height seen));[|exact(m _ pay)].
 exact(and_intro _ _ _ (Recorded.tree seen)(and_intro _ _ _ row(and_intro _ _ _ (Recorded.depth seen)(Recorded.paid seen)))).
Qed.

Theorem from_saved G e tags d C n s T x cap z Z (world:Agreement.trace G e tags)
 (depth:derives G(rr e Natural[d;n]))(chosen:Agreement.occurrence G e tags d C s x)
 (within:le G z(e 0))(budget:le G cap(e 8))
 (original:derives G(Side.saved z(tj d C s T)cap))(next:use G e tags d C s x T cap Z):derives G Z.
Proof.
 pose(on:=Universe.on_trace _ e _ _ (Agreement.entry _ _ _ world)
   (Side.grow _ _ _ _ _ _ within(reflexive _ _)original)).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ on);intros J f c h m tree clock pay.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in tree.
 pose(old:=Recorded.ProofRow J(act f e)(rn f d)(rn f C)(rn f s)(rn f T)c h tree clock
   (transitive _ _ _ _ pay(m _ budget))).
 pose proof(m _ depth)as dn;rewrite fact_rename in dn.
 eapply(at_tree _ _ _ _ _ _ _ _ _ _ _ _ _ (Recorded.trace_move _ _ _ _ _ m world)dn
  (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m chosen)old eq_refl eq_refl pay).
 intros I g move q l k row paid.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 assert (both:mv G I(fun i=>g(f i)))by(intros A proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ proof))).
 apply(next I (fun i=>g(f i)) both q l k).
 - unfold Query.side,act in row|-*;cbv beta in row|-*;rewrite !rename_term_comp in row;exact row.
 - rewrite <-rename_term_comp;exact paid.
Qed.
Print Assumptions from_saved.
