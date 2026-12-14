(** Compare two independent formation choices across a context extension.
    The chosen source term may have any shape and either occurrence may convert. *)
From Stdlib Require Import List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ArithmeticShiftEnvelopes
 ArithmeticShiftTotality ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticCallArguments ArithmeticEquality.
From SourceInduction Require OriginalPackets.
From ManuscriptWeakHead Require Import TaggedSyntax PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence Substitution.
From ManuscriptFormationDepth Require Transform Cut.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptQuotedBinder Require Reference.
From ManuscriptWeakProduct Require Formation.
From ManuscriptArithmeticDecoration Require OriginalRows.
From ManuscriptArithmeticEquations Require AgreementScope AgreementLiteralValues AgreementOriginalInputs.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Section Binder.
Context {n} {D:Ctx nat n} {t g X i} (old:E.typ D t (𝓤 g))(decl:E.typ D X (𝓤 i)).
Definition thin:Cut.thin D (Context.cons D X) fsucc:=fun j=>eq_refl.
Definition choice:=Cut.rename_paid old fsucc thin (E.wf_extend D X i decl).
Definition shifted:E.typ(Context.cons D X)(Syntax.shift t)(𝓤 g):=proj1_sig choice.
Lemma bound:Transform.ht shifted <= S(Transform.ht decl)+Transform.ht old.
Proof. exact(proj2_sig choice). Qed.
Local Abbreviation src:=(PassMachine.full(Coherence.tag old)).
Lemma moved:Reference.full shifted=Reference.term_wire(Syntax.shift src).
Proof.
  pose(same:=Substitution.compare_renaming _ _ _ _ old _ (Context.cons D X) fsucc
    (fun j=>identical _) _ _ shifted eq_refl).
  unfold Reference.full,OriginalRows.wire,Reference.term_wire.
  rewrite <-(snd same),full_ren;reflexivity.
Qed.
Definition extent:=(n+code_size(encode_term src))%nat.
Definition width:=AgreementScope.scope_width extent.
Definition price:=ArithmeticShiftEnvelopes.limit width.

Lemma align G W R y (raw:derives G(model W R(Succ W)))
  (actual:derives G(row W R Shift[Zero;Reference.full old;y])):
  derives G(Eq y(Reference.full shifted)).
Proof. rewrite moved. exact(AgreementLiteralValues.shift_operand _ src G W R y raw actual). Qed.

Theorem write G W R (raw:derives G(model W R(Succ W)))(room:derives G(Le price W)):
  derives G(row W R Shift[Zero;Reference.full old;Reference.full shifted]).
Proof.
  eapply(OriginalPackets.at_model G width);intros J f S m _ scoped.
  rewrite fact_rename;cbn[map rename_term];unfold Reference.full;rewrite !AgreementOriginalInputs.literal_ren.
  unfold width,AgreementScope.scope_width in scoped;rewrite ArithmeticCallSyntax.numeral_rename in scoped.
  pose proof(m _ raw)as dst;rewrite model_rename in dst.
  pose proof(m _ room)as fee;cbn[rename_formula]in fee.
  unfold price,width,AgreementScope.scope_width in fee;rewrite ArithmeticShiftEnvelopes.limit_rename,ArithmeticCallSyntax.numeral_rename in fee.
  pose(sc:=AgreementScope.scope_row J extent width S scoped(reflexive _ _)n src(Nat.le_refl _)).
  eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total J width S _ _ (numeral n)Zero(Reference.full old) scoped dst fee(zero _ _)sc)|].
  match goal with |-derives (?A::?I) _=>
    pose(M:=ArithmeticSourceModelWitnesses.under_binder J A);
    pose proof(M _ dst)as raw';rewrite model_rename in raw';
    pose(edge:=and_right _ _ _(and_right _ _ _(here I A)))
  end.
  unfold shift_formula;rewrite fact_rename;cbn[map rename_term];rewrite !AgreementOriginalInputs.literal_ren.
  let C:=match type of edge with derives ?ctx _ => ctx end in assert(raised:derives C (row (shift_term(rename_term f W))(shift_term(rename_term f R))
    Shift[Zero;Reference.full old;Var 0])).
  { eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity| |apply eq_reflexivity|exact edge].
    unfold shift_term,Reference.full;rewrite AgreementOriginalInputs.literal_ren;apply eq_reflexivity. }
  eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity| |exact raised].
  eapply align;[exact raw'|exact raised].
Qed.

Theorem selected G e tags U Y g0 g1 n0 n1 W R
  (world:Agreement.trace G e tags)
  (old_room:derives G(Le(Formation.price old)(e 0)))(new_room:derives G(Le(Formation.price shifted)(e 0)))
  (old_time:Reference.measured G e old)(new_time:Reference.measured G e shifted)
  (old_num:derives G(row(e 0)(e 1)Natural[nc n;n0]))(new_num:derives G(row(e 0)(e 1)Natural[nc(S n);n1]))
  (before:FormationChoice.selected G e tags(nc n)(Reference.ctx_wire D)(Reference.term_wire t)U g0)
  (after:FormationChoice.selected G e tags(nc(S n))(Reference.ctx_wire(Context.cons D X))(Reference.term_wire(Syntax.shift t))Y g1)
  (dst:derives G(model W R(Succ W)))(fee:derives G(Le price W)):
  derives G(And(row W R Shift[Zero;U;Y])(Eq g0 g1)).
Proof.
  pose(dim:=Resources.depth _ _(and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
  pose(src_ref:=Reference.formation _ _ _ old world dim old_time old_room).
  pose(dst_ref:=Reference.formation _ _ _ shifted world dim new_time new_room).
  pose(a:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world old_num src_ref before).
  pose(b:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world new_num dst_ref after).
  apply and_intro.
  - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
        (and_left _ _ _ a)(and_left _ _ _ b)(write _ _ _ dst fee)).
  - exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (and_right _ _ _ a))(and_right _ _ _ b)).
Qed.
End Binder.
Print Assumptions bound.
Print Assumptions selected.
