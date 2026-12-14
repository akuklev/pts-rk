(** Install the independently selected classifier of an original application.
    The caller may choose each of the three original derivations independently.
    A private table computes the reference substitution. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax
 ArithmeticExistingRawSubstitution ArithmeticCallSyntax ArithmeticCallArguments.
From ManuscriptQuotedBinder Require Reference Cut.
From ManuscriptFormedBinder Require Scopes Writer Agreement FormationChoice.
From ManuscriptSourceWrites Require ApplicationWrite FormationWrite ApplicationBridge.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require PassFunding.
From ManuscriptSourceDecoration Require SourceCut.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs AgreementScope.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Section AtBinder.
Context {n D u A B j}(arg:@SourceCut.E.typ n D u A)(family:SourceCut.E.typ(Context.cons D A)B(𝓤 j)).
Theorem compact G W R F U X
 (raw:derives G(model W R(Succ W)))
 (graph:derives G(ArithmeticExistingRawSubstitution.result W R Zero U F))
 (op:derives G(Eq(Reference.full arg)U))(fam:derives G(Eq(Reference.full family)F))
 (res:derives G(Eq(Reference.full(Cut.result arg family))X)):
 derives G(row W R Substitute[Zero;U;F;X]).
Proof.
 eapply(PassFunding.open_original G(Cut.price arg family));intros I f move S M bound.
 unfold Cut.price,AgreementScope.scope_width in M;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,
   ArithmeticCallSyntax.numeral_rename in M.
 pose(sub:=Cut.reference arg family I _ S M(reflexive _ _)).
 pose proof(move _ graph)as local;rewrite ArithmeticExistingRawSubstitution.result_rename in local.
 pose proof(move _ raw)as dst;rewrite model_rename in dst.
 pose proof(move _ op)as oa;pose proof(move _ fam)as fa;pose proof(move _ res)as ra;
   cbn[rename_formula]in oa,fa,ra;unfold Reference.full in oa,fa,ra;rewrite AgreementOriginalInputs.literal_ren in oa,fa,ra.
 rewrite fact_rename. eapply(Writer.recover _ _ _ _ _ _ _ _ _ dst M local).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact oa|exact fa|exact ra|exact sub].
Qed.

Theorem from_children G e tags (v:env) hf hu g X n0 n1 S J Y N W R V H L K
 (world:Agreement.trace G e tags)(fees:Cut.budget arg family G e)
 (arg_depth:derives G(row(e 0)(e 1)Natural[nc n;n0]))
 (fam_depth:derives G(row(e 0)(e 1)Natural[nc(Datatypes.S n);n1]))
 (old_operand:Agreement.occurrence G e tags(nc n)(Reference.ctx_wire D)(Reference.term_wire u)(v 8))
 (old_family:FormationChoice.selected G e tags(nc(Datatypes.S n))(Reference.ctx_wire(Context.cons D A))
    (Reference.term_wire B)(v 6)(v 12))
 (chosen:FormationChoice.selected G e tags(nc n)(Reference.ctx_wire D)(Reference.term_wire(Syntax.subst B u))X g)
 (dst:derives G(model W R(Succ W)))(small:derives G(TypingProgram.model S (e 1)(Succ(e 0))J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (qw:derives G(Le(e 0)W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (vf:derives G(Le(PhysicalWrites.width W)V))(lf:derives G(Le(PhysicalWrites.width W)L))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate 153 S)W))
 (operator:derives G(ApplicationWrite.fn Y N S J v hf))(operand:derives G(ApplicationWrite.arg Y N S J v hu))
 (grades:derives G(ApplicationWrite.grades(e 0)(e 1)v)):
 derives G(And(ApplicationWrite.cut W R v X)
   (CertificateLabels.paired L K V H(v 0)(v 1)(v 2)(ApplicationWrite.proof v)
     (TypingProgram.ap(v 7)(v 8))(TypingProgram.ap hf hu)X g)).
Proof.
 pose(a:=Cut.identifies arg family G e tags(v 8)(v 6)X(v 12)g n0 n1 world fees arg_depth fam_depth old_operand old_family chosen).
 pose(b:=and_right _ _ _ a). pose(c:=and_right _ _ _ b).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ (Agreement.entry _ _ _ world)))).
 pose(graph:=Scopes.cut G _ _ S J Y N v hf hu W R raw small operator operand dst room).
 pose(sub:=compact G W R (v 6)(v 8)X dst graph (and_left _ _ _ a)(and_left _ _ _ b)(and_left _ _ _ c)).
 pose(p:=ApplicationWrite.from_cut G _ _ S J Y N W R V H L K v hf hu X raw dst small six saved labels
   qw sw yw vf lf operator operand grades sub).
 apply and_intro;[exact sub|].
 exact(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_right _ _ _ c)p).
Qed.
End AtBinder.
Print Assumptions compact.
Print Assumptions from_children.
