(** A native derivation for each input gives a reference result at the
    family's original universe. Physical callers may select different proof
    numbers for all three terms. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ExplicitProofChecker
 ArithmeticRawSubstitutionModelSyntax ArithmeticCallArguments ArithmeticEquality.
From ManuscriptQuotedBinder Require Reference.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptWeakProduct Require Formation Typed.
From ManuscriptFormationDepth Require Transform.
From ManuscriptChosenAssignments Require Top Quoted.
From ManuscriptWeakHead Require PassMachine.
From ManuscriptSourceDecoration Require SourceCut Coherence.
From ManuscriptArithmeticEquations Require AgreementNames AgreementScope AgreementLiteralValues Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation trace:=ManuscriptFormedBinder.Agreement.trace.
Local Abbreviation occurrence:=ManuscriptFormedBinder.Agreement.occurrence.
Section Source.
Context {n D u A B j}(arg:@SourceCut.E.typ n D u A)
 (family:SourceCut.E.typ(Context.cons D A)B(𝓤 j)).
Definition result : SourceCut.E.typ D (Syntax.subst B u) (𝓤 j):=proj1_sig(Top.choose arg family).
Definition extent:=Nat.max(code_size(encode_term(PassMachine.full(Coherence.tag family))))
 (code_size(encode_term(PassMachine.full(Coherence.tag arg)))).
Definition price:=ArithmeticRawSubstitutionModelSyntax.target(AgreementScope.scope_width(S n+extent)).
Theorem reference G W R
 (raw:derives G(model W R(Succ W)))(room:derives G(Le price W)):
 derives G(row W R Substitute[Zero;Reference.full arg;Reference.full family;Reference.full result]).
Proof.
 change(derives G(row W R Substitute[Zero;AgreementNames.quoted_term(PassMachine.full(Coherence.tag arg));
   AgreementNames.quoted_term(PassMachine.full(Coherence.tag family));AgreementNames.quoted_term(PassMachine.full(Coherence.tag result))])).
 rewrite <-(snd(Top.beta_tags arg family _ result)),Quoted.full_single.
 exact(Agreement.beta_substitution _ _ _ _ _ (AgreementLiteralValues.original_rows_from_model G W R (S n) extent raw room)
  n _ _ ltac:(lia)(Nat.le_max_l _ _)(Nat.le_max_r _ _)).
Qed.

Record budget G (e:env) := Budget {
 operand_fits:derives G(Le(Typed.price arg)(e 0));
 family_fits:derives G(Le(Formation.price family)(e 0));
 result_fits:derives G(Le(Formation.price result)(e 0));
 operand_height:Reference.measured G e arg;
 family_height:Reference.measured G e family;
 result_height:Reference.measured G e result
}.
Theorem identifies G e tags U F X g k n0 n1
 (world:trace G e tags)(fees:budget G e)
 (arg_depth:derives G(row(e 0)(e 1)Natural[nc n;n0]))
 (fam_depth:derives G(row(e 0)(e 1)Natural[nc(S n);n1]))
 (operand:occurrence G e tags(nc n)(Reference.ctx_wire D)(Reference.term_wire u)U)
 (body:FormationChoice.selected G e tags(nc(S n))(Reference.ctx_wire(Context.cons D A))(Reference.term_wire B)F g)
 (target:FormationChoice.selected G e tags(nc n)(Reference.ctx_wire D)(Reference.term_wire(Syntax.subst B u))X k):
 derives G(And(Eq(Reference.full arg)U)(And(Eq(Reference.full family)F)(And(Eq(Reference.full result)X)(Eq g k)))).
Proof.
 destruct fees as [opfit bf rf oh bh rh].
 pose(dim:=Resources.depth _ _(and_left _ _ _(and_right _ _ _ (ManuscriptFormedBinder.Agreement.entry _ _ _ world)))).
 pose(o:=Reference.occurrence _ _ _ arg world dim oh opfit).
 pose(b:=Reference.formation _ _ _ family world dim bh bf).
 pose(y:=Reference.formation _ _ _ result world dim rh rf).
 pose(op:=ManuscriptFormedBinder.Agreement.wires _ _ _ _ _ _ _ _ _ world arg_depth o operand).
 pose(old:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world fam_depth b body).
 pose(new:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world arg_depth y target).
 exact(and_intro _ _ _ op(and_intro _ _ _(and_left _ _ _ old)(and_intro _ _ _ (and_left _ _ _ new)
   (ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (and_right _ _ _ old))(and_right _ _ _ new))))).
Qed.

End Source.
Print Assumptions reference.
Print Assumptions identifies.
