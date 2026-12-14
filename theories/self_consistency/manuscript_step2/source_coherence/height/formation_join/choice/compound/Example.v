(** Original checker Shift/Substitute on independently selected, quoted
    converted derivations. The two widths depend only on the indicated
    syntax sizes. The height rows use the very same certificate keys. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticCallArguments ArithmeticShiftTotality
 ArithmeticShiftEnvelopes ArithmeticRawSubstitutionModelSyntax ArithmeticTreeCodes ExplicitProofChecker CertificateSerialization.
From ManuscriptCompoundWeak Require Converted.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptSourceDecoration Require Import SourceCut Coherence.
From ManuscriptWeakHead Require PassMachine.
From ManuscriptArithmeticDecoration Require OriginalRows TagPackets Storage SubjectTags RuleStorage.
From ManuscriptArithmeticElaboration Require LeafOccurrence.
From ManuscriptFormationDepth Require Quoted Transform.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Agreement AgreementNames AgreementScope AgreementLiteralValues AgreementOriginalInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation qt:=AgreementNames.quoted_term.
Local Abbreviation quotes p:=(literal(ExplicitProofChecker.quote_typing p)).
Definition term_of {n C t T}(p:@E.typ n C t T):=PassMachine.full(Coherence.tag p).
Definition wire {n C t T}(p:@E.typ n C t T):=qt(term_of p).
Definition stored {n C t T}(p:@E.typ n C t T) W H V K :=
 And(TagPackets.ready_formula W H(quotes p)(wire p)(literal(OriginalRows.labels_of p)))
    (Depth.tree V K(quotes p)(numeral(Transform.ht p))).
Definition measure_fee {n C t T}(p:@E.typ n C t T):=Add(quotes p)(numeral(Transform.ht p)).
Lemma recorded {n C t T}(p:@E.typ n C t T) G W H V K
 (tags:derives G(SubjectTags.model(Storage.ceiling W)H))(size:derives G(Le(quotes p)W))
 (depth:derives G(Depth.model V K))(fee:derives G(Le(Workspace.price(measure_fee p))V)):
 derives G(stored p W H V K).
Proof.
 apply and_intro;[exact(LeafOccurrence.formula_of _ _ _ _ _ _(OriginalRows.quoted _ _ _ _ p G W H tags size))|].
 apply(fst(snd Quoted.certificate)_ _ _ _ p G V K(measure_fee p)depth fee);
 [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.


Definition fits {n C t T}(p:@E.typ n C t T) G W V :=
 (derives G(Le(quotes p)W) * derives G(Le(Workspace.price(measure_fee p))V))%type.

(** The actual raw typing row is the only logical premise about this
    certificate. Its numeral, selected tag and height are constructed. *)
Theorem from_original {n C t g}(p:@E.typ n C t (𝓤 g)) G W R H V K
 (d:=nc n)(D:=literal(ContextLookupCodes.encode_ctx C))
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (hm:derives G(Depth.model V K))(size:fits p G W V)
 (digits:derives G(Le(AgreementScope.scope_width(code_size(encode_nat g)))W))
 (tree:derives G(row W R Tree[quotes p;tj d D(qt t)(unary TSort(nc g))])):
 derives G(And(Faithful.formed W R H d D(qt t)(nc g)(quotes p)(wire p)
   (literal(OriginalRows.labels_of p))(numeral g))(Depth.tree V K(quotes p)(numeral(Transform.ht p)))).
Proof.
 pose(data:=recorded p G W H V K tags(fst size)hm(snd size)).
 pose(num:=AgreementScope.natural_row G _ W R raw digits g (Nat.le_refl _)).
 exact(and_intro _ _ _ (and_intro _ _ _ tree(and_intro _ _ _ num(and_left _ _ _ data)))(and_right _ _ _ data)).
Qed.

Definition scope_fee {n}(t:Term nat n):=AgreementScope.scope_width(n+code_size(encode_term t)).
Theorem named_shift {n}(t:Term nat n) G B O W R
 (donor:derives G(model B O(Succ B)))(dst:derives G(model W R(Succ W)))
 (seed:derives G(Le(scope_fee t)B))(room:derives G(Le(ArithmeticShiftEnvelopes.limit B)W)):
 derives G(row W R Shift[Zero;qt t;qt(Syntax.shift t)]).
Proof.
 pose(scope:=AgreementScope.scope_row G _ B O donor seed n t(Nat.le_refl _)).
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total G B O W R(numeral n)Zero(qt t)
    donor dst room(zero _ _)scope)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 unfold qt,shift_term;rewrite !AgreementOriginalInputs.literal_ren.
 pose proof(renaming _ _ S dst)as m;rewrite model_rename in m.
 match goal with |-derives (?h::?J)_=>pose(edge:=and_right _ _ _(and_right _ _ _(here J h)))end.
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|
   exact(AgreementLiteralValues.shift_operand _ t _ _ _ _ (under _ _ _ m)edge)|exact edge].
Qed.
Definition cut_size {n}(b:Term nat(S n))(u:Term nat n):=Nat.max(code_size(encode_term b))(code_size(encode_term u)).
Definition cut_fee {n}(b:Term nat(S n))(u:Term nat n):=
 ArithmeticRawSubstitutionModelSyntax.target(AgreementScope.scope_width(S n+cut_size b u)).
Lemma named_cut {n}(b:Term nat(S n))(u:Term nat n) G W R
 (dst:derives G(model W R(Succ W)))(room:derives G(Le(cut_fee b u)W)):
 derives G(row W R Substitute[Zero;qt u;qt b;qt(Syntax.subst b u)]).
Proof.
 pose(rows:=AgreementLiteralValues.original_rows_from_model G W R(S n)(cut_size b u)dst room).
 apply(Agreement.beta_substitution _ _ _ _ _ rows);unfold cut_size;lia.
Qed.

Section Test.
Context {n}(D:Ctx nat n)(wd:E.wf D)(i j k:nat).
Let u:=Converted.operand_proof D wd j k.
Let x:=Converted.lift_proof D wd i j k.
Let b:=Converted.family_proof D wd i j.
Context T (q:E.typ(Context.cons D(𝓤 j))(Converted.result i k)T).
Theorem actions G B O W R
 (donor:derives G(model B O(Succ B)))(dst:derives G(model W R(Succ W)))
 (seed:derives G(Le(scope_fee(term_of u))B))(rw:derives G(Le(ArithmeticShiftEnvelopes.limit B)W))
 (cw:derives G(Le(cut_fee(term_of b)(term_of u))W)):
 derives G(And(row W R Shift[Zero;wire u;wire x])(row W R Substitute[Zero;wire u;wire b;wire q])).
Proof.
 apply and_intro.
 - exact(named_shift(term_of u)G B O W R donor dst seed rw).
 - unfold wire,term_of. rewrite <-(Converted.independent D wd i j k T q).
   exact(named_cut(term_of b)(term_of u)G W R dst cw).
Qed.

Theorem checked G B O W R H V K
 (donor:derives G(model B O(Succ B)))(dst:derives G(model W R(Succ W)))
 (tags:derives G(SubjectTags.model(Storage.ceiling W)H))(depth:derives G(Depth.model V K))
 (uf:fits u G W V)(xf:fits x G W V)(bf:fits b G W V)(qf:fits q G W V)
 (seed:derives G(Le(scope_fee(term_of u))B))(rw:derives G(Le(ArithmeticShiftEnvelopes.limit B)W))
 (cw:derives G(Le(cut_fee(term_of b)(term_of u))W)):
 derives G(And(stored u W H V K)(And(stored x W H V K)(And(stored b W H V K)
  (And(stored q W H V K)(And(row W R Shift[Zero;wire u;wire x])
                (row W R Substitute[Zero;wire u;wire b;wire q])))))).
Proof.
 repeat first[exact(actions G B O W R donor dst seed rw cw)|
  exact(recorded _ _ _ _ _ _ tags(fst uf)depth(snd uf))|
  exact(recorded _ _ _ _ _ _ tags(fst xf)depth(snd xf))|
  exact(recorded _ _ _ _ _ _ tags(fst bf)depth(snd bf))|
  exact(recorded _ _ _ _ _ _ tags(fst qf)depth(snd qf))|apply and_intro].
Qed.
End Test.
Print Assumptions checked.
Print Assumptions from_original.
Print Assumptions recorded.
Print Assumptions actions.
