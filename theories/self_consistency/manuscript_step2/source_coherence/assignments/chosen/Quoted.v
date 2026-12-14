(** The chosen original proof is accepted and measured at its own code.
    The independent target is quoted into the physical subject tagger. Its
    Coherence.tag is the actual named Substitute output, and the classifier conversion
    is written by the equation instructions of the joint six table. *)
From Equations Require Import Equations.
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker CertificateSerialization
 ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticRawSubstitutionModelSyntax.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence SourceEquations.
From ManuscriptChosenAssignments Require Thinning Top.
From ManuscriptFormationDepth Require Replay Transform.
From ManuscriptArithmeticDecoration Require OriginalRows SubjectTags RuleStorage Storage.
From ManuscriptArithmeticEquations Require Agreement AgreementScope AgreementLiteralValues AgreementBounds AgreementNames.
From ManuscriptArithmeticTyping Require TypingProgram AgreementConversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation qt:=ExplicitProofChecker.quote_typing.
Local Abbreviation bits:=AgreementBounds.certificate_bits.
Local Abbreviation wire p:=(literal(OriginalRows.wire p)).
Definition stored {n G t T}(p:@E.typ n G t T) W H :=
 SubjectTags.row(Storage.ceiling W)H(literal(qt p))(wire p)(literal(OriginalRows.labels_of p)).
Lemma store n G t T(p:@E.typ n G t T) J W H (table:derives J(SubjectTags.model(Storage.ceiling W)H))
 (room:derives J(Le(literal(qt p))W)):derives J(stored p W H).
Proof. exact(RuleStorage.present _ _ _ _ _ _(OriginalRows.quoted _ _ _ _ p J W H table room)). Qed.
Lemma full_single n(s:expr(S n))u : full(single s u)=subst(full s)(full u).
Proof. unfold single,subst;rewrite full_sub;apply replace_ext;intro i;dependent elimination i;reflexivity. Qed.
Theorem measured_thinning n m G D t T (p:@E.typ n G t T)(r:Fin n->Fin m)(align:ManuscriptFormationDepth.Cut.thin G D r)(w:E.wf D):
 {v:E.typ D(rename r t)(rename r T) &
   (Replay.receipt v(Transform.hw w+Transform.ht p) * (Coherence.tag v=ren r(Coherence.tag p)))%type}.
Proof. destruct(Thinning.choose p r align w)as [v [cost tags]];exists v;exact(Replay.certify v _ cost,tags). Defined.

Section Cut.
Context {n G u A t B}(arg:@E.typ n G u A)(body:E.typ(Context.cons G A)t B).
Theorem chosen : {v:E.typ G(subst t u)(subst B u) &
 (Replay.receipt v(Transform.hw(ctx_of arg)+(1+Transform.ht arg)*Transform.ht body) *
  (Coherence.tag v=single(Coherence.tag body)(Coherence.tag arg)))%type}.
Proof. destruct(Top.choose arg body)as [v [cost tags]];exists v;exact(Replay.certify v _ cost,tags). Defined.
Context T(q:E.typ G(subst t u)T).
Local Definition edge:=fst(Top.beta_tags arg body T q).
Definition proof_code:=encode_equality(proj1_sig edge).
Definition size:=Nat.max(bits proof_code)(Nat.max(code_size(OriginalRows.wire body))(code_size(OriginalRows.wire arg))).
Definition raw_price:=ArithmeticRawSubstitutionModelSyntax.target(AgreementScope.scope_width(Agreement.ambient n size+size)).
Definition signed V H:=fact H(Succ V)Tree[numeral n;literal proof_code;AgreementNames.quoted_term(erase(untagged(subst B u)));
 AgreementNames.quoted_term(erase(untagged T))].
Theorem beta_rows J W Tag R V H (raw:derives J(model W R(Succ W)))
 (rc:derives J(Le raw_price W))(joint:derives J(TypingProgram.model V R(Succ W)H))(vc:derives J(Le(Agreement.limit n size)V))
 (tags:derives J(SubjectTags.model(Storage.ceiling W)Tag))
 (ac:derives J(Le(literal(qt arg))W))(bc:derives J(Le(literal(qt body))W))(qc:derives J(Le(literal(qt q))W)):
 derives J(And(stored arg W Tag)(And(stored body W Tag)(And(stored q W Tag)
 (And(fact R(Succ W)Substitute[Zero;wire arg;wire body;wire q])(signed V H))))).
Proof.
 pose(rows:=AgreementLiteralValues.original_rows_from_model J W R (Agreement.ambient n size)size raw rc).
 apply and_intro;[exact(store _ _ _ _ arg _ _ _ tags ac)|].
 apply and_intro;[exact(store _ _ _ _ body _ _ _ tags bc)|].
 apply and_intro;[exact(store _ _ _ _ q _ _ _ tags qc)|apply and_intro].
 - change(derives J(fact R(Succ W)Substitute[Zero;AgreementNames.quoted_term(full(Coherence.tag arg));AgreementNames.quoted_term(full(Coherence.tag body));AgreementNames.quoted_term(full(Coherence.tag q))])).
   rewrite <-(snd(Top.beta_tags arg body T q)),full_single.
   apply(Agreement.beta_substitution _ _ _ _ _ rows);unfold Agreement.ambient,size,OriginalRows.wire;lia.
 - exact(AgreementConversion.conversion_row J V R(Succ W)H n size n (untagged(subst B u))(untagged T)edge
    (Nat.le_refl _)(Nat.le_max_l _ _)vc joint rows).
Qed.
End Cut.
Print Assumptions measured_thinning.
Print Assumptions chosen.
Print Assumptions beta_rows.
