(** A job fixes its EA room term before any model or object context is
    chosen. Combining finite jobs takes a sum of their room terms. *)
From Stdlib Require Export List Lia.
From PTSrk Require Export -(notations) Syntax.
From PTSrk.SelfConsistency Require Export ArithmeticFactTransport ArithmeticCallArguments
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptPassRounds Require Export RoundLogic.
From ManuscriptRoundPropagation Require Export Bank.
From ManuscriptWeakHead Require Export TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptPassLabels Require Export Quotation CertificateLabels.
From ManuscriptHigherApplication Require Export RawServices.
From ManuscriptArithmeticEquations Require Export AgreementNames EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Export TypingProgram SixCode TypingRows.
From ManuscriptProbeEntry Require Export ProbeApplication.
Export ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition widths G (b:env) fee :=
 forall j, In j [0;2;4;6] -> derives G (Le fee (b j)).
Definition factory (P : list formula -> env -> Type) :=
 { fee : term & forall G b, derives G (Bank.models b) -> widths G b fee -> P G b }.
Definition port (p:env->formula) := factory (fun G b=>derives G(p b)).
Definition rawrow op xs (b:env) := fact (b 1)(Succ(b 0)) op xs.
Definition sixrow (q:(opcode*list term)%type) (b:env) := fact (b 3)(Succ(b 2))(fst q)(snd q).
Definition rawmodel G b (h:derives G(Bank.models b)) := and_left _ _ _ h.
Definition sixmodel G b (h:derives G(Bank.models b)) := and_left _ _ _(and_right _ _ _ h).
Definition labmodel G b (h:derives G(Bank.models b)) := and_left _ _ _(and_right _ _ _(and_right _ _ _ h)).
Definition capmodel G b (h:derives G(Bank.models b)) := and_right _ _ _(and_right _ _ _(and_right _ _ _ h)).

Definition empty_factory : factory (fun _ _=>unit) := existT _ Zero (fun _ _ _ _=>tt).
Definition bundle {P Q} (p:factory P)(q:factory Q) : factory (fun G b=>(P G b * Q G b)%type).
Proof.
 destruct p as [x px], q as [y py]. exists (Add x y). intros G b m h; split.
 - apply px;[exact m|intros j mem;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply h,mem]].
 - apply py;[exact m|intros j mem;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply h,mem]].
Defined.
Definition adapt {P Q} (p:factory P)(k:forall G b, derives G(Bank.models b)->P G b->Q G b) : factory Q.
Proof. destruct p as [c issue];exists c;intros G b m room;exact(k G b m(issue G b m room)). Defined.
Definition room (fee:term) : factory(fun G b=>widths G b fee) :=
 existT _ fee (fun _ _ _ h=>h).
Definition data {n D s T g}(j:@judgment n D s T g) :=
 numeral n::SixCode.type_context D::SixCode.grade_context D::SixCode.locals j.

(** Tactics only assemble the finite list of fixed jobs. *)
Ltac gather xs :=
 lazymatch xs with
 | tt => constr:(empty_factory)
 | (?x,?rest) => let r:=gather rest in constr:(bundle x r)
 end.
Ltac open_jobs h :=
 lazymatch type of h with
 | (_ * _)%type => let p:=fresh "part" in let q:=fresh "more" in destruct h as [p q];open_jobs q
 | _ => idtac
 end.
Ltac using_jobs xs :=
 let p:=gather xs in refine (adapt p _);let h:=fresh "inputs" in let g:=fresh "G" in let b:=fresh "bank" in let m:=fresh "models" in intros g b m h;open_jobs h.
Definition number_job n : port (rawrow Natural [nc n;numeral n]).
Proof. exists (RawServices.price(RawServices.natural n));intros G b m h.
 exact (RawServices.issue (RawServices.natural n) _ _ _ (rawmodel G b m)(h 0 ltac:(cbn;auto))).
Defined.
Definition max_job a b : port (rawrow Maximum [numeral a;numeral b;numeral(Nat.max a b)]).
Proof. exists (RawServices.price(RawServices.maximum a b));intros G e m h.
 exact (RawServices.issue (RawServices.maximum a b) _ _ _ (rawmodel G e m)(h 0 ltac:(cbn;auto))).
Defined.
Definition scope_job n (s:Term nat n) : port(rawrow Scope [numeral n;AgreementNames.quoted_term s]).
Proof.
 exists (AgreementScope.scope_width(n+code_size(encode_term s)));intros G e m h.
 apply (AgreementScope.scope_row _ _ _ _ (rawmodel G e m)(h 0 ltac:(cbn;auto)));lia.
Defined.
