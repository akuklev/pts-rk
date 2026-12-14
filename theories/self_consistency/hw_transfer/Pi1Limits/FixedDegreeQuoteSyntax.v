(** Physical erasure, telescope, grade and lookup rows for arbitrary
    standard scoped syntax. Both encoded context and every shifted entry
    are those of the native telescope. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Context.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ContextLookupCodes ArithmeticCheckerOperations
 ArithmeticCheckerScopeCoverage ArithmeticCheckerSubstitutionCoverage CodeSubstitution ArithmeticNumeralDeductions.
From FiniteSoundness Require DemandStage.
From Pi1Limits Require Export FixedDegreeQuoteRoom.

Definition raw_shift n (t:Term nat n) :
 port(rawrow Shift [Zero;AgreementNames.quoted_term t;AgreementNames.quoted_term (Syntax.shift t)]).
Proof.
 pose (xs:=[0;encode(encode_term t);encode(encode_term(Syntax.shift t))]).
 assert (sc:ArithmeticCheckerCoverageBase.ArithmeticCheckerCoverageBase.computes Shift xs).
 { eapply ArithmeticCheckerScopeCoverage.shift_coverage;[apply encoded_scoped|].
   rewrite (ArithmeticCheckerOperations.rename_agreement _ _ S ArithmeticCheckerOperations.shift_zero).
   apply raw_shift_encode. }
 destruct (DemandStage.receipt Shift xs sc) as [fee trace]. exists (numeral fee);intros G b m h.
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply ArithmeticEquality.symmetry,AgreementNames.named_literal|
 apply ArithmeticEquality.symmetry,AgreementNames.named_literal|].
 exact (DemandStage.replay G Shift xs fee _ _ trace (h 0 ltac:(cbn;auto)) (rawmodel G b m)).
Defined.

Fixpoint context_of {n} (D:telescope n) : Ctx nat n :=
 match D with ScopedEvaluation.empty => Context.ε | ScopedEvaluation.extend E A _ => Context.cons (context_of E) (full A) end.
Lemma context_wire n (D:telescope n) :
 SixCode.type_context D = literal(ContextLookupCodes.encode_ctx(context_of D)).
Proof. induction D as [|n D ih A a];[reflexivity|].
 change (TypingProgram.extend (SixCode.type_context D)(SixCode.wire A)=TypingProgram.extend (literal(ContextLookupCodes.encode_ctx(context_of D)))(SixCode.wire A)).
 rewrite ih;reflexivity. Qed.
Lemma lookup_full n (D:telescope n) i : full(ScopedEvaluation.lookup D i) = Context.index (context_of D) i.
Proof. induction D;[dependent elimination i|];dependent elimination i;cbn [context_of ScopedEvaluation.lookup Context.index fin_match];
 rewrite full_ren;[reflexivity|now rewrite IHD]. Qed.

Definition lookup_job n (D:telescope n) i :
 port(rawrow Lookup [SixCode.type_context D;numeral(fin_number i);SixCode.wire(ScopedEvaluation.lookup D i)]).
Proof.
 unfold SixCode.wire;rewrite context_wire,lookup_full.
 pose (xs:=[encode(ContextLookupCodes.encode_ctx(context_of D));fin_number i;encode(encode_term(Context.index (context_of D) i))]).
 destruct (DemandStage.receipt Lookup xs (ArithmeticCheckerSubstitutionCoverage.lookup_coverage _ (context_of D) i)) as [fee trace].
 exists (numeral fee);intros G b m h. eapply ArithmeticCallArguments.three_equal;
 [apply ArithmeticEquality.symmetry,AgreementNames.named_literal|apply eq_reflexivity|
 apply ArithmeticEquality.symmetry,AgreementNames.named_literal|].
 exact (DemandStage.replay G Lookup xs fee _ _ trace (h 0 ltac:(cbn;auto)) (rawmodel G b m)).
Defined.

Ltac physical k xs jobs :=
 let all:=constr:((room (ProbeApplication.fee k xs),jobs)) in using_jobs all;
 let m:=match goal with h:derives _ (Bank.models _) |- _ => constr:(h) end in
 eapply (ProbeApplication.install _ _ _ _ _ k xs (sixmodel _ _ m));
 [match goal with H:widths _ _ _ |- _ => exact(H 2 ltac:(cbn;auto)) end| | |].
Ltac premises := repeat first [assumption|apply eq_reflexivity|apply and_intro].

Definition erasure n (s:expr n) :
 port (sixrow (TypingProgram.er (numeral n)(SixCode.wire s)(SixCode.erased s))).
Proof.
 induction s as [n i|n a b A ih B ib|n i|n A ih t it|n f left u right].
 - physical TypingProgram.erase_sort constr:([numeral n;nc i;numeral i;nc(TaggedSyntax.index i)])
    constr:((number_job i,(number_job(TaggedSyntax.index i),tt)));premises.
 - physical TypingProgram.erase_pi
    constr:([numeral n;nc a;nc b;SixCode.wire A;SixCode.wire B;numeral a;numeral b;nc(TaggedSyntax.index a);nc(TaggedSyntax.index b);
      SixCode.erased A;SixCode.erased B;AgreementNames.quoted_term(Syntax.shift(erase A));
      AgreementNames.quoted_term(Syntax.shift(abs(erase B)))])
    constr:((ih,(ib,(number_job a,(number_job b,(number_job(TaggedSyntax.index a),(number_job(TaggedSyntax.index b),
     (raw_shift _ (erase A),(raw_shift _ (abs(erase B)),tt)))))))));premises.
 - physical TypingProgram.erase_var constr:([numeral n;nc(fin_number i);numeral(fin_number i)])
    constr:((number_job(fin_number i),tt));try solve [premises].
   exact (ArithmeticNumeralDeductions.order n (S(fin_number i))(CodeSubstitution.fin_number_bound i) G).
 - physical TypingProgram.erase_lam constr:([numeral n;SixCode.wire A;SixCode.wire t;SixCode.erased A;SixCode.erased t])
    constr:((ih,(it,tt)));premises.
 - physical TypingProgram.erase_app constr:([numeral n;SixCode.wire f;SixCode.wire u;SixCode.erased f;SixCode.erased u])
    constr:((left,(right,tt)));premises.
Defined.

Definition telescope_row n (D:telescope n) :
 port(sixrow(TypingProgram.wf (numeral n)(SixCode.type_context D)(SixCode.grade_context D))).
Proof.
 induction D as [|n D ih A a].
 - physical TypingProgram.ctx_nil constr:(@nil term) constr:(tt);premises.
 - physical TypingProgram.ctx_cons constr:([numeral n;SixCode.type_context D;SixCode.grade_context D;
     SixCode.wire A;nc a;numeral a;SixCode.erased A])
    constr:((ih,(erasure n A,(number_job a,tt))));premises.
Defined.

Definition grade_row n (D:telescope n) (i:Fin n) :
 port(sixrow(TypingProgram.grade_at (SixCode.grade_context D)(numeral(fin_number i))(numeral(ScopedEvaluation.grade D i)))).
Proof.
 induction D as [|n D ih A a];[dependent elimination i|dependent elimination i as [fzero|fsucc j]].
 - physical TypingProgram.grade_zero constr:([SixCode.grade_context D;numeral a]) constr:(tt);premises.
 - physical TypingProgram.grade_next constr:([SixCode.grade_context D;numeral a;numeral(fin_number j);numeral(ScopedEvaluation.grade D j)])
    constr:((ih j,tt));premises.
Defined.
Print Assumptions erasure.
Print Assumptions lookup_job.
