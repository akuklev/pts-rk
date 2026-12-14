(** Object-EA issuers for the literal original operations used by this test. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationStructural ArithmeticSerializationPairs ArithmeticSerializationAtoms
 ArithmeticPairDeductions ArithmeticShiftConstructors ArithmeticLookupConstructors ArithmeticNumeralDeductions ArithmeticOrderDeductions ArithmeticCallBounds
 ArithmeticSerializationBounds ArithmeticRawSubstitutionModelSyntax ArithmeticBinaryConstructors CertificateSerialization CodeSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticEquations Require Import AgreementNames AgreementScope.
From ManuscriptArithmeticEquations Require Agreement AgreementLiteralValues.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptPassLabels Require Quotation.
From ManuscriptHigherApplication Require PhysicalPass.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation query:=PhysicalPass.query. Local Abbreviation le G x y:= (derives G(Le x y)).
Local Abbreviation cell G R W q:= (derives G(fact R(Succ W)(fst q)(snd q))).
Local Abbreviation raw G W R:=(derives G(model W R(Succ W))).
Definition left G x y W (h:le G(Add x y)W):le G x W:=transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)h.
Definition right G x y W (h:le G(Add x y)W):le G y W:=transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ _ _)h.
Record job:=Job{ask:query; price:term; issue:forall G W R,raw G W R->le G price W->cell G R W ask}.
Definition cost js:=Quotation.sum(map price js).
Lemma deliver G W R js(M:raw G W R)(room:le G(cost js)W):forall q,In q(map ask js)->cell G R W q.
Proof. induction js as [|j rest ih];intros q member;[contradiction|].
 destruct(PhysicalPass.equal_query(ask j)q)as [<-|different];[exact(issue j _ _ _ M(left _ _ _ _ room))|].
 apply ih;[exact(right _ _ _ _ room)|destruct member;congruence]. Qed.
Definition natural n:job:=Job(Natural,[nc n;numeral n])(scope_width(code_size(encode_nat n)))
 (fun G W R M h=>natural_row G _ W R M h n(PeanoNat.Nat.le_refl _)).
Definition maximum (a b:nat):job.
Proof. refine(Job(Maximum,[numeral a;numeral b;numeral(Nat.max a b)])(Workspace.price(numeral(Nat.max a b))) _).
 intros G W R M h;destruct(PeanoNat.Nat.leb a b)eqn:cmp.
 - apply PeanoNat.Nat.leb_le in cmp;rewrite PeanoNat.Nat.max_r in * by exact cmp.
   exact(GradeDispatch.upper_max G W R(numeral b)(numeral a)(numeral b)true M h
   (ArithmeticNumeralDeductions.order b a cmp G)(reflexive _ _)(ArithmeticNumeralDeductions.order b a cmp G)).
 - apply PeanoNat.Nat.leb_gt in cmp;rewrite PeanoNat.Nat.max_l in * by lia.
   exact(GradeDispatch.upper_max G W R(numeral a)(numeral a)(numeral b)false M h
   (reflexive _ _)(ArithmeticNumeralDeductions.order a b ltac:(lia) G)(ArithmeticNumeralDeductions.order a b ltac:(lia) G)).
Defined.
Definition beta n (b:Term nat(S n))(u:Term nat n):job:=
 let D:=S n in let F:=code_size(encode_term b)+code_size(encode_term u) in
 Job(Substitute,[Zero;quoted_term u;quoted_term b;quoted_term(subst b u)])
 (ArithmeticRawSubstitutionModelSyntax.target(scope_width(D+F)))
 (fun G W R M h=>Agreement.beta_substitution _ _ _ _ _ (AgreementLiteralValues.original_rows_from_model _ _ _ _ _ M h)
 n b u ltac:(lia)(PeanoNat.Nat.le_add_r _ _)(PeanoNat.Nat.le_add_l _ _)).
Definition address n {m}(t:Term nat m):=invoke Shift[numeral n;quoted_term t;quoted_term t].
Fixpoint shift_fee {n}(t:Term nat n):term:=Add(address n t)(match t with
 |𝓤 i=>price(natural i)|var i=>price(natural(fin_number i))
 |Π A B=>Add(shift_fee A)(shift_fee B)|lam A b=>Add(shift_fee A)(shift_fee b)|app f u=>Add(shift_fee f)(shift_fee u) end).
Lemma same_shift G W R n(t:Term nat n)(M:raw G W R):le G(shift_fee t)W->
 derives G(fact R(Succ W)Shift[numeral n;quoted_term t;quoted_term t]).
Proof. induction t as [n i|n A ih B ib|n i|n A ih B ib|n A ih B ib];intro h.
 - exact(ArithmeticShiftConstructors.copy G false W R(numeral n)(nc i)(numeral i)M
  (issue(natural i)_ _ _ M(right _ _ _ _ h))(eq_reflexivity _ _)(left _ _ _ _ h)).
 - exact(ArithmeticShiftConstructors.node G ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ M
  (ih(left _ _ _ _(right _ _ _ _ h)))(ib(right _ _ _ _(right _ _ _ _ h)))(left _ _ _ _ h)).
 - exact(ArithmeticShiftConstructors.copy G true W R(numeral n)(nc(fin_number i))(numeral(fin_number i))M
 (issue(natural(fin_number i))_ _ _ M(right _ _ _ _ h))(ArithmeticNumeralDeductions.order n(S(fin_number i))(CodeSubstitution.fin_number_bound i)G)(left _ _ _ _ h)).
 - exact(ArithmeticShiftConstructors.node G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ M
  (ih(left _ _ _ _(right _ _ _ _ h)))(ib(right _ _ _ _(right _ _ _ _ h)))(left _ _ _ _ h)).
 - exact(ArithmeticShiftConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ _ _ M
  (ih(left _ _ _ _(right _ _ _ _ h)))(ib(right _ _ _ _(right _ _ _ _ h)))(left _ _ _ _ h)).
Qed.
Definition shift(t:Term nat 0):job:=Job(Shift,[Zero;quoted_term t;quoted_term t])(shift_fee t)(fun G W R M=>same_shift G W R 0 t M).
Local Abbreviation limit:=ArithmeticSerializationBounds.limit.
Lemma serialized G W R c(M:raw G W R): le G(limit(literal c))W->derives G(ArithmeticSerializationSyntax.ArithmeticSerializationSyntax.certificate W R(literal c)).
Proof. induction c as [tag|a ih b ib];intro fit;[exact(ArithmeticSerializationAtoms.atom_certificate _ _ _ _ M fit)|].
 apply(ArithmeticSerializationPairs.pair_certificate _ _ _ _ _ M fit);
 [apply ih|apply ib]; refine(transitive _ _ _ _ (ArithmeticSerializationBounds.limit_monotone _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ _)) fit);
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound].
Qed.
Definition lookup(c:code)(t:Term nat 0):job:=
 let D:=literal c in let A:=quoted_term t in let xs:=[binary GExtend D A;Zero;A] in
 Job(Lookup,xs)(Add(invoke Lookup xs)(Add(limit D)(shift_fee t)))
 (fun G W R M h=>ArithmeticLookupConstructors.zero G W R D A A M
 (ArithmeticSerializationStructural.certificate_code G W R D M(left _ _ _ _(right _ _ _ _ h))(serialized G W R c M(left _ _ _ _(right _ _ _ _ h))))
 (same_shift G W R 0 t M(right _ _ _ _(right _ _ _ _ h)))(left _ _ _ _ h)).

