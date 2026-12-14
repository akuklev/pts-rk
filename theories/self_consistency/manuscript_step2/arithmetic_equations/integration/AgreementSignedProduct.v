(** Project an arbitrary signed certificate number between the Church
    erasures of two supplied native products. Decoding determines the actual
    proof object. Both projected certificates are then written into one joint
    table, at the outer depth and its successor respectively. *)
From Stdlib Require Import List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificateSerialization CertificateEqualityOperations
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRawSubstitutionModelSyntax.
From ManuscriptWeakHead Require Import CheckedEquations TaggedSyntax.
From ManuscriptArithmeticEquations Require Import Agreement AgreementBounds AgreementScope AgreementNames AgreementReflection
 AgreementSemantics AgreementLiteralValues.
From ManuscriptArithmeticTyping Require Import TypingProgram AgreementConversion SixCode.
Import ListNotations NativeProofCodes.NativeProofCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.
Lemma same_literal n (s t:Term nat n):AgreementReflection.tm s=AgreementReflection.tm t->s=t.
Proof.
 intro E;apply ArithmeticTreeCodes.encode_injective in E.
 apply(f_equal(fun c=>decode_term c n))in E;rewrite !term_roundtrip in E;injection E;trivial.
Qed.
Definition recover_numbered n (t u:Term nat n) e
 (hit:AgreementReflection.meaning Tree [n;e;AgreementReflection.tm t;AgreementReflection.tm u]) :
 {q:equation t u | ArithmeticTreeCodes.encode(encode_equality(proj1_sig q))=e}.
Proof.
 pose proof (proj2 (equality_image_iff n e _ _) hit) as test;unfold equality_image in test.
 destruct(unpack_tree (S e)e)as [tree|];[|discriminate].
 destruct(decode_equality tree n)as [p|];[|discriminate].
 rewrite !andb_true_iff,!Nat.eqb_eq in test;destruct test as [[[checked number] src] dst].
 assert (proof : CertificateEqualityOperations.witnessed p t u)
   by (split;[exact checked|split;apply same_literal;assumption]).
 exists (exist _ p proof);exact number.
Defined.

Definition recover_equation n (t u:Term nat n) e hit:equation t u:=
 proj1_sig(recover_numbered n t u e hit).
Theorem recovered_number n (t u:Term nat n) e hit:
 ArithmeticTreeCodes.encode(encode_equality(proj1_sig(recover_equation n t u e hit)))=e.
Proof. exact(proj2_sig(recover_numbered n t u e hit)). Qed.

Section Input.
Variables (n a b c d:nat)(A C:expr n)(B D:expr (S n))(e:nat).
Let lhs:=TaggedSyntax.product a b A B.
Let rhs:=TaggedSyntax.product c d C D.
Definition projected (hit:AgreementReflection.meaning Tree [n;e;AgreementReflection.tm(erase lhs);AgreementReflection.tm(erase rhs)]) :=
 product_fields n a b c d A C B D (recover_equation n (erase lhs)(erase rhs)e hit).
Definition bits_of {m x y}(q:@equation m x y):=certificate_bits (encode_equality (proj1_sig q)).
Definition written G V H m (X Y:expr m)(q:conv X Y):=
 derives G(ArithmeticCheckerFacts.fact H(Succ V) Tree [numeral m;literal(encode_equality(proj1_sig q));SixCode.erased X;SixCode.erased Y]).
Theorem from_signed_row v V0 W0 R0 m0 H0
 (original:holds v (ArithmeticCheckerFacts.model W0 R0 m0))(six:holds v(TypingProgram.model V0 R0 m0 H0))
 (member:holds v(ArithmeticCheckerFacts.fact H0(Succ V0) Tree
   (Agreement.args4 n e (AgreementReflection.tm(erase lhs))(AgreementReflection.tm(erase rhs))))) :
 let fields:=projected (read_conversion v V0 W0 R0 m0 H0 n e _ _ original six member) in
 let dom:=snd(fst fields) in let cod:=snd fields in let F:=Nat.max(bits_of dom)(bits_of cod) in
 forall G V W R H,derives G(TypingProgram.model V R (Succ W) H)->derives G(ArithmeticCheckerFacts.model W R (Succ W))->
 derives G(Le(limit (S n) F)V)->derives G(Le(ArithmeticRawSubstitutionModelSyntax.target(scope_width (ambient (S n) F+F)))W)->
 (derives G(Eq(numeral a)(numeral c))*derives G(Eq(numeral b)(numeral d))*
  written G V H n A C dom*written G V H (S n) B D cod)%type.
Proof.
 intros fields dom cod F G V W R H target raw room service.
 pose(receipts:=original_rows_from_model G W R (ambient (S n) F) F raw service).
 destruct(fst(fst fields)) as [ac bd].
 repeat split.
 - rewrite ac;apply eq_reflexivity.
 - rewrite bd;apply eq_reflexivity.
 - exact (conversion_row G V R (Succ W) H (S n) F n A C dom (Nat.le_succ_diag_r n) (Nat.le_max_l _ _) room target receipts).
 - exact (conversion_row G V R (Succ W) H (S n) F (S n) B D cod (Nat.le_refl _) (Nat.le_max_r _ _) room target receipts).
Defined.
End Input.
Print Assumptions recover_equation.
Print Assumptions recovered_number.
Print Assumptions from_signed_row.
