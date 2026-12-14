(** Compile physical native certificates into deductions for the actual
    relative Horn table, using original checker rows for the two syntax
    opcodes. The external interface is restricted to the supplied budget. *)
From Stdlib Require Import List Lia Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificateSerialization
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerProgram
 ArithmeticClauseInvariant ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ProofBinaryCodec.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows AgreementBounds AgreementNames.
From ManuscriptArithmeticEquations Require Export AgreementResources.
Import ListNotations NativeProofCodes.NativeProofCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Record original_rows J R m D F : Type := {
 scoped : forall n (s:Term nat n), n<=D -> code_size (encode_term s)<=F ->
   derives J (fact R m Scope [numeral n;quoted_term s]);
 beta_substitution : forall n (b:Term nat (S n)) u, n<D ->
   code_size (encode_term b)<=F -> code_size (encode_term u)<=F ->
   derives J (fact R m Substitute [Zero;quoted_term u;quoted_term b;quoted_term (subst b u)])
}.
Definition step_fields {n} (p:StepCode n) :=
 [numeral n;literal (encode_step p);quoted_term (step_source p);quoted_term (step_target p)].
Definition equality_fields {n} (e:EqualityCode n) :=
 [numeral n;literal (encode_equality e);quoted_term (equality_source e);quoted_term (equality_target e)].

Section Compilation.
Variables (J:list formula) (R m H:term) (D F:nat) (V:term).
Local Abbreviation k := (field_level D F).
Context (room:derives J (Le (ceiling k) V)) (install_row:writer J V R m H) (syntax_rows:original_rows J R m D F).
Local Ltac spaces :=
 unfold field_level;try unfold endpoint_space in *;lia.
Local Ltac field :=
 first [apply fit_num;eapply Nat.le_trans;[|apply cap_index];spaces
       |apply fit_literal;spaces].
Local Ltac fund :=
 lazymatch goal with
 | |- fittings _ _ (_::_) => split;[field|fund]
 | |- fittings _ _ [] => exact tt end.
Local Ltac external_rows :=
 cbn [rows syntax inside registers nth map fst snd ArithmeticClauseInvariant.formulas];
 repeat first [match goal with |- derives _ (fact _ _ Scope [_;quoted_term ?s]) =>
       apply (scoped _ _ _ _ _ syntax_rows _ s);lia end
 |match goal with |- derives _ (fact _ _ Substitute [_;quoted_term ?u;quoted_term ?b;_]) =>
       apply (beta_substitution _ _ _ _ _ syntax_rows _ b u);lia end
 |apply eq_reflexivity|lazymatch goal with |- derives _ (And _ _) => apply and_intro end].
Local Ltac write_row tag xs :=
 apply (write J k V R m H tag xs room install_row);[fund| |solve [external_rows]].
Local Ltac child_one ih :=
 apply and_intro;[apply ih;lia|apply eq_reflexivity].
Local Abbreviation sp := (fun n (s:StepCode n)=>literal (encode_step s)).
Local Abbreviation eqc := (fun n (e:EqualityCode n)=>literal (encode_equality e)).

Theorem quote_step_with_room n (p:StepCode n) : n+code_size (encode_step p)<D ->
 code_size (encode_step p)<=F -> derives J (fact H (Succ V) Context (step_fields p)).
Proof.
 induction p;intros N Size;cbn [encode_step code_size] in N,Size.
 - pose proof (step_endpoints _ (Contract t t0 t1) F Size) as E.
   cbn [step_target] in E. write_row contract [numeral n;quoted_term t;quoted_term t0;quoted_term t1;quoted_term (subst t0 t1)].
   apply eq_reflexivity.
 - pose proof (step_endpoints _ p F ltac:(lia)).
   write_row (left pi) [numeral n;sp _ p;quoted_term (step_source p);quoted_term (step_target p);quoted_term t]. child_one IHp.
 - pose proof (step_endpoints _ p F ltac:(lia)).
   write_row (right pi) [numeral n;quoted_term t;sp _ p;quoted_term (step_source p);quoted_term (step_target p)]. child_one IHp.
 - pose proof (step_endpoints _ p F ltac:(lia)).
   write_row (left lambda) [numeral n;sp _ p;quoted_term (step_source p);quoted_term (step_target p);quoted_term t]. child_one IHp.
 - pose proof (step_endpoints _ p F ltac:(lia)).
   write_row (right lambda) [numeral n;quoted_term t;sp _ p;quoted_term (step_source p);quoted_term (step_target p)]. child_one IHp.
 - pose proof (step_endpoints _ p F ltac:(lia)).
   write_row (left app) [numeral n;sp _ p;quoted_term (step_source p);quoted_term (step_target p);quoted_term t]. child_one IHp.
 - pose proof (step_endpoints _ p F ltac:(lia)).
   write_row (right app) [numeral n;quoted_term t;sp _ p;quoted_term (step_source p);quoted_term (step_target p)]. child_one IHp.
Defined.

Theorem quote_equal_with_room n (e:EqualityCode n) : n+code_size (encode_equality e)<D ->
 code_size (encode_equality e)<=F -> equality_check e=true ->
 derives J (fact H (Succ V) Tree (equality_fields e)).
Proof.
 induction e;intros N Size Check;cbn [encode_equality code_size] in N,Size.
 - write_row refl [numeral n;quoted_term t];apply eq_reflexivity.
 - pose proof (step_endpoints _ s F ltac:(lia)).
   write_row reduce [numeral n;sp _ s;quoted_term (step_source s);quoted_term (step_target s)].
   child_one quote_step_with_room.
 - pose proof (equality_endpoints _ e F ltac:(lia)).
   write_row sym [numeral n;eqc _ e;quoted_term (equality_source e);quoted_term (equality_target e)].
   apply and_intro;[apply IHe;try lia;exact Check|apply eq_reflexivity].
 - cbn [equality_check] in Check;apply andb_true_iff in Check as [P Same].
   apply andb_true_iff in P as [L R0]. apply term_eqb_correct in Same.
   pose proof (equality_endpoints _ e1 F ltac:(lia)).
   pose proof (equality_endpoints _ e2 F ltac:(lia)).
   write_row trans [numeral n;eqc _ e1;eqc _ e2;quoted_term (equality_source e1);
                    quoted_term (equality_target e1);quoted_term (equality_target e2)].
   apply and_intro;[apply IHe1;try lia;exact L|].
   apply and_intro;[|apply eq_reflexivity].
   change (derives J (fact H (Succ V) Tree [numeral n;eqc _ e2;
            quoted_term (equality_target e1);quoted_term (equality_target e2)])).
   rewrite Same;apply IHe2;try lia;exact R0.
Defined.
End Compilation.
Definition quote_step J R m H D F :=
 let V:=ceiling (field_level D F) in fun M =>
 quote_step_with_room J R m H D F V (ArithmeticOrderDeductions.reflexive J V) (equation_writer J V R m H M).
Definition quote_equal J R m H D F :=
 let V:=ceiling (field_level D F) in fun M =>
 quote_equal_with_room J R m H D F V (ArithmeticOrderDeductions.reflexive J V) (equation_writer J V R m H M).

Print Assumptions quote_step.
Print Assumptions quote_equal.

From PTSrk.SelfConsistency Require Import ArithmeticCallCongruence.
From ManuscriptArithmeticEquations Require Import AgreementSemantics AgreementReflection.

Definition args4 n c s t := [numeral n;numeral c;numeral s;numeral t].
Definition lift_names J H m op n c s t :
 derives J (fact H m op [numeral n;literal c;literal s;literal t]) ->
 derives J (fact H m op (args4 n (ArithmeticTreeCodes.encode c) (ArithmeticTreeCodes.encode s) (ArithmeticTreeCodes.encode t))).
Proof.
 intro D;eapply fact_equal;[|exact D].
 unfold invoke,args4;cbn [tuple_term];repeat first [apply eq_reflexivity|apply named_literal|apply ArithmeticCallCongruence.pair_equal].
Defined.

Definition ambient n F:=S (n+F).
Definition field_budget n F:=field_level (ambient n F) F.
Definition limit n F:=ceiling (field_budget n F).

Lemma ambient_room n c : n+code_size c<ambient n (certificate_bits c).
Proof. unfold ambient;pose proof (size_bits c);lia. Qed.
Local Opaque numeral tree_cap fact EquationProgram.model.
Theorem numeral_equality J R m H n (e:EqualityCode n) :
 let F:=certificate_bits (encode_equality e) in let V:=limit n F in
 derives J (EquationProgram.model V R m H) -> original_rows J R m (ambient n F) F ->
 equality_check e=true ->
 derives J (fact H (Succ V) Tree (args4 n (ArithmeticTreeCodes.encode (encode_equality e))
    (AgreementReflection.tm (equality_source e)) (AgreementReflection.tm (equality_target e)))).
Proof.
 cbv zeta;intros M Rows Q.
 exact (lift_names J H (Succ (limit n (certificate_bits (encode_equality e)))) Tree n (encode_equality e)
    (encode_term (equality_source e)) (encode_term (equality_target e))
  (quote_equal J R m H (ambient n (certificate_bits (encode_equality e))) (certificate_bits (encode_equality e))
    M Rows n e (ambient_room n _) (size_bits _) Q)).
Defined.
Theorem numeral_step J R m H n (p:StepCode n) :
 let F:=certificate_bits (encode_step p) in let V:=limit n F in
 derives J (EquationProgram.model V R m H) -> original_rows J R m (ambient n F) F ->
 derives J (fact H (Succ V) Context (args4 n (ArithmeticTreeCodes.encode (encode_step p))
    (AgreementReflection.tm (step_source p)) (AgreementReflection.tm (step_target p)))).
Proof.
 cbv zeta;intros M Rows.
 exact (lift_names J H (Succ (limit n (certificate_bits (encode_step p)))) Context n (encode_step p)
    (encode_term (step_source p)) (encode_term (step_target p))
  (quote_step J R m H (ambient n (certificate_bits (encode_step p))) (certificate_bits (encode_step p))
    M Rows n p (ambient_room n _) (size_bits _))).
Defined.

Section Readback.
Variables (v:nat->nat) (V W R m H:term).
Hypotheses (original:holds v (ArithmeticCheckerFacts.model W R m))
 (table:holds v (EquationProgram.model V R m H)).
Lemma read_numerals op n c s t :
 holds v (fact H (Succ V) op (args4 n c s t)) -> AgreementReflection.meaning op [n;c;s;t].
Proof.
 intro P;pose proof (proj1 (fact_value v H (Succ V) op (args4 n c s t)) P) as D.
 unfold args4 in D;cbn [map term_value] in D;
 rewrite !numeral_value in D;exact (reflect_table v V W R m H original table op n c s t D).
Qed.
Theorem decode_equality_row n c s t :
 holds v (fact H (Succ V) Tree (args4 n (ArithmeticTreeCodes.encode c) s t)) ->
 exists e:EqualityCode n,decode_equality c n=Some e /\ equality_check e=true /\
  AgreementReflection.tm (equality_source e)=s /\ AgreementReflection.tm (equality_target e)=t.
Proof.
 intro B;destruct (read_numerals _ _ _ _ _ B) as [e [Q [C [Sx Tx]]]].
 apply ArithmeticTreeCodes.encode_injective in C;subst c;exists e;split;[apply equality_roundtrip|auto].
Qed.
Theorem decode_step_row n c s t :
 holds v (fact H (Succ V) Context (args4 n (ArithmeticTreeCodes.encode c) s t)) ->
 exists p:StepCode n,decode_step c n=Some p /\
  AgreementReflection.tm (step_source p)=s /\ AgreementReflection.tm (step_target p)=t.
Proof.
 intro B;destruct (read_numerals _ _ _ _ _ B) as [p [C [Sx Tx]]].
 apply ArithmeticTreeCodes.encode_injective in C;subst c;exists p;split;[apply step_roundtrip|auto].
Qed.
End Readback.

(** The input number uses the prefix codec. The equation table uses polynomial
    pairing. This bridge passes the same parsed tree through both encodings. *)
Theorem binary_equality J R m H p c n (e:EqualityCode n) :
 ProofBinaryCodec.decode p=Some c -> decode_equality c n=Some e -> equality_check e=true ->
 let F:=ProofBinaryCodec.bitlength p in let V:=limit n F in
 derives J (EquationProgram.model V R m H) -> original_rows J R m (ambient n F) F ->
 derives J (fact H (Succ V) Tree (args4 n (ArithmeticTreeCodes.encode c)
    (AgreementReflection.tm (equality_source e)) (AgreementReflection.tm (equality_target e)))).
Proof.
 intros P C Q;apply equality_decode_encode in C;subst c;apply ProofBinaryCodec.decode_exact in P;subst p.
 cbv zeta;intros M Rows;exact (numeral_equality J R m H n e M Rows Q).
Defined.
Print Assumptions binary_equality.
Print Assumptions numeral_step.
Print Assumptions decode_equality_row.
Print Assumptions decode_step_row.

(** A caller may supply one allowance for every physical certificate in a
    derivation. All eleven cases in a compilation then use the same table. *)
Lemma budget_room n c B : certificate_bits c<=B -> n+code_size c<ambient n B /\ code_size c<=B.
Proof. unfold ambient;pose proof (size_bits c);lia. Qed.

Theorem equality_at_budget J R m H n B (e:EqualityCode n)
 (budget:certificate_bits (encode_equality e)<=B) (valid:equality_check e=true)
 (model:derives J (EquationProgram.model (limit n B) R m H))
 (rows:original_rows J R m (ambient n B) B) :
 derives J (fact H (Succ (limit n B)) Tree (args4 n (ArithmeticTreeCodes.encode (encode_equality e))
    (AgreementReflection.tm (equality_source e)) (AgreementReflection.tm (equality_target e)))).
Proof.
 destruct (budget_room n _ _ budget) as [N Sx].
 exact (lift_names J H (Succ (limit n B)) Tree n (encode_equality e)
    (encode_term (equality_source e)) (encode_term (equality_target e))
    (quote_equal _ _ _ _ _ _ model rows n e N Sx valid)).
Defined.
Theorem step_at_budget J R m H n B (p:StepCode n)
 (budget:certificate_bits (encode_step p)<=B)
 (model:derives J (EquationProgram.model (limit n B) R m H))
 (rows:original_rows J R m (ambient n B) B) :
 derives J (fact H (Succ (limit n B)) Context (args4 n (ArithmeticTreeCodes.encode (encode_step p))
    (AgreementReflection.tm (step_source p)) (AgreementReflection.tm (step_target p)))).
Proof.
 destruct (budget_room n _ _ budget) as [N Sx].
 exact (lift_names J H (Succ (limit n B)) Context n (encode_step p)
    (encode_term (step_source p)) (encode_term (step_target p))
    (quote_step _ _ _ _ _ _ model rows n p N Sx)).
Defined.

(** Both directions at the same scope, input number, two proposed endpoints
    and table. Classical logic is an explicit parameter solely of the
    standard interpretation of EA deductions in the completeness direction. *)
Section StandardAgreement.
Variable em:forall P:Prop,P \/ ~P.
Variables (J:list formula) (v:nat->nat) (W R m H:term) (n B:nat).
Local Abbreviation V := (limit n B).
Local Abbreviation Gamma := (EquationProgram.model V R m H::J).
Hypotheses (context_true:forall A,In A J->holds v A)
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (equations:holds v (EquationProgram.model V R m H))
 (rows:original_rows Gamma R m (ambient n B) B).
Local Definition table_proof : derives Gamma (EquationProgram.model V R m H) :=
 assumption Gamma (EquationProgram.model V R m H) (or_introl eq_refl).
Local Lemma evaluate_deduction A (d:derives Gamma A) : holds v A.
Proof. apply (deduction_true em _ _ d v);intros U [<-|Uin];auto. Qed.

Theorem binary_equality_iff p c s t (parsed:ProofBinaryCodec.decode p=Some c)
 (budget:ProofBinaryCodec.bitlength p<=B) :
 holds v (fact H (Succ V) Tree (args4 n (ArithmeticTreeCodes.encode c) s t)) <->
 exists e:EqualityCode n,decode_equality c n=Some e /\ equality_check e=true /\
   AgreementReflection.tm (equality_source e)=s /\ AgreementReflection.tm (equality_target e)=t.
Proof.
 split;[exact (decode_equality_row _ _ _ _ _ _ original equations _ _ _ _)|].
 intros [e [C [Q [<- <-]]]]. apply equality_decode_encode in C;subst c.
 apply ProofBinaryCodec.decode_exact in parsed;subst p.
 exact (evaluate_deduction _ (equality_at_budget _ _ _ _ _ _ e budget Q table_proof rows)).
Qed.
Theorem binary_step_iff p c s t (parsed:ProofBinaryCodec.decode p=Some c)
 (budget:ProofBinaryCodec.bitlength p<=B) :
 holds v (fact H (Succ V) Context (args4 n (ArithmeticTreeCodes.encode c) s t)) <->
 exists q:StepCode n,decode_step c n=Some q /\
   AgreementReflection.tm (step_source q)=s /\ AgreementReflection.tm (step_target q)=t.
Proof.
 split;[exact (decode_step_row _ _ _ _ _ _ original equations _ _ _ _)|].
 intros [q [C [<- <-]]]. apply step_decode_encode in C;subst c.
 apply ProofBinaryCodec.decode_exact in parsed;subst p.
 exact (evaluate_deduction _ (step_at_budget _ _ _ _ _ _ q budget table_proof rows)).
Qed.
End StandardAgreement.

From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions.
Definition row_limit n B:=tree_cap (10+field_budget n B).
Definition table_limit n B:=2^(2*S (row_limit n B)).
Lemma capacity_value n B v :
 term_value v (ArithmeticFiniteSetActions.capacity (Succ (limit n B)))=table_limit n B.
Proof.
 change (2^(2*S (term_value v (numeral (row_limit n B))))=table_limit n B).
 rewrite numeral_value;reflexivity.
Qed.
Theorem bounded_table J R m n B :
 derives J (BEx (ArithmeticFiniteSetActions.capacity (Succ (limit n B)))
  (EquationProgram.model (shift_term (limit n B)) (shift_term R) (shift_term m) (Var 0))).
Proof. exact (EquationProgram.build_table J (limit n B) R m). Defined.

(** Scope is an independent input. Even the address of a reflexivity row for
    the same closed sort can exceed any function of its certificate bits. *)
Theorem scope_required (f:nat->nat) :
 exists n, let e:=@Refl n (𝓤 0) in
 f (certificate_bits (encode_equality e)) <
 call Tree [n;ArithmeticTreeCodes.encode (encode_equality e);
    AgreementReflection.tm (equality_source e);AgreementReflection.tm (equality_target e)].
Proof.
 set (b:=certificate_bits (encode_equality (@Refl 0 (𝓤 0)))).
 exists (S (f b));cbv zeta.
 match goal with |- _ < call Tree (_::?xs) =>
    change (f b < pair (opcode_number Tree) (pair (S (f b)) (tuple xs))) end.
 eapply Nat.lt_trans;[exact (Nat.lt_succ_diag_r _)|].
 match goal with |- ?a < pair ?op (pair ?a ?rest) =>
   exact (Nat.lt_trans _ _ _ (proj1 (pair_bounds a rest))
                           (proj1 (proj2 (pair_bounds op (pair a rest))))) end.
Qed.
Print Assumptions binary_step_iff.
Print Assumptions binary_equality_iff.
Print Assumptions capacity_value.
Print Assumptions bounded_table.
Print Assumptions scope_required.

(** The last recursive premise of a six-rule conversion. The sigma input is
    definitionally the manuscript's CheckedEquations.equation. The writer
    can be instantiated by TypingRows.equation on the combined table. *)
From PTSrk.SelfConsistency Require Import CertificateEqualityOperations.
Theorem retained_conversion J V R m H (scope_budget B n:nat) (s t:Term nat n)
 (proof:{e:EqualityCode n | CertificateEqualityOperations.witnessed e s t})
 (scope:n<=scope_budget) (bits:certificate_bits (encode_equality (proj1_sig proof))<=B)
 (room:derives J (Le (limit scope_budget B) V)) (install:writer J V R m H)
 (syntax_rows:original_rows J R m (ambient scope_budget B) B) :
 derives J (fact H (Succ V) Tree
   [numeral n;literal (encode_equality (proj1_sig proof));quoted_term s;quoted_term t]).
Proof.
 destruct proof as [e [Q [<- <-]]];cbn [proj1_sig] in *.
 destruct (budget_room scope_budget _ _ bits) as [N Size].
 exact (quote_equal_with_room J R m H (ambient scope_budget B) B V room install syntax_rows
   n e ltac:(lia) Size Q).
Defined.
Print Assumptions retained_conversion.
