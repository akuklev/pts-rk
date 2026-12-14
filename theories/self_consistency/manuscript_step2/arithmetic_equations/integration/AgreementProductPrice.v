(** A uniform price for both certificates returned by the actual five-field
    Church projections, including opening the dependent codomain. *)
From ManuscriptElaborationCost Require Import Weight Operations.
Lemma project3_price n (u v w x y:Term nat n):cost(project3 _ u v w x y)<=
 200+10*(term u+term v+term w+term x+term y).
Proof.
 unfold project3,tuple_open. measure. unfold shift,selector,abs,dummy,field3.
 cbn [term];rewrite !term_ren. cbn [term replace rename transpose fin_match eq_rect].
 repeat first [progress unfold shift | progress cbn [term replace rename transpose fin_match eq_rect]
 | rewrite term_ren | rewrite replace_rename | rewrite replace_var]. lia. Qed.
Definition field_cost n a b c d (A C:expr n)(B D:expr(S n))
 (E:conv (product a b A B)(product c d C D)):=
 3100+102*(cost E+a+b+c+d+term(erase A)+term(erase C)+term(erase B)+term(erase D)).
Lemma prices n a b c d (A C:expr n)(B D:expr(S n)) E :
 let fields:=product_fields n a b c d A C B D E in let Q:=field_cost n a b c d A C B D E in
 cost(snd(fst fields))<=Q /\ cost(snd fields)<=Q.
Proof.
 cbv zeta;unfold field_cost;split.
 - cbn [product_fields product_fields_using snd fst];measure.
   pose proof(project3_price n (𝓤 pi_mark)(𝓤(index a))(𝓤(index b))(erase A)(abs(erase B))).
   pose proof(project3_price n (𝓤 pi_mark)(𝓤(index c))(𝓤(index d))(erase C)(abs(erase D))).
   pose proof(count_cost _ _ _ E);unfold selector,field3,abs,dummy,index,pi_mark in *;cbn [term] in *;lia.
 - pose proof(codomain_price n a b c d A C B D E)as h;rewrite !open_abs_price in h;lia.
Qed.
Theorem written_fields n a b c d (A C:expr n)(B D:expr(S n)) E :
 let fields:=product_fields n a b c d A C B D E in let Q:=field_cost n a b c d A C B D E in
 Nat.max(bits(snd(fst fields)))(bits(snd fields))<=1+96*(S n+2*Q+1)*Q.
Proof.
 intros fields Q;pose proof(prices n a b c d A C B D E)as [L R].
 change (cost(snd(fst fields))<=Q) in L;change (cost(snd fields)<=Q) in R.
 apply Nat.max_lub; eapply Nat.le_trans;[apply written| |apply written|];nia.
Qed.
Print Assumptions written_fields.

(** Bound the unary weights and both endpoint projections directly by the
    bit length of the supplied signed certificate. *)
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificateSerialization
 NormalizedHornProgramBounds.
From ManuscriptArithmeticEquations Require Import AgreementBounds.
Import NativeProofCodes.NativeProofCodes.
Lemma literal_weight n (t:Term nat n):forall F,code_size(encode_term t)<=F->
 term t<=(1+2^F)*code_size(encode_term t).
Proof.
 induction t;intros F H;cbn [encode_term code_size] in H|-*;cbn [term].
 - match type of H with context[encode_nat ?i]=>pose proof(NormalizedHornProgramBounds.numeric_field i F ltac:(lia)) end;nia.
 - specialize (IHt1 F ltac:(lia));specialize (IHt2 F ltac:(lia));nia.
 - nia.
 - specialize (IHt1 F ltac:(lia));specialize (IHt2 F ltac:(lia));nia.
 - specialize (IHt1 F ltac:(lia));specialize (IHt2 F ltac:(lia));nia.
Qed.
Lemma step_weight n (p:StepCode n):forall F,code_size(encode_step p)<=F->
 step p<=(1+2^F)*code_size(encode_step p).
Proof.
 induction p as [n A b u|n p IH t|n t p IH|n p IH t|n t p IH|n p IH t|n t p IH];
 intros F H;cbn [encode_step code_size] in H|-*;cbn [step].
 all: try (pose proof(literal_weight _ A F ltac:(lia));pose proof(literal_weight _ b F ltac:(lia));
   pose proof(literal_weight _ u F ltac:(lia));nia).
 all: try (specialize(IH F ltac:(lia));pose proof(literal_weight _ t F ltac:(lia));nia).
Qed.
Lemma proof_weight n(p:EqualityCode n):forall F,code_size(encode_equality p)<=F->
 Weight.code p<=(1+2^F)*code_size(encode_equality p).
Proof.
 induction p;intros F H;cbn [encode_equality code_size] in H|-*;cbn [Weight.code];
 try specialize (IHp F ltac:(lia));try specialize(IHp1 F ltac:(lia));try specialize(IHp2 F ltac:(lia));
 first[match goal with t:Term nat _ |- _=>pose proof (literal_weight _ t F ltac:(lia)) end|
 match goal with s:StepCode _ |- _=>pose proof(step_weight _ s F ltac:(lia))end|idtac];nia.
Qed.
Lemma product_weight n a b (A:expr n)(B:expr(S n)):
 a+b+term(erase A)+term(erase B)<=term(erase(product a b A B)).
Proof. cbn [erase];unfold pi_code,tuple,abs,shift,index,dummy,pi_mark;
 cbn [term];rewrite !term_ren;cbn [term];lia. Qed.
Definition input_budget n F :=
 let H:=endpoint_space F in let Q:=3100+102*((1+2^F)*F+2*((1+2^H)*H)) in
 1+96*(S n+2*Q+1)*Q.
Theorem input_bits n a b c d (A C:expr n)(B D:expr(S n)) E:
 let fields:=product_fields n a b c d A C B D E in
 Nat.max(bits(snd(fst fields)))(bits(snd fields))<=input_budget n(bits E).
Proof.
 intro fields;pose proof(written_fields n a b c d A C B D E)as old.
 set(F:=bits E);set(H:=endpoint_space F).
 pose proof(size_bits(encode_equality(proj1_sig E)))as size;change(code_size(encode_equality(proj1_sig E))<=F)in size.
 pose proof(proof_weight _ _ _ size)as wc;change(cost E<=(1+2^F)*code_size(encode_equality(proj1_sig E)))in wc.
 destruct(equality_endpoints _ _ _ size)as [L R].
 destruct(proj2_sig E)as [_ [l r]];rewrite l in L;rewrite r in R.
 pose proof(literal_weight _ _ _ L)as u;pose proof(literal_weight _ _ _ R)as v.
 pose proof(product_weight n a b A B);pose proof(product_weight n c d C D).
 fold H in L,R,u,v.
 unfold input_budget;fold F H;pose (Q:=field_cost _ _ _ _ _ _ _ _ _ E).
 change(Nat.max(bits(snd(fst fields)))(bits(snd fields))<=1+96*(S n+2*Q+1)*Q)in old.
 assert(bQ:Q<=3100+102*((1+2^F)*F+2*((1+2^H)*H)))by(unfold Q,field_cost;nia).
 eapply Nat.le_trans;[exact old|].
 apply Nat.add_le_mono_l,Nat.mul_le_mono;[apply Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.add_le_mono_l,Nat.mul_le_mono_l,bQ|exact bQ].
Qed.
Print Assumptions input_bits.

From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticRawSubstitutionModelSyntax.
From ManuscriptArithmeticEquations Require Import Agreement AgreementScope AgreementLiteralValues.
From ManuscriptArithmeticTyping Require TypingProgram AgreementConversion.
From AgreementIntegration Require AgreementSignedProduct.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticTreeCodes.ArithmeticTreeCodes.

Local Lemma write_field G V R W H N F m (X Y:expr m)(q:conv X Y)
 (scope:m<=N)(bit_room:bits q<=F)(room:derives G(Le(limit N F)V))
 (mt:derives G(TypingProgram.model V R(Succ W)H))
 (original:original_rows G R (Succ W)(ambient N F)F):
 AgreementSignedProduct.written G V H m X Y q.
Proof. exact(AgreementConversion.conversion_row G V R (Succ W) H N F m X Y q scope bit_room room mt original). Qed.

Theorem funded_fields n a b c d (A C:expr n)(B D:expr(S n)) E G V W R H:
 let F:=input_budget n(bits E) in let fields:=product_fields n a b c d A C B D E in
 derives G(TypingProgram.model V R (Succ W) H)->derives G(ArithmeticCheckerFacts.model W R (Succ W))->
 derives G(Le(limit (S n) F)V)->derives G(Le(ArithmeticRawSubstitutionModelSyntax.target(scope_width (ambient (S n) F+F)))W)->
 (derives G(Eq(numeral a)(numeral c))*derives G(Eq(numeral b)(numeral d))*
 AgreementSignedProduct.written G V H n A C (snd(fst fields))*
 AgreementSignedProduct.written G V H (S n) B D (snd fields))%type.
Proof.
 intros F fields mt mr room service.
 pose proof(input_bits n a b c d A C B D E)as price.
 change(Nat.max(bits(snd(fst fields)))(bits(snd fields))<=F)in price.
 pose (left_bits:=bits(snd(fst fields)));pose(right_bits:=bits(snd fields)).
 pose (left_room:=Nat.le_trans left_bits (Nat.max left_bits right_bits) F (Nat.le_max_l left_bits right_bits) price).
 pose (right_room:=Nat.le_trans right_bits (Nat.max left_bits right_bits) F (Nat.le_max_r left_bits right_bits) price).
 pose proof(original_rows_from_model G W R (ambient(S n) F) F mr service)as original.
 destruct(fst(fst fields))as [ac bd];repeat split.
 - rewrite ac;apply eq_reflexivity.
 - rewrite bd;apply eq_reflexivity.
 - exact(write_field G V R W H (S n) F n A C (snd(fst fields))
     (Nat.le_succ_diag_r n)left_room room mt original).
 - exact(write_field G V R W H (S n) F (S n) B D (snd fields)
     (Nat.le_refl _)right_room room mt original).
Qed.
Print Assumptions funded_fields.

From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram.
From ManuscriptArithmeticEquations Require AgreementReflection.
From Stdlib Require Import List.
Import ListNotations ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Theorem funded_signed_number n a b c d (A C:expr n)(B D:expr(S n)) e v V0 W0 R0 m0 H0
 (original:holds v(ArithmeticCheckerFacts.model W0 R0 m0))(six:holds v(TypingProgram.model V0 R0 m0 H0))
 (member:holds v(ArithmeticCheckerFacts.fact H0(Succ V0)Tree
  (Agreement.args4 n e (AgreementReflection.tm(erase(product a b A B)))(AgreementReflection.tm(erase(product c d C D)))))):
 let E:=AgreementSignedProduct.recover_equation n (erase(product a b A B))(erase(product c d C D)) e
   (AgreementConversion.read_conversion v V0 W0 R0 m0 H0 n e _ _ original six member) in
 let F:=input_budget n(bits E) in let fields:=product_fields n a b c d A C B D E in
 forall G V W R H, derives G(TypingProgram.model V R (Succ W) H)->derives G(ArithmeticCheckerFacts.model W R (Succ W))->
 derives G(Le(limit (S n) F)V)->derives G(Le(ArithmeticRawSubstitutionModelSyntax.target(scope_width (ambient (S n) F+F)))W)->
 (derives G(Eq(numeral a)(numeral c))*derives G(Eq(numeral b)(numeral d))*
 AgreementSignedProduct.written G V H n A C (snd(fst fields))*
 AgreementSignedProduct.written G V H (S n) B D (snd fields))%type.
Proof. intros E F fields G V W R H;exact(funded_fields n a b c d A C B D E G V W R H). Qed.
Print Assumptions funded_signed_number.
