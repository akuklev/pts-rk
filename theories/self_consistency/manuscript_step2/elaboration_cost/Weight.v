(** A written weight for actual EqualityCode trees. Each occurrence of a
    literal pays its unary value. Scope is charged at final serialization. *)
From Stdlib Require Export Lia Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Export -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateMassEncoding
 CertificateRankBounds CertificateRenaming CertificateSubstitution CertificateEqualityOperations
 CertificateSerialization StructuralCodes ProofBinaryCodec.
From ManuscriptWeakHead Require Export CheckedEquations TaggedSyntax.
Import NativeProofCodes.NativeProofCodes.

Fixpoint term {n} (t : Term nat n) := match t with
| 𝓤 i => S i | var _ => 1
| Π a b | lam a b => S (term a + term b) | app a b => S (term a + term b) end.
Fixpoint step {n} (s : StepCode n) := match s with
| Contract a b u => S (term a + term b + term u)
| PiLeft p v | LamLeft p v | AppLeft p v => S (step p + term v)
| PiRight v p | LamRight v p | AppRight v p => S (step p + term v) end.
Fixpoint code {n} (e : EqualityCode n) := match e with
| Refl t => S (term t) | Reduce p => S (step p) | Symmetry p => S (code p)
| Transitivity p q => S (code p + code q) end.
Fixpoint leaves {n} (e : EqualityCode n) := match e with
| Refl _ | Reduce _ => 1 | Symmetry p => leaves p | Transitivity p q => leaves p + leaves q end.
Definition cost {n s t} (e : @equation n s t) := code (proj1_sig e).
Definition count {n s t} (e : @equation n s t) := leaves (proj1_sig e).
Lemma nonempty n (t : Term nat n) : 1 <= term t.
Proof. destruct t;cbn [term];lia. Qed.
Lemma count_cost n s t (e : @equation n s t) : count e <= cost e.
Proof. unfold count,cost;induction (proj1_sig e);cbn [code leaves];lia. Qed.
Lemma term_encoding n (t : Term nat n) : Bounds.nodes t <= term t /\ RankEstimate.maxRankLiteral t <= term t.
Proof. induction t;cbn [Bounds.nodes RankEstimate.maxRankLiteral term];lia. Qed.
Lemma step_encoding n (p : StepCode n) : CertificateMass.step_mass p <= step p /\ CertificateRankBounds.step_rank p <= step p.
Proof.
 induction p; cbn [CertificateMass.step_mass CertificateRankBounds.step_rank step CertificateRankBounds.maximum List.fold_right];
 repeat match goal with |- context[Bounds.nodes ?t] => pose proof (term_encoding _ t); generalize dependent (Bounds.nodes t); intros end; lia.
Qed.
Lemma code_encoding n (p : EqualityCode n) : CertificateMass.equality_mass p <= code p /\ CertificateRankBounds.equality_rank p <= code p.
Proof. induction p;cbn [CertificateMass.equality_mass CertificateRankBounds.equality_rank code];
 first [pose proof (term_encoding _ t);lia|match goal with s:StepCode _ |- _ => pose proof (step_encoding _ s);lia end|lia]. Qed.
Definition bits {n s t} (e : @equation n s t) :=
 ProofBinaryCodec.bitlength (ProofBinaryCodec.encode (encode_equality (proj1_sig e))).
Lemma written n s t (e : @equation n s t) : bits e <= 1+96*(n+2*cost e+1)*cost e.
Proof.
 unfold bits,cost;set (p:=proj1_sig e).
 destruct (code_encoding _ p) as [M R].
 pose proof (CertificateMassEncoding.equality_code_cap _ p (code p) (n+code p) R ltac:(lia)).
 pose proof (proj2 (ProofBinaryCodec.encoded_size (encode_equality p)));nia.
Qed.

Lemma term_ren m (t:Term nat m) : forall n (f:Fin m->Fin n),term (rename f t)=term t.
Proof. induction t;intros;cbn [term rename];congruence. Qed.
Lemma step_ren m (p:StepCode m) : forall n (f:Fin m->Fin n),step (CertificateRenaming.rename_step p f)=step p.
Proof. induction p;intros;cbn [CertificateRenaming.rename_step step];rewrite ?term_ren,?IHp;reflexivity. Qed.
Lemma code_ren m (p:EqualityCode m) : forall n (f:Fin m->Fin n),code (CertificateRenaming.rename_equality p f)=code p.
Proof. induction p;intros;cbn [CertificateRenaming.rename_equality code];rewrite ?term_ren,?step_ren,?IHp,?IHp1,?IHp2;reflexivity. Qed.
Lemma count_ren m (p:EqualityCode m) : forall n (f:Fin m->Fin n),leaves (CertificateRenaming.rename_equality p f)=leaves p.
Proof. induction p;intros;cbn [CertificateRenaming.rename_equality leaves];congruence. Qed.
Lemma transpose_bound m n (f : Fin m -> Term nat n) k : 1<=k -> (forall i,term (f i)<=k) ->
 forall i,term (transpose f i)<=k.
Proof. intros K F i;dependent elimination i as [fzero|fsucc i];cbn [transpose fin_match];[exact K|unfold shift;rewrite term_ren;apply F]. Qed.
Lemma term_sub m (t:Term nat m) : forall n (f:Fin m->Term nat n) k,1<=k -> (forall i,term(f i)<=k) ->
 term (replace f t)<=term t*k.
Proof.
 induction t;intros n' rho k K F;cbn [replace term];try specialize (IHt1 _ rho k K F);
 try specialize (IHt2 _ (transpose rho) k K (transpose_bound _ _ _ _ K F));try specialize (IHt2 _ rho k K F);
 try match goal with i:Fin _ |- _ => specialize (F i) end;nia.
Qed.
Lemma step_sub m (p:StepCode m) : forall n (f:Fin m->Term nat n) k,1<=k -> (forall i,term(f i)<=k) ->
 step (CertificateSubstitution.replace_step p f)<=step p*k.
Proof.
 induction p;intros n' f k K F;cbn [CertificateSubstitution.replace_step step];
 pose proof (transpose_bound _ _ _ _ K F) as L;
 try specialize (IHp _ f k K F);try specialize (IHp _ (transpose f) k K L);
 repeat match goal with |- context[term (replace ?g ?t)] =>
    let b:=fresh in pose proof (term_sub _ t _ g k K ltac:(assumption)) as b;
    generalize dependent (term (replace g t)); intros end;nia.
Qed.
Lemma code_sub m (p:EqualityCode m) : forall n (f:Fin m->Term nat n) k,1<=k -> (forall i,term(f i)<=k) ->
 code (CertificateSubstitution.replace_equality p f)<=code p*k.
Proof.
 induction p;intros n' f k K F;cbn [CertificateSubstitution.replace_equality code];
 first [pose proof (term_sub _ t _ f k K F);nia|match goal with s:StepCode _ |- _ => pose proof (step_sub _ s _ f k K F);nia end|
  specialize (IHp _ f k K F);nia|specialize (IHp1 _ f k K F);specialize (IHp2 _ f k K F);nia].
Qed.
Lemma rename_cost m n (f:Fin m->Fin n) s t (E:@equation m s t) :
 cost (renamed f E)=cost E /\ count (renamed f E)=count E.
Proof. destruct E as [p [H [<- <-]]];split;[apply code_ren|apply count_ren]. Qed.
Lemma substitute_cost m n (f:Fin m->Term nat n) s t (E:@equation m s t) k :
 1<=k -> (forall i,term(f i)<=k) -> cost (substituted f E)<=cost E*k.
Proof. destruct E as [p [H [<- <-]]];apply code_sub. Qed.

Lemma map_cost m n (F:Term nat m->Term nat n) (P:StepCode m->StepCode n) k
 (FT:forall t,term(F t)=term t+k) (FP:forall p,step(P p)=step p+k) (e:EqualityCode m) :
 code (CertificateEqualityOperations.lift_equality F P e)=code e+leaves e*k /\
 leaves (CertificateEqualityOperations.lift_equality F P e)=leaves e.
Proof. induction e;cbn [CertificateEqualityOperations.lift_equality code leaves];rewrite ?FT,?FP;nia. Qed.
Lemma operator_cost n s t (u:Term nat n) (E:equation s t) :
 cost (operator u E)=cost E+count E*(1+term u) /\ count (operator u E)=count E.
Proof. apply map_cost;intro;cbn [term step];lia. Qed.
Lemma operand_cost n s t (u:Term nat n) (E:equation s t) :
 cost (operand u E)=cost E+count E*(1+term u) /\ count (operand u E)=count E.
Proof. apply map_cost;intro;cbn [term step];lia. Qed.
Lemma lambda_cost n (A:Term nat n) s t (E:equation s t) :
 cost (lambda_body A E)=cost E+count E*(1+term A) /\ count (lambda_body A E)=count E.
Proof. apply map_cost;intro;cbn [term step];lia. Qed.
