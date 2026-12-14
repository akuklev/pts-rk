(** Reinsert the result at the literal OLD classifier. A second operator
    expects the first function as its operand and returns a type mentioning
    that operand. All terms below are original annotated de Bruijn syntax. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
 CertificateAdequacy CertificateRenaming CertificateEqualityOperations ExplicitCertificateCompiler
 InvariantObstructions.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Concrete.
From DirectBinder Require Import Changed Expressions.
Import Core CommonCodes Structural NativeProofCodes.NativeProofCodes
 CertificatePackets.CertificatePackets CertificateEqualityOperations.CertificateEqualityOperations.
Local Abbreviation U := (𝓤 0).
Section Source.
Variable j:nat.
Variable e:expr.
Local Abbreviation r := (Expressions.result e j).
Definition previous := app (Changed.operator j) (Expressions.argument e).
Definition previous_type := subst (Changed.family j) (Expressions.argument e).
Local Abbreviation current := (Changed.normal j (Some r)).
Local Abbreviation current_type := (Changed.normal_type j (Some r)).
Local Abbreviation z := (𝓤 r).
Definition call {n} : Term nat n := app (lam U (term e)) (𝓤 j).
Definition beta {n} : EqualityCode n := Transitivity (Reduce (Contract U (term e) (𝓤 j))) (Expressions.signed e j).
Lemma beta_ok n : witnessed (@beta n) call z.
Proof. eapply trans_witnessed; [|apply Expressions.signed_ok]. repeat split; reflexivity. Qed.
Definition domain_path {n} : EqualityCode n := eq_product (Refl U) beta.
Lemma domain_ok n : witnessed (@domain_path n) (Π U call) (Π U z).
Proof. apply product_witnessed; [repeat split; reflexivity|apply beta_ok]. Qed.
Ltac clean_binders :=
 unfold previous_type,Expressions.argument,Changed.family,Changed.body,Changed.binder,Changed.image,
   Changed.dom,call,shift,subst in *; cbn [replace rename transpose fin_match eq_rect shift Context.index ctx_pred ctx_top] in *;
 repeat first [rewrite Expressions.substitute by reflexivity|rewrite Expressions.ren by reflexivity];
 reflexivity.
Definition type_path := @eq_product 0 domain_path beta.
Lemma type_ok : witnessed type_path (previous_type) (current_type).
Proof.
 assert (E:previous_type=Π (Π U call) call) by clean_binders.
 rewrite E. apply product_witnessed; [apply domain_ok|apply beta_ok].
Qed.

Definition crossed := lift_equality (fun A=>lam A (term e))
 (fun s=>LamLeft s (term e)) InvariantObstructions.detour.
Lemma crossed_ok : witnessed crossed (Expressions.argument e) (Expressions.argument e).
Proof.
 exact (lift_witnessed 0 0 (fun A=>lam A (term e)) (fun s=>LamLeft s (term e)) InvariantObstructions.detour U U (fun _=>eq_refl) (fun _=>eq_refl) InvariantObstructions.detour_equality_accepted).
Qed.
Definition contract := Reduce (Contract dom (body j) (Expressions.argument e)).
Definition internal : EqualityCode 0 := eq_lambda domain_path (eq_application (Refl (var fzero)) beta).
Definition edge := Transitivity (Concrete.under_app (operator j) crossed)
 (Transitivity contract internal).
Lemma edge_ok : witnessed edge (previous) (current).
Proof.
 eapply trans_witnessed; [apply Concrete.under_app_ok,crossed_ok|].
 eapply trans_witnessed with (u:=subst (body j) (Expressions.argument e)); [repeat split; reflexivity|].
 assert (E:subst (body j) (Expressions.argument e)=lam (Π U call) (app (var fzero) call))
 by clean_binders.
 rewrite E. apply lambda_witnessed; [apply domain_ok|].
 apply application_witnessed; [repeat split; reflexivity|apply beta_ok].
Qed.

Definition original_packet := snd (ExplicitCertificateCompiler.compile_typing (Expressions.original j e)).
Definition normalized_cert : CertificateFor ε (current) (current_type) :=
 lambda_certificate (product_certificate (sort_certificate ε 0) (sort_certificate _ r))
  (application_certificate (A:=U) (B:=z) (variable_certificate (ε & Π U z) fzero) (sort_certificate _ r)).
Definition first : Concrete.Answer ε (previous) (current) (previous_type) :=
 {| Concrete.typed:=conversion_certificate normalized_cert (classifier_certificate original_packet)
     (Symmetry type_path) (symmetry_witnessed _ _ _ _ type_ok);
    Concrete.edge:=edge;Concrete.signed:=edge_ok |}.
Definition weaken {n G s x T} (r:@Concrete.Answer n G s x T) A :
 Concrete.Answer (G & A) (shift s) (shift x) (shift T).
Proof.
 refine {|Concrete.typed:=weaken_packet (Concrete.typed r) A;
          Concrete.edge:=CertificateRenaming.rename_equality (Concrete.edge r) fsucc|}.
 destruct (Concrete.signed r) as [ok [left right]].
 destruct (CertificateRenaming.rename_equality_endpoints _ (Concrete.edge r) _ fsucc) as [el er].
 split; [apply CertificateRenaming.rename_equality_checked,ok|]. rewrite el,er,left,right; auto.
Defined.

Definition D : Term nat 0 := Π U call.
Definition op_type : Term nat 1 := Π (shift (previous_type)) (app (var fzero) (var (fsucc fzero))).
Definition ctx := ε & D & op_type.
Definition family2 : Term nat 3 := app (var fzero) (var (fsucc (fsucc fzero))).
Definition op2 : TypedPacket ctx (var fzero) (shift op_type).
Proof.
 refine {|term_certificate:=variable_certificate ctx fzero;classifier_rank:=_;
         classifier_certificate:=product_certificate
          (weaken_packet (weaken_packet (classifier_certificate original_packet) D) op_type) _|}.
 refine (conversion_certificate (B:=z) _ (sort_certificate _ r) beta (beta_ok 3)).
 set (E:=ctx & shift (shift (previous_type))).
 assert (op:E !! fzero=Π (Π U call) call) by (unfold E,ctx,op_type,D; clean_binders).
 assert (arg:E !! fsucc (fsucc fzero)=Π U call) by (unfold E,ctx,op_type,D; clean_binders).
 pose proof (variable_certificate E fzero) as fn. rewrite op in fn.
 pose proof (variable_certificate E (fsucc (fsucc fzero))) as val. rewrite arg in val.
 pose proof (application_certificate fn val) as ap.
 change (CertificateFor E family2 call).
 replace (@call 3) with (subst (@call 4) (@var nat 3 (fsucc (fsucc fzero)))) by clean_binders.
 exact ap.
Defined.
Definition twice := Concrete.apply_answer (B:=family2) op2
 (weaken_packet (weaken_packet (term_certificate original_packet) D) op_type)
 (weaken (weaken first D) op_type).
Definition old := shift (shift (previous)).
Definition fresh := shift (shift (current)).
Theorem reused : Typed ctx (app (var fzero) fresh) (app old (var (fsucc fzero))) /\
 witnessed (Concrete.edge twice) (app (var fzero) old) (app (var fzero) fresh).
Proof.
 split; [|exact (Concrete.signed twice)].
 pose proof (raw_checked (Concrete.typed twice)) as [check [subject type]].
 pose proof (CertificateAdequacy.certificate_sound _ _ check) as H. rewrite subject,type in H; exact H.
Qed.
End Source.
Print Assumptions first.
Print Assumptions reused.
