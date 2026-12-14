(** Direct certificate-to-certificate transport. The fixed extensionality
    proof is instantiated three times, with the original variable indices. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories ProofTransport LogicalCertificates
  HInterpretation FullNATInterpretation.
From Pi1Reflection Require StandardPart.
From Pi1Syntactic Require Graphs Witness Compiler.
From CutTransfer Require Transfer.
Import ListNotations.
Unset Implicit Arguments.

Definition specialize p t c :=
  mp_certificate (ax_certificate (LInstantiate p t) (Imp (All p) (subst0 t p)))
    c (subst0 t p).

Lemma specialized p i c (ok : check_proof TH c (All p) = true) :
  check_proof TH (specialize p (Var i) c) (subst0 (Var i) p) = true.
Proof.
  pose proof (accepted_proof_language TH c (All p) ok) as wf.
  change (formula_wf TH p=true) in wf. apply check_mp with (p:=All p); [|exact ok].
  apply check_ax; unfold axiom_formula,guard; cbn [raw_axiom formula_wf].
  rewrite wf. assert (w : formula_wf TH (subst0 (Var i) p)=true).
  { apply formula_wf_subst; [intros [|n];reflexivity|exact wf]. }
  now rewrite w.
Qed.

Definition successor_certificate i j k :=
  let first := specialize (All (All (Witness.law 2 1 0))) (Var i) Witness.certificate in
  let second := specialize (All (Witness.law (S (S i)) 1 0)) (Var j) first in
  specialize (Witness.law (S i) (S j) 0) (Var k) second.

Lemma successor_checked i j k : check_proof TH (successor_certificate i j k) (Witness.law i j k) = true.
Proof.
  exact (specialized (Witness.law (S i) (S j) 0) k _
    (specialized (All (Witness.law (S (S i)) 1 0)) j _
    (specialized (All (All (Witness.law 2 1 0))) i _ Witness.checked))).
Qed.

Definition leaf m a (_ : formula) : option (proof_data axiom_tag) :=
  let tr := Graphs.image m in
  match a with
  | LK p q => Some (logical_k (tr p) (tr q))
  | LS p q r => Some (logical_s (tr p) (tr q) (tr r))
  | LC p q => Some (logical_c (tr p) (tr q))
  | LAllDist p q => Some (relativized_all_dist (h_nat_minus_template m) (tr p) (tr q))
  | LVacuous p => Some (relativized_vacuous (h_nat_minus_template m) (tr p))
  | LEqRefl (Var i) => Some (logical_refl (Var i))
  | LEqEuclid (Var i) (Var j) (Var k) => Some (logical_euclid (Var i) (Var j) (Var k))
  | LEqEuclid (Fn1 0 (Var i)) (Var j) (Var k) => Some (successor_certificate i j k)
  | _ => None
  end.

Lemma leaves m a p (ok:Compiler.admitted a = Some p) :
  exists c, leaf m a p = Some c /\ check_proof TH c (Graphs.image m p) = true.
Proof.
  unfold Compiler.admitted in ok; destruct (Compiler.supported a) eqn:core; [|discriminate].
  unfold axiom_formula in ok; destruct (raw_axiom TEA a) as [q|] eqn:raw; [|discriminate].
  apply guard_some in ok as [_ <-]. destruct a; try discriminate;
    cbn [raw_axiom] in raw; inversion raw; subst; clear raw.
  - eexists; split; [reflexivity|apply check_logical_k; apply Graphs.image_language].
  - eexists; split; [reflexivity|apply check_logical_s; apply Graphs.image_language].
  - eexists; split; [reflexivity|apply check_logical_c; apply Graphs.image_language].
  - eexists; split; [reflexivity|apply check_relativized_all_dist; auto using Graphs.image_language,h_nat_minus_template_language].
  - eexists; split; [reflexivity|].
    change (check_proof TH (relativized_vacuous (h_nat_minus_template m) (Graphs.image m p)) (Imp (Graphs.image m p) (All (Imp (h_nat_minus_template m) (Graphs.image m (ren S p)))))=true).
    rewrite Graphs.image_ren. apply check_relativized_vacuous; auto using h_nat_minus_template_language,Graphs.image_language.
  - destruct a; try discriminate. eexists; split; [reflexivity|apply check_logical_refl;reflexivity].
  - destruct a as [i|i|f x|f x y]; try discriminate.
    + destruct b,c; try discriminate. eexists; split; [reflexivity|apply check_logical_euclid;reflexivity].
    + destruct f,x,b,c; try discriminate. eexists; split; [reflexivity|apply successor_checked].
Qed.

Definition run m cert p :=
  transport_certificate Compiler.admitted (axiom_formula TH) (Graphs.image m) (leaf m)
    (guarded_generalization_map (Graphs.image m) (h_nat_minus_template m)) cert p.

Theorem compile m phi cert (legal:formula_wf TPred phi=true)
    (source:check_proof TEA cert (StandardPart.flat phi)=true)
    (fragment:forallb Compiler.line_supported cert=true) :
  { out : proof_data axiom_tag | run m cert (StandardPart.flat phi) = Some out /\
                                check_proof TH out (full_nat_translation m phi)=true }.
Proof.
  assert (accepted : check Compiler.admitted cert (StandardPart.flat phi)=true)
    by now rewrite Compiler.certificate_test,source,fragment.
  assert (total : exists out, run m cert (StandardPart.flat phi)=Some out /\
         check_proof TH out (Graphs.image m (StandardPart.flat phi))=true).
  { apply transport_certificate_total; [reflexivity|apply leaves| |exact accepted].
    apply guarded_generalization_map_correct; [reflexivity|apply h_nat_minus_template_language]. }
  destruct (run m cert (StandardPart.flat phi)) as [out|] eqn:result.
  - exists out; split; [reflexivity|].
    destruct total as [c [same yes]]; inversion same; subst.
    unfold Graphs.image in yes; now rewrite Graphs.retract in yes.
  - exfalso; destruct total as [c [no _]]; discriminate.
Defined.

Definition zero_margin phi cert (accepted:pi1_pred_sentenceb phi=true)
    (source:check_proof TEA cert (StandardPart.flat phi)=true)
    (fragment:forallb Compiler.line_supported cert=true) :
  Transfer.family (full_nat_translation 0 phi).
Proof.
  unfold pi1_pred_sentenceb in accepted; repeat rewrite andb_true_iff in accepted.
  destruct (compile 0 phi cert (proj1 (proj1 accepted)) source fragment) as [out [_ ok]].
  exact (@Transfer.from_certificate out _ ok).
Defined.

Print Assumptions successor_checked.
Print Assumptions compile.
Print Assumptions zero_margin.
