From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
 ProofBinaryCodec NativeProofCodes CertificateParallelTraces.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Run Machine Graph Observation Branch.
From DirectBinary Require Import Evaluate Language.
From DirectAlgebra Require Import Algebra.
From DirectCounted Require Import Gate Plan Trace Execute Checker Binder Transport Diagonal Readback Control Physical Observe.
Import Core CommonCodes ListNotations.
Definition expansion (p:Machine.program) : Plan.expand(Plan.compile p)=p := Plan.roundtrip p.
Definition marked p : Plan.compile(Evaluate.counted p)=Plan.counted(Plan.compile p) := Plan.marked p.
Definition comparison b v : Gate.use b v =ᵝ
 (if Nat.leb (Machine.count v)(Machine.count b) then Top else Bottom) := Gate.value b v.
Definition observed p x : {t:closed_term|Typed ε t
 (Trace.at_(Run.quote(Machine.fork(Plan.code(Plan.compile p))(Machine.fork x (Machine.run p x)))))} :=
 Execute.compiled p x.
Definition target_rank : Typed ε (Checker.classifier Op.BottomQuery)(𝓤 9) := Checker.ranked _.
Definition separated p w : {f:closed_term|Typed ε f (Arrow (Checker.observation Op.BottomQuery p w)
 (Arrow(Checker.classifier Op.BottomQuery)Bottom))} := Checker.instance _ p w.
Definition apply_attacker p w (yes:accepts Published.A p w=true) t (has:Typed ε t(Checker.classifier Op.BottomQuery)) :
 Typed ε (app(proj1_sig(Checker.attack Op.BottomQuery p w yes))t)Bottom := Checker.use_bottom _ _ _ _ has.
Definition no_raw_agreement h : {t:closed_term|Typed ε t(Arrow
 (Transport.comparison(Algebra.quote(Transport.codes_changed(S h)))(Algebra.quote(Transport.codes_new(S h))))Bottom)} :=
 Transport.reject h.
Definition diagonal_law : Typed ε Diagonal.program
 (close(npis Diagonal.world(Branch.eqn Diagonal.point (NApp(NVar 60)Diagonal.point)))eq_refl) :=
 Diagonal.fixed_point.
Definition accepted_detour : NativeProofCodes.check ε Diagonal.certificate=true :=
 proj2(proj2(proj2 Diagonal.accepted_detour)).
Definition same_output {n} l r (s:@Readback.span n l r) :
 CertificateParallelTraces.run (Readback.left_steps _ _ s) l =
 CertificateParallelTraces.run (Readback.right_steps _ _ s) r :=
 eq_trans(Readback.left_ok _ _ s)(eq_sym(Readback.right_ok _ _ s)).
Definition published_path h j w (a:accepts Published.ProofTrace(Control.code h j)w=true) :
 @Readback.span 0 (Π (Binder.domain h) (Π (var fzero)(var(fsucc fzero))))
                  (Π (𝓤 0) (Π (var fzero)(var(fsucc fzero)))) := Physical.number h j w a.
Definition two_uses h j : Typed ε (app(app(lam(Binder.domain h)(lam(var fzero)(var fzero)))(𝓤 0))(𝓤 j))(𝓤 0) :=
 Control.typed h j.
Print Assumptions expansion.
Print Assumptions marked.
Print Assumptions comparison.
Print Assumptions observed.
Print Assumptions target_rank.
Print Assumptions separated.
Print Assumptions apply_attacker.
Print Assumptions no_raw_agreement.
Print Assumptions diagonal_law.
Print Assumptions accepted_detour.
Print Assumptions same_output.
Print Assumptions published_path.
Print Assumptions two_uses.

Definition guard_delivery paired ok : Observe.read_case paired ok =ᵝ Observe.result_case paired ok :=
 Observe.delivers paired ok.
Definition reader : Typed ε Observe.both Observe.result := Observe.at_checker.
Definition computed h j : Control.term h j =ᵝ 𝓤 j := Control.returns h j.
Print Assumptions guard_delivery.
Print Assumptions reader.
Print Assumptions computed.

(** Distinct redexes force both returned instruction lists to make progress. *)
Module N := NativeProofCodes.NativeProofCodes.
Definition left_redex := @N.Contract 0 (𝓤 0) (var fzero) (𝓤 0).
Definition right_redex := @N.Contract 0 (𝓤 0) (𝓤 0) (𝓤 2).
Definition sideways := N.Transitivity(N.Reduce left_redex)(N.Symmetry(N.Reduce right_redex)).
Definition paths := Readback.recover sideways eq_refl.
Example both_reduce :
 CertificateParallelTraces.run (Readback.left_steps _ _ paths)(N.step_source left_redex)=Some(𝓤 0) /\
 CertificateParallelTraces.run (Readback.right_steps _ _ paths)(N.step_source right_redex)=Some(𝓤 0).
Proof. vm_compute;split;reflexivity. Qed.
Print Assumptions both_reduce.
