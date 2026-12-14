(** Compare the proposed finite test with the published, unchanged positive
    observation. The residual implication on a failed execution is exactly
    an object-language refuter of that positive observation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural
 DirectRLogic DirectRFiniteTables.
From DirectWitness Require Import Run Machine Graph Retained Observation.
From DirectBinder Require Import Source.
From DirectBinary Require Import Language Formula Evaluate Dictionary Parse Standard Second Control.
From DirectPremise Require Import History Execution Hybrid Separator Realization.
Import Core CommonCodes Structural NegativeLogic FiniteTables ListNotations.
Definition bit q p w := accepts(P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
 (Op.invoke q [E.Var 0])) p w.
Definition prog q := Evaluate.compiler(query q).
Definition log_for q p w := proj1_sig (exact_run (prog q)(Machine.input p w)).
Definition check_type q p w := result(log_for q p w)(claim(prog q)(Machine.input p w)(num 1)).
Local Opaque Evaluate.compiler Formula.query.
Lemma classified q p w : check_type q p w =ᵝ flag(bit q p w).
Proof.
 unfold check_type,log_for. destruct (exact_run (prog q)(Machine.input p w)) as [log spec];cbn [proj1_sig].
 etransitivity;[apply spec|]. unfold prog;rewrite Evaluate.published;fold(bit q p w);destruct(bit q p w);reflexivity.
Qed.
Lemma rank q p w : Typed ε (check_type q p w)(𝓤 1).
Proof. apply sorted. Qed.
Definition bridge q p w := evidence(Arrow(Standard.observed q p w)(check_type q p w)).
Definition refutation q p w := evidence(Arrow(Standard.observed q p w)Bottom).
Definition on_rejection q p w (b:bridge q p w)(failed:bit q p w=false) : refutation q p w.
Proof.
 destruct b as [t T];exists t; eapply tConv;[exact T|eapply Standard.arrow_sorted;
 [apply Standard.obs_rank|apply Standard.bottom_sorted]|].
 apply arrow_beta;[reflexivity|]. pose proof (classified q p w) as E;now rewrite failed in E.
Defined.
Definition from_refutations q p w (fail:bit q p w=false -> refutation q p w) : bridge q p w.
Proof.
 pose proof (classified q p w) as E; destruct(bit q p w) eqn:B.
 - exists (lam (Standard.observed q p w)(lift_closed top_proof)).
   eapply tConv;[|eapply Standard.arrow_sorted;[apply Standard.obs_rank|apply rank]|apply arrow_beta;[reflexivity|symmetry;exact E]].
   change (Typed ε (lam (Standard.observed q p w)(lift_closed top_proof)) (Arrow(Standard.observed q p w)Top)).
   apply (tLam(Standard.obs_rank q p w)).
   pose proof (weakening RankSorts _ _ (Standard.observed q p w) top_inhabited) as H.
   unfold lift_closed in *;exact H.
 - destruct(fail eq_refl) as [t T];exists t.
   eapply tConv;[exact T|eapply Standard.arrow_sorted;[apply Standard.obs_rank|apply rank]|].
   apply arrow_beta;[reflexivity|symmetry;exact E].
Defined.
Definition success_history q p w (H:bit q p w=true) :
 evidence(at_row(quote(claim(prog q)(Machine.input p w)(num 1)))).
Proof. pose proof (full(prog q)(Machine.input p w)) as e.
 unfold prog in *;rewrite Evaluate.published in e;fold(bit q p w) in e;now rewrite H in e.
Defined.
Lemma malformed w : bit Op.ProofQuery 1 w=false.
Proof.
 change (accepts(Source.query false)1 w=false). destruct(accepts(Source.query false)1 w) eqn:H;[|reflexivity].
 destruct(Source.accepted_source _ _ _ H) as [c [bad _]];discriminate bad.
Qed.
Definition positive_control j := success_history Op.ProofQuery (Check.quote(Second.before j))
 (proj1_sig(Control.witness j))(proj2_sig(Control.witness j)).
Theorem negative_control w : check_type Op.ProofQuery 1 w =ᵝ Bottom.
Proof. etransitivity;[apply classified|rewrite malformed;reflexivity]. Qed.
Definition bottom_use p w (a:accepts Published.A p w=true) t
 (T:Typed ε t (Hybrid.classifier Op.BottomQuery)) :=
 arrow_application _ _ _ _ _ (proj2_sig(Hybrid.attack Op.BottomQuery p w a)) T.
Print Assumptions classified.
Print Assumptions on_rejection.
Print Assumptions from_refutations.
Print Assumptions positive_control.
Print Assumptions negative_control.
Print Assumptions bottom_use.
