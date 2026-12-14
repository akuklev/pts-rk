(** All witnesses of the Hilbert replay live in the initial semiring itself.
    [refutation] speaks of the actual inference and remainder relations on
    that structure, so its exclusion can be supplied by local soundness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics EARelationalSemantics
 EARelationalModelLaws EAInterpretation EANativeOrder EANativeCodingSyntax EAAckermannNumerals
 EANativeFiniteSemantics EAPredicateNormalization SuperexponentialCut EASumSemantics.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierSplice QVerifierMatrix
 QVerifierReadback QVerifierTransfer QVerifierSegment QVerifierReplay.
From Pi1Limits Require ShortcutDenial ShortcutTuple.
From Pi1Reification Require Cuts.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition refutation J c d last :=
 exists rest,run target [] prefix=Some(closed_number(thm q7)::rest) /\ checked J rest /\
 (forall i, er_order J i last -> exists f,beta J c d i f /\ legal J target (before J c d i rest) f) /\
 (exists f,beta J c d last f /\ named J (closed_number contradiction) f).

Lemma code_polynomial p:polynomial(code p)=true.
Proof.
 assert(dig:forall n,polynomial(numeral n)=true) by (induction n;[reflexivity|exact IHn]).
 induction p;cbn [code polynomial QVerifierMatrix.pairing add mul succ];rewrite ?IHp,?IHp1,?IHp2,?dig;reflexivity.
Qed.
Lemma guard_small g : bounded(guard g) /\ pure(guard g)=true.
Proof. destruct g;split;try solve[repeat constructor];cbn [guard pure le];rewrite !code_polynomial;reflexivity. Qed.

Section Local.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M)
 (D:er_carrier M->Prop) (cut:semiring M D) (base:{x|D x}).
Let J:=segment M D base.
Let A:=er_model_algebra M hm.
Definition val:er_carrier J->er_carrier M:=@proj1_sig _ D.
Definition lift_env (rho:er_valuation M) (live:forall i,D(rho i)):er_valuation J:=
 fun i=>exist D _ (live i).

Lemma natural_inside k v : eaa_index_value M k v -> D v.
Proof. revert v;induction k;intros v value;[apply(zeros M D cut v value)|].
 destruct value as [u [prev step]];exact(successors M D cut u v (IHk u prev)step).
Qed.
Lemma natural_read k v : eaa_index_value J k v <-> eaa_index_value M k (val v).
Proof. revert v;induction k;intro v;[reflexivity|].
 split.
 - intros [u [prev step]];exists(val u);split;[exact(proj1(IHk u)prev)|exact step].
 - intros [u [prev step]]. pose(uu:=exist D u (natural_inside k u prev)).
   exists uu;split;[apply(proj2(IHk uu));exact prev|exact step].
Qed.
Lemma eval rho live p f :
 er_term_denote J (lift_env rho live) (code p) f <-> er_term_denote M rho (code p) (val f).
Proof. apply(term_agreement M classic hm D cut base _ (code_polynomial p));intros i;reflexivity. Qed.
Lemma output_inside rho (live:forall i,D(rho i)) p v :
 er_term_denote M rho (code p) v -> D v.
Proof. apply(inside M classic hm D cut _ (code_polynomial p));intros;apply live. Qed.

Lemma beta_into c d i f : beta M (val c)(val d)(val i)(val f) -> beta J c d i f.
Proof.
 intros (si & p & m & hs & hp & hm' & small & q & prod & qc & product & sum).
 pose (si':=exist D si (successors M D cut _ _ (proj2_sig i) hs)).
 pose (p':=exist D p (products M D cut _ _ _ (proj2_sig si')(proj2_sig d)hp)).
 pose (m':=exist D m (successors M D cut _ _ (proj2_sig p')hm')).
 pose (q':=exist D q (initial M D cut _ _ qc (proj2_sig c))).
 pose (prod':=exist D prod (products M D cut _ _ _ (proj2_sig q')(proj2_sig m')product)).
 exists si',p',m';split;[exact hs|]. split;[exact hp|]. split;[exact hm'|].
 split;[exact small|]. exists q',prod';repeat split;assumption.
Qed.
Lemma previous_into c d i f: previous M (val c)(val d)(val i)(val f) -> previous J c d i f.
Proof.
 intros [j [ji [lt row]]]. pose(j':=exist D j (initial M D cut _ _ ji (proj2_sig i))).
 exists j';split;[exact ji|]. split;[exact lt|apply beta_into;exact row].
Qed.

(** The register vector of each inference is supported in the subcut. *)
Lemma inference r rho (live:forall i,D(rho i)) (f:er_carrier J) (prior:er_carrier J->Prop)
 (member:In r target) (test:forall g,In g(tests r)->er_formula_denote M rho (guard g))
 (pre:forall p,In p(premises r)->exists v:er_carrier J,er_term_denote M rho(code p)(val v) /\ prior v)
 (head_value:er_term_denote M rho(code(head r))(val f)): legal J target prior f.
Proof.
 exists r,(lift_env rho live);split;[exact member|]. split.
 - intros g inside;destruct(guard_small g) as [bd pure].
   exact(proj2(agreement M classic hm D cut base _ bd pure (lift_env rho live) rho ltac:(intro;reflexivity))(test g inside)).
 - split;[|exact(proj2(eval rho live _ f)head_value)].
   intros p inside;destruct(pre p inside) as [v [den ok]];exists v;split;[exact(proj2(eval _ live _ v)den)|exact ok].
Qed.

Lemma header_cell prior l n : execute target prior l=Some n -> certified_cell J prior n.
Proof.
 destruct l as [i args];unfold execute;set(nu:=fun j=>nth j args 0%N).
 destruct(nth_error target i) as [r|] eqn:idx;[|discriminate].
 destruct (_ && _ && _) eqn:gate;[|discriminate]. intro done;injection done as eqn;subst n.
 apply andb_true_iff in gate as [one pre];apply andb_true_iff in one as [_ tests].
 intros f hf;destruct(names M hm args) as [rho values].
 pose(live:=fun i=>natural_inside _ _ (values i)).
 apply(inference r rho live f _ (nth_error_In _ _ idx)).
 - intros g hg;exact(test_reads M classic hm rho nu g values (proj1(forallb_forall _ _)tests g hg)).
 - intros p hp;apply(proj1(forallb_forall _ _)pre p) in hp.
   apply existsb_exists in hp as [m [occ eqn]];apply N.eqb_eq in eqn;subst m.
   destruct(eaa_index_value_total M hm (N.to_nat(number nu p))) as [v hv].
   pose(v':=exist D v (natural_inside _ _ hv));exists v';split.
   + exact(proj2(pattern_denotes M hm _ _ _ _ values)hv).
   + exists(number nu p);split;[exact occ|apply(proj2(natural_read _ v'));exact hv].
 - apply(proj2(pattern_denotes M hm rho nu _ _ values)),(proj1(natural_read _ f)),hf.
Qed.
Lemma prefix_inside : exists rest,run target [] prefix=Some(closed_number(thm q7)::rest) /\
 checked J rest /\ certified_cell J rest (closed_number(thm q7)).
Proof.
 assert(go:forall ls prior out,run target prior ls=Some out -> checked J prior -> checked J out).
 { induction ls as [|l ls IH];intros prior out;cbn [run].
   - intros eqn ok;injection eqn as eqn;now subst out.
   - destruct(execute target prior l) as [f|] eqn:cell;[|discriminate].
     intros suffix ok;apply(IH _ _ suffix),checked_push;[exact ok|exact(header_cell _ _ _ cell)]. }
 destruct(accepted_last _ _ _ _ predecessor_proof) as [rest valid].
 pose proof(go _ _ _ valid (checked_nil J)) as ok;inversion ok;subst;exists rest;auto.
Qed.

Lemma live_enter xs rho (ok:Forall D xs) (env:forall i,D(rho i)) : forall j,D(enter M xs rho j).
Proof. revert rho env;induction ok;intros rho env j;[apply env|]. apply IHok;intros [|i];[assumption|apply env]. Qed.

Theorem local_replay (sigma:er_valuation J) :
 er_formula_denote J sigma (refutes false) -> refutation J (sigma 0)(sigma 1)(sigma 2).
Proof.
 set(rho:=fun i=>val(sigma i)).
 intro source_ok. pose proof(proj1(agreement M classic hm D cut base _ (bounded_refutes false)
   (proj2(proj2(shape false))) sigma rho ltac:(intro;reflexivity))source_ok) as table.
 destruct prefix_inside as [rest [actual [history replay]]];exists rest;split;[exact actual|]. split;[exact history|].
 destruct(proj1(er_and_denote M classic rho _ _)table) as [last rows].
 split.
 - intros i hi. pose(ir:=er_extend M (val i) rho).
   pose proof(proj1(enc_bounded_forall_denote M A rho (Var 2) _ _ (er_var_eval M A _ 2))rows (val i) hi) as at_i.
   destruct(line_read M classic hm source ir at_i)
     as (r & xs & f & member & arity & fits & cell & head & tests & earlier).
   assert(regs:Forall D xs).
   { eapply Forall_impl;[|exact fits]. intros z hz;exact(initial M D cut z _ hz (proj2_sig(sigma 3))). }
   assert(live:forall j,D(enter M xs ir j)).
   { apply live_enter;[exact regs|intros [|j];[apply(proj2_sig i)|apply(proj2_sig(sigma j))]]. }
   pose(ff:=exist D f (output_inside _ live _ f head)). exists ff;split;[apply beta_into;exact cell|].
   apply in_app_iff in member as [shared|[same|[]]].
   + apply(inference r _ live ff);[apply in_or_app;left;exact shared|exact tests| |exact head].
     intros p hp;destruct(earlier p hp) as [v [den seen]].
     pose(vv:=exist D v (output_inside _ live p v den));exists vv;split;[exact den|left;apply previous_into;exact seen].
   + subst r;eapply widen;[intros y prior;right;exact prior|]. apply replay,(proj2(natural_read _ ff)).
     exact(proj1(ground_denotes M hm (thm q7) _ f eq_refl)head).
 - destruct(er_term_total M A rho (code contradiction)) as [f den].
   pose(ff:=exist D f (output_inside _ (fun j=>proj2_sig(sigma j)) contradiction f den)).
   exists ff;split;[apply beta_into|
      apply(proj2(natural_read _ ff));exact(proj1(ground_denotes M hm contradiction rho f eq_refl)den)].
   exact(proj1(row_read M classic hm _ _ _ _ _ _ _ _ _
     (er_var_eval M A _ 0)(er_var_eval M A _ 1)(er_var_eval M A _ 2)den)last).
Qed.
End Local.

Theorem guarded_from_sound_cut (classic:h_classical)
 (local:forall M,er_model M -> forall b a,
   er_exponent M b a -> eas_domain M superexp_cut_template a ->
   exists (D:er_carrier M->Prop) (cut:semiring M D) (live:D b),
    let J:=segment M D (exist D b live) in forall c d last, ~refutation J c d last)
 two:Provable TEA (Cuts.on_cut two padded).
Proof.
 apply(ShortcutTuple.guarded classic 4 _ (delta false)(proj1(proj2(shape false)))).
 intros M hm b a power height;destruct(local M hm b a power height) as (D & cut & live & safe).
 exists D;split;[apply(initial M D cut)|]. split;[exact live|].
 intros rho fit old. pose(base:=exist D b live). pose(J:=segment M D base).
 pose(sigma:=(fun i=>exist D (rho(finite_slot i)) (fit _ (finite_slot_lt i))):er_valuation J).
 assert(inside:er_formula_denote J sigma (refutes false)).
 { apply(proj2(agreement M classic hm D cut base _ (bounded_refutes false)(proj2(proj2(shape false)))
    sigma (fun i=>rho(finite_slot i)) ltac:(intro;reflexivity))).
   exact(proj1(restrict_env M hm _ rho (proj1(proj2(shape false))))old). }
 exact(safe _ _ _ (local_replay M classic hm D cut base sigma inside)).
Qed.

Theorem accepted_padding : pi1_pred_sentenceb padded=true.
Proof.
 destruct(ShortcutTuple.syntax 4 _ (delta false)(proj1(proj2(shape false)))) as [wf sc].
 apply(ShortcutDenial.accepted 4 _ wf sc).
Qed.
Print Assumptions prefix_inside.
Print Assumptions local_replay.
Print Assumptions guarded_from_sound_cut.
Print Assumptions accepted_padding.
