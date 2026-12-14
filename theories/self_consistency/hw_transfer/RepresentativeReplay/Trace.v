(** The last line determines which axioms must be realized, and at which
    representative frames. Formula IDs and line references use the shared
    checker's original expansion. *)
From Stdlib Require Import List Bool.
From Hw Require Hilbert Theories.
From ProofLines Require FormulaTable Replay PinnedReplay.
From RepresentativeReplay Require Import Frame.
Import ListNotations.
Module P := Hw.Hilbert.
Definition demand := site -> Prop.
Definition missing : demand := fun _ => False.
Definition bill {tag} (prev:list demand) (l:P.line tag) : demand :=
 match P.reason l with
 | P.Ax _ => fun s => proves s (P.claim l)
 | P.MP i j => fun s => nth i prev missing s /\ nth j prev missing s
 | P.Gen i => fun s => nth i prev missing (descend s)
 end.
Definition append {tag} xs (l:P.line tag) := xs ++ [bill xs l].
Definition needed {tag} (lines:P.proof_data tag) :=
 nth (length lines-1) (fold_left append lines []) missing.
Definition supplies p (a:demand) := forall s, a s -> proves s p.
Lemma lookup ps xs i p (known:Forall2 supplies ps xs) :
 nth_error ps i=Some p -> supplies p (nth i xs missing).
Proof. revert i;induction known;intros [|i] hit;cbn in *;try discriminate;
 [inversion hit;now subst|now apply IHknown]. Qed.
Lemma line {tag} (af:tag->option H.formula) ps xs (l:P.line tag)
 (known:Forall2 supplies ps xs) (ok:P.check_line af ps l=true) : supplies (P.claim l) (bill xs l).
Proof.
 destruct l as [c [a|i j|i]];cbn [P.check_line P.claim P.reason] in ok.
 - intros s h;exact h.
 - destruct (nth_error ps i) as [f|] eqn:ei;try discriminate. destruct f;try discriminate.
   destruct (nth_error ps j) as [p|] eqn:ej;try discriminate. apply andb_true_iff in ok as [hp hq].
   apply H.formula_eqb_eq in hp,hq;subst p c. intros s [fi ar].
   exact(mp s _ _ (lookup _ _ i _ known ei s fi) (lookup _ _ j _ known ej s ar)).
 - destruct (nth_error ps i) as [p|] eqn:ei;try discriminate.
   apply H.formula_eqb_eq in ok;subst c. intros s h;exact(gen s p (lookup _ _ i _ known ei _ h)).
Qed.
Lemma history {tag} (af:tag->option H.formula) (cert:P.proof_data tag) ps xs :
 Forall2 supplies ps xs -> P.check_lines af ps cert=true ->
 Forall2 supplies (ps++map P.claim cert) (fold_left append cert xs).
Proof.
 revert ps xs;induction cert as [|l ls ih];intros ps xs known ok;[now rewrite app_nil_r|].
 cbn [P.check_lines] in ok;apply andb_true_iff in ok as [head tail]. cbn [map fold_left].
 replace (ps++P.claim l::map P.claim ls) with ((ps++[P.claim l])++map P.claim ls) by now rewrite <-app_assoc.
 apply ih;[|exact tail]. apply Forall2_app;[exact known|constructor;[exact(line af _ _ l known head)|constructor]].
Qed.
Theorem checked {tag} (af:tag->option H.formula) cert p (ok:P.check af cert p=true) :
 supplies p (needed cert).
Proof.
 unfold P.check in ok;apply andb_true_iff in ok as [budget last]. unfold P.last_claim in last.
 destruct(nth_error (map P.claim cert)(length cert-1))as [q|]eqn:root;try discriminate.
 apply H.formula_eqb_eq in last;subst q.
 exact(lookup _ _ _ _ (history af cert [] [] (Forall2_nil _) budget) root).
Qed.
Theorem pinned T prefix root extra lines p s
 (target:PinnedReplay.target_value T prefix root=Some p)
 (ok:PinnedReplay.verify_for T prefix root extra lines=true)
 (leaves:forall base db, FormulaTable.build T prefix=Some base ->
   FormulaTable.build_from T base extra=Some db -> needed (map (Replay.expand_line db) lines) s) :
 proves s p.
Proof.
 destruct(PinnedReplay.pinned_agreement _ _ _ _ _ _ target ok) as (base & db & pre & post & accepted).
 exact(checked (Theories.axiom_formula T) _ _ accepted s (leaves base db pre post)).
Qed.
Print Assumptions checked.
Print Assumptions pinned.
