(** Internally relate the name atoms to the raw rank structure. The term
    V(z) is a uniform name for the subset counterexample needed by the test. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From UniformTarget Require Cut Partial.
From UniformEmpty Require Carrier.
From UniformLogic Require Branch.
From HierarchyTest Require Graphs Language Names.
Import ListNotations FirstOrder FunctionalSyntax Language.
Local Abbreviation tr env p := (read Carrier.cut env p).
Local Abbreviation lhs p := (conjunction_left _ _ _ _ p).
Local Abbreviation rhs p := (conjunction_right _ _ _ _ p).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).

Definition project p q := Names.by_value p (fun x=>Names.by_value q (fun y=>entry x (Names.top p) y (Names.top q))).
Local Definition guard yes p := if yes:bool then Names.at_base p else notp(Names.at_base p).
Local Definition field yes p := if yes:bool then Names.code p else Names.top p.
Lemma read_field {n} G (env:nat->term n) p f yes (d:derives G(tr env(guard yes p))):
 derives G(tr env(Names.by_value p f)) <-> derives G(tr env(f(field yes p))).
Proof.
 destruct yes;split;intro v.
 - exact(mp (lhs v) d).
 - apply conjunction_intro;apply implication_intro;[apply Branch.under;exact v|].
   apply source_ex_falso;exact(mp (Branch.here _ _) (Branch.under _ _ _ d)).
 - exact(mp (rhs v) d).
 - apply conjunction_intro;apply implication_intro;[|apply Branch.under;exact v].
   apply source_ex_falso;exact(mp (Branch.under _ _ _ d) (Branch.here _ _)).
Qed.
Lemma choose {n} G (env:nat->term n) p (A:formula n)
 (solve:forall yes,derives (tr env(guard yes p)::G) A):derives G A.
Proof. exact(Branch.cases G (tr env(Names.at_base p)) A (solve true)(solve false)). Qed.
Local Lemma projected {n} G (env:nat->term n) p q ip iq
 (P:derives G(tr env(guard ip p))) (Q:derives G(tr env(guard iq q))):
 derives G(tr env(project p q)) <-> derives G(tr env(entry(field ip p)(Names.top p)(field iq q)(Names.top q))).
Proof. unfold project;rewrite (read_field _ _ _ _ ip P), (read_field _ _ _ _ iq Q);reflexivity. Qed.
Local Lemma from_atom {n} G (env:nat->term n) p q ip iq
 (P:derives G(tr env(guard ip p))) (Q:derives G(tr env(guard iq q)))
 (d:derives G(tr env(Names.named_edge p q))) : derives G(tr env(project p q)).
Proof.
 apply (proj2 (projected _ _ _ _ _ _ P Q)). destruct iq.
 - eapply disjunction_elim;[exact(rhs d)| |].
   + apply source_ex_falso;exact(mp (Branch.here _ _) (Branch.under _ _ _ Q)).
   + eapply (proj1 (read_field _ env p (fun x=>entry x (Names.top p)(Names.code q)(Names.top q)) ip (Branch.under _ _ _ P)));apply Branch.here.
 - apply conjunction_intro;[exact(lhs(lhs d))|apply disjunction_left,equality_refl].
Qed.
Local Lemma to_atom {n} G (env:nat->term n) p q ip iq
 (P:derives G(tr env(guard ip p))) (Q:derives G(tr env(guard iq q)))
 (d:derives G(tr env(project p q))) : derives G(tr env(Names.named_edge p q)).
Proof.
 pose proof (proj1 (projected _ _ _ _ _ _ P Q) d) as edge.
 apply conjunction_intro;[eapply Graphs.full_edge;exact edge|].
 destruct iq;[apply disjunction_right;eapply (proj2 (read_field _ env p (fun x=>entry x (Names.top p)(Names.code q)(Names.top q)) ip P));exact edge|
 apply disjunction_left;exact Q].
Qed.
Theorem atomic_diagram {n} G (env:nat->term n) p q :
 derives G (iff (tr env(Names.named_edge p q)) (tr env(project p q))).
Proof.
 apply conjunction_intro;apply implication_intro;
 apply (choose _ env p);intro ip;apply (choose _ env q);intro iq.
 - eapply from_atom;[apply Branch.under;apply Branch.here|apply Branch.here|apply Branch.under,Branch.under,Branch.here].
 - eapply to_atom;[apply Branch.under;apply Branch.here|apply Branch.here|apply Branch.under,Branch.under,Branch.here].
Qed.
Theorem witness {n} G (env:nat->term n) a z (closure:derives G Cut.closure)
 (va:derives G(tr env(Names.valid a))) (vz:derives G(tr env(Names.valid z)))
 (edge:derives G(tr env(Names.named_edge z a))) :
 derives G(tr env(both (Names.valid(Names.application z))
     (both (Names.named_edge (Names.application z)(Names.application a))
           (notp(Names.named_edge (Names.application z)(Names.application z)))))).
Proof.
 apply conjunction_intro;[apply Names.constructor_total;assumption|].
 apply conjunction_intro.
 - apply conjunction_intro;[exact(lhs edge)|apply disjunction_left].
   apply Partial.nonzero;exact(rhs va).
 - apply implication_intro. eapply implication_elim;[apply Graphs.no_loop|eapply conjunction_left;apply Branch.here].
Qed.
Print Assumptions atomic_diagram.
Print Assumptions witness.
