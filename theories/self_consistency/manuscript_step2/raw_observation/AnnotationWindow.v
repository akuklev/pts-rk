(** The replacement annotation costs one polynomial enlargement of the
    observer window. Reusing the old proof also preserves its structural cost. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticStructuralCallBounds ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFiniteSetActions ArithmeticBinaryConstructors ArithmeticClauseFormula.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ManuscriptArithmeticTerminal Require Import FreshTest SortObservation Observability.
From ManuscriptArithmeticTransport Require BoundedObservation ObservationReserve.
From ManuscriptRawObservation Require Annotation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition address k:=invoke Tree [k;k;k;k;k].
Definition window K U:=Add K (address (Add K U)).
Definition ceiling K U:=Add K (cap(Succ(window K U))).
Lemma window_ren K U f:rn f(window K U)=window(rn f K)(rn f U).
Proof. unfold window,address;cbn [rn];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma ceiling_ren K U f:rn f(ceiling K U)=ceiling(rn f K)(rn f U).
Proof. unfold ceiling,ArithmeticFiniteSetActions.capacity;cbn [rn];rewrite window_ren;reflexivity. Qed.
Lemma query G V H K U a E t u q d (T:derives G(observes V H a E t q d))
 (v:derives G(Le V K)) (s:derives G(Le u U)):derives G(Le (invoke Tree[a;E;u;q;d])(window K U)).
Proof.
 pose proof (transitive _ _ _ _ v (ArithmeticAdditionCancellation.extend_right G K U)) as low.
 assert (F:forall i,derives G(Le(nth i [a;E;t;q;d] Zero)(Add K U))) by
 (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ i T)|exact low]).
 assert (changed:derives G(Le u (Add K U))) by (eapply transitive;[exact s|apply ArithmeticDigitBounds.extend_left]).
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left]. unfold address,invoke;cbn [tuple_term].
 repeat first [assumption|apply reflexive|exact(F 0)|exact(F 1)|exact(F 3)|exact(F 4)|apply ArithmeticStructuralCallBounds.pair_monotone].
Qed.
Lemma transform G W R V H K U A B b d
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (idx:derives G(fact R (Succ W) Natural [nc 0;Zero]))
 (old:derives G(ObservationProgram.model V R (Succ W) H))
 (src:derives G(observes V H selected world (binary TLam A b) probe d))
 (r:derives G(Le R K))(w:derives G(Le W K))(v:derives G(Le V K))(size:derives G(Le (binary TLam B b) U)):
 derives G(BoundedObservation.within (ceiling K U) (binary TLam B b)).
Proof.
 pose (T:=window K U).
 assert (room:derives G(Le(invoke Tree[selected;world;binary TLam B b;probe;d]) T)) by
  (eapply query;[exact src|exact v|exact size]).
 assert (include:derives G(Le V T)) by (eapply transitive;[exact v|apply ArithmeticAdditionCancellation.extend_right]).
 eapply ex_elim;[exact(ObservationProgram.build_table G T R (Succ W))|].
 unfold shift_formula;rewrite BoundedObservation.within_ren,ceiling_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (renaming _ _ S raw) as oo;rewrite ArithmeticCheckerFacts.model_rename in oo.
 pose proof (renaming _ _ S idx) as num;rewrite fact_rename in num.
 pose proof (renaming _ _ S old) as sm;rewrite ArgumentSelection.model_rename in sm.
 pose proof (renaming _ _ S src) as obs;unfold observes in obs;rewrite fact_rename in obs;cbn [map] in obs;rewrite ArithmeticBinaryConstructors.binary_rename in obs.
 pose proof (renaming _ _ S room) as q;cbn [rename_formula] in q;rewrite ArithmeticCallSyntax.invoke_rename in q;cbn [map] in q;rewrite ArithmeticBinaryConstructors.binary_rename in q.
 match goal with |- derives (?P::?C) _ => pose proof (here C P) as child end.
 assert (same:sh T=window (sh K)(sh U)) by apply window_ren.
 eapply (BoundedObservation.witness _ (ceiling (sh K)(sh U)) _ (sh W)(sh R)(sh T)(Var 0)).
 - intros [|[|[|[|i]]]] l;try lia;cbn [nth];unfold ceiling;rewrite <-same.
   + eapply transitive;[exact (and_left _ _ _ child)|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[apply ObservationReserve.covers|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[apply under;exact(renaming _ _ S r)|apply ArithmeticAdditionCancellation.extend_right].
   + eapply transitive;[apply under;exact(renaming _ _ S w)|apply ArithmeticAdditionCancellation.extend_right].
 - apply and_intro;[apply under;exact oo|apply and_intro;[apply under;exact num|]].
   apply and_intro;[exact (and_right _ _ _ child)|]. eapply FreshTest.accept.
   eapply Annotation.change_annotation;[apply under;exact sm|exact(and_right _ _ _ child)|
   apply under;exact(renaming _ _ S include)|apply under;exact obs|apply under;exact q].
Qed.
Lemma from_model G K U W R V H A B b (w:derives G(Le W K))(r:derives G(Le R K))(v:derives G(Le V K))
 (size:derives G(Le(binary TLam B b) U)) (rows:derives G(supports W R V H (binary TLam A b))):
 derives G(BoundedObservation.within (ceiling K U)(binary TLam B b)).
Proof.
 pose proof (and_left _ _ _ rows) as raw;pose proof (and_right _ _ _ rows) as rest.
 pose proof (and_left _ _ _ rest) as num;pose proof (and_right _ _ _ rest) as o;
 pose proof (and_left _ _ _ o) as model.
 eapply ex_elim;[exact (and_right _ _ _ o)|].
 unfold shift_formula;rewrite BoundedObservation.within_ren,ceiling_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (renaming _ _ S raw) as src;rewrite ArithmeticCheckerFacts.model_rename in src.
 pose proof (renaming _ _ S model) as obs;rewrite ArgumentSelection.model_rename in obs.
 pose proof (renaming _ _ S num) as idx;rewrite fact_rename in idx.
 pose proof (renaming _ _ S size) as bnd;cbn [rename_formula] in bnd;rewrite ArithmeticBinaryConstructors.binary_rename in bnd.
 match goal with |- derives (?P::?C) _ => pose proof (and_right _ _ _ (here C P)) as d end.
 unfold shift_term in d;rewrite ArithmeticBinaryConstructors.binary_rename in d.
 eapply transform;[apply under;exact src|apply under;exact idx|apply under;exact obs|exact d|apply under;exact(renaming _ _ S r)|
 apply under;exact(renaming _ _ S w)|apply under;exact(renaming _ _ S v)|apply under;exact bnd].
Qed.
Theorem rebuild G K U A B b (old:derives G(BoundedObservation.within K (binary TLam A b)))
 (size:derives G(Le (binary TLam B b) U)):derives G(BoundedObservation.within (ceiling K U) (binary TLam B b)).
Proof.
 eapply BoundedObservation.open_bounds;[exact old|]. intros J f W R V H mv bound known.
 rewrite BoundedObservation.within_ren,ceiling_ren,ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in known.
 pose proof (mv _ size) as sz;cbn [rename_formula] in sz;rewrite ArithmeticBinaryConstructors.binary_rename in sz.
 exact (from_model _ _ _ _ _ _ _ _ _ _ (bound 3 ltac:(lia)) (bound 2 ltac:(lia)) (bound 1 ltac:(lia)) sz known).
Qed.
Print Assumptions rebuild.
