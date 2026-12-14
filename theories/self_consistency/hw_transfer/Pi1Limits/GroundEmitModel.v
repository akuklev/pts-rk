(** The internal factor certificate is shared by all visits to the same
    divisor. Above the dividend the quotient/remainder pair is (0,b).
    The readback quantifies over the actual model interval at every binder. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From FiniteReflection Require Reading.
From Pi1Limits Require Import GroundEmitLedgerEA FiniteCostPackRows.
From Pi1Limits Require FirstOrderModel FiniteCostPackLookup GroundEmitTape.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.
Module P := GroundEmitTape.
Module V := FirstOrderModel.
Module R := FiniteCostPackLookup.

Section Internal.
Context {M:ea_rel_structure} (classic:h_classical) (hm:er_model M).
Add Ring reading_ring : (semiring classic hm).
Local Abbreviation E := (@expr M).
Local Abbreviation next := (@unary M 0%nat).
Local Abbreviation val := (@V.term_at (R.arithmetic (M:=M))).

Definition stored (bits b f q r:E) :=
 (f<=b /\ member (key f q r) bits) \/ (~f<=b /\ q==0 /\ r==b).
Definition covered (bits b:E) := forall f q r, 1<=f -> q<=b -> r<=b ->
 (stored bits b f q r <-> GroundEmitDivisionEA.exact b f q r).

Theorem produce (b:E) : exists bits,bits<=power(next(key b b b)) /\ covered bits b.
Proof.
 destruct(batch classic hm b b) as [bits [size [rows _]]]. exists bits;split;[exact size|].
 intros f q r positive qs rs. destruct(le_total classic hm f b)as [inside|wide].
 - unfold stored;rewrite(rows _ _ _ inside qs rs);tauto.
 - destruct(discrete classic hm _ _ wide) as [eqn|strict].
   + assert (fb:f<=b) by (apply eqle;try assumption;symmetry;exact eqn).
     unfold stored;rewrite(rows _ _ _ fb qs rs);tauto.
   + assert (outside:~f<=b) by (intro lo;apply(succ_not classic hm b);
        exact(trans classic hm _ _ _ strict lo)).
     assert (literal:GroundEmitDivisionEA.exact b f 0 b) by (split;[ring|exact strict]).
     split.
     * intros [[lo _]|[_ [zero same_r]]];[contradiction|].
       unfold GroundEmitDivisionEA.exact;setoid_rewrite zero;setoid_rewrite same_r;exact literal.
     * intro valid;right;split;[exact outside|].
       exact(GroundEmitDivisionEA.unique classic hm b f q r 0 b valid literal).
Qed.

Lemma positive_read bits b f (valid:covered bits b) (positive:1<=f):
 (exists q,q<=b /\ stored bits b f q 0) <-> divides f b.
Proof.
 split.
 - intros [q [qs row]]. apply (valid _ _ _ positive qs (zero_le classic hm b)) in row.
   destruct row as [eqn _]. exists q;setoid_rewrite eqn;ring.
 - intro hit. apply (proj2(bounded_div classic hm f b positive)) in hit as [q [qs eqn]].
   exists q;split;[exact qs|apply (valid _ _ _ positive qs (zero_le classic hm b))].
   split;[setoid_rewrite eqn;ring|exact positive].
Qed.

Fixpoint run (bits top c b word:E) p : Prop :=
 match p with
 | P.factor id => exists q,q<=b /\ stored bits b (factor c(address(number id)word)) q 0
 | P.bottom => False
 | P.arr l r => run bits top c b word l -> run bits top c b word r
 | P.both l r => run bits top c b word l /\ run bits top c b word r
 | P.all l => forall i,i<=top -> run bits top c b (i+word*next top) l
 end.

Theorem readback bits p : forall n (rho:Fin n->E) top c b word,
 covered bits (val rho b) ->
 (run bits (val rho top) (val rho c) (val rho b) (val rho word) p <->
 V.formula_at (R.arithmetic (M:=M)) rho (P.source top c b word p)).
Proof.
 induction p as [id| |l ih r jh|l ih r jh|l ih];intros n rho top c b word ok.
 - cbn [P.source run];rewrite R.literal by assumption;rewrite R.numeral_value.
   apply positive_read;[exact ok|apply factor_pos;assumption].
 - reflexivity.
 - cbn [P.source run V.formula_at]. now rewrite (ih n rho top c b word ok),(jh n rho top c b word ok).
 - cbn [P.source run V.formula_at]. now rewrite (ih n rho top c b word ok),(jh n rho top c b word ok).
 - cbn [run P.source V.formula_at]. apply V.all_ext;intro i.
   specialize(ih (S n) (V.extend (R.arithmetic (M:=M)) rho i)
     (Reading.raise top)(Reading.raise c)(Reading.raise b)
     (Reading.push (Reading.raise top)(FirstOrder.variable fzero)(Reading.raise word))).
   unfold Reading.raise,Reading.push in *;cbn [V.term_at] in ih.
   rewrite !V.term_ren in ih. cbn [V.term_at];rewrite V.term_ren.
   specialize(ih ok);split;intros all fit;apply ih,all,fit.
Qed.
End Internal.
Print Assumptions produce.
Print Assumptions readback.
