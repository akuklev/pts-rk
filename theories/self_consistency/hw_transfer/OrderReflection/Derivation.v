(** Recover an open arithmetic deduction by proving the matrix on every
    consistent order diagram. No decision principle is needed in Rocq. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert TheoryHilbertContext TheoryPropositionalSeeds.
From EqualityPatterns Require Import Logic.
From OrderReflection Require Import FiniteRanks OrderRules Diagrams Matrix.
Import ListNotations.
Unset Implicit Arguments.
Local Abbreviation D := (theory_context_derives TEA).
Section Atoms.
Variables (G:list formula)(n:nat)(r:nat->nat->bool).
Hypotheses (obs:observed G n r)(tt:total n r)(tr:transitive n r).
Local Abbreviation v := (rank n r).
Lemma order_bit i j (hi:i<n)(hj:j<n) : (v i<=?v j)=r i j.
Proof.
 pose proof(represents n r tt tr i j hi hj)as ok.
 destruct(r i j)eqn:seen;[apply Nat.leb_le,ok;reflexivity|apply Nat.leb_gt].
 destruct(Nat.leb_spec0 (v i)(v j));[exfalso;apply ok in l;discriminate|lia].
Qed.
Lemma equality_atom i j (hi:i<n)(hj:j<n): D G(lit (v i=?v j)(Eq(Var i)(Var j))).
Proof.
 pose proof(obs i j hi hj) as ij;pose proof(obs j i hj hi)as ji.
 rewrite <-(order_bit i j hi hj) in ij;rewrite <-(order_bit j i hj hi) in ji.
 destruct(v i=?v j)eqn:same.
 - apply Nat.eqb_eq in same;rewrite same,Nat.leb_refl in ij,ji;exact(antisym _ _ _ ij ji).
 - cbn [lit];apply deny;[reflexivity|].
   destruct(v i<=?v j)eqn:leij.
   + assert(other:(v j<=?v i)=false) by (apply Nat.leb_gt;apply Nat.eqb_neq in same;apply Nat.leb_le in leij;lia).
     rewrite other in ji. apply (contra TEA _ (edge j i));[apply of_equal,Logic.sym,top;reflexivity|now apply push].
   + apply (contra TEA _ (edge i j));[apply of_equal,top;reflexivity|now apply push].
Qed.
Lemma signs p (sc:scope n p): D G(lit(eval v p)(code p)).
Proof.
 induction p as [i j|i j|p ih|p ih q iq];unfold scope in *;cbn [scoped code scoped_term] in sc.
 - apply andb_true_iff in sc as [l rj];apply equality_atom;now apply Nat.ltb_lt.
 - apply andb_true_iff in sc as [l rj];apply Nat.ltb_lt in l,rj.
   cbn [eval code];rewrite (order_bit i j l rj);now apply obs.
 - specialize(ih sc);cbn [eval code]. destruct(eval v p);cbn [negb lit] in *;[|exact ih].
   apply deny;[apply arithmetic_language|]. eapply contra;[apply push;exact ih|apply top,arithmetic_language].
 - apply andb_true_iff in sc as [sp sq];specialize(ih sp);specialize(iq sq).
   cbn [eval code]. destruct(eval v p),(eval v q);cbn [negb orb lit] in *.
   + apply theory_context_weaken;[apply arithmetic_language|exact iq].
   + apply deny;[cbn;rewrite !arithmetic_language;reflexivity|]. eapply contra;
     [eapply TC_mp;[apply top;cbn;rewrite !arithmetic_language;reflexivity|now apply push]|now apply push].
   + apply theory_context_weaken;[apply arithmetic_language|exact iq].
   + apply theory_context_deduction;[apply arithmetic_language|]. apply absurd;[apply arithmetic_language|].
     apply (contra TEA _ (code p));[apply top,arithmetic_language|now apply push].
Qed.
End Atoms.

Theorem proof_from_test n p (sc:scope n p)(yes:test n p=true):Provable TEA(code p).
Proof.
 apply theory_context_empty_provable,(enumerate(cells n));[apply arithmetic_language|].
 intros G r rows;pose proof(observed_all G n r rows)as obs.
 destruct(total_or G n r obs)as [tt|impossible];[|exact(absurd TEA _ _ (arithmetic_language p) impossible)].
 destruct(transitive_or G n r obs)as [tr|impossible];[|exact(absurd TEA _ _ (arithmetic_language p) impossible)].
 pose(v:=rank n r). assert(bound:forall i,i<n->v i<=n) by (intros;apply cap).
 pose proof(proj1(forallb_forall _ _)yes _ (@index_values n v bound))as value.
 change(eval (fun i=>nth i(map v(seq 0 n))0)p=true) in value.
 rewrite (@agreement n p sc _ v (@read_index n v)) in value.
 pose proof(signs G n r obs tt tr p sc)as row;change(D G(lit(eval v p)(code p)))in row.
 now rewrite value in row.
Qed.
Print Assumptions proof_from_test.
