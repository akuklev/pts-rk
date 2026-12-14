(** On the actual full and label wires a converted operator fires at the
    caller product's rank. The two substitutions share the same operand. *)
From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation PassMachine.
From ManuscriptPricedSubstitution Require Certificate Converted.

Section Hit.
Variables (n:nat)(G:telescope n)(A:expr n)(t:expr(S n))(c d:nat)(C:expr n)(D:expr(S n)).
Variable op:judgment G (abstraction A t)(product c d C D)(rank c d).

Lemma marker :
 Certificate.marks op = lam (tags c d)(Converted.body_wire(Certificate.marks op)).
Proof.
 destruct(Converted.invert _ _ _ _ _ op)as [a [b [B [body [e [line _]]]]]].
 destruct(product_fields n a b c d A C B D e)as [[[ea eb] _] _].
 subst a b;rewrite line;reflexivity.
Qed.

Variables (u:expr n)(arg:judgment G u C c).
Local Notation hit := (PassMachine.link (rank c d) (full(abstraction A t))
                       (Certificate.marks op)(full u)(Certificate.marks arg)).

Lemma fires :
 hit = contract_both (full t)(Converted.body_wire(Certificate.marks op))(full u)(Certificate.marks arg).
Proof.
 rewrite marker at 1;cbn [PassMachine.link full tags];rewrite Nat.eqb_refl;reflexivity.
Qed.

Theorem wires :
 PassMachine.data hit = full(single t u) /\
 PassMachine.marks hit = subst(Converted.body_wire(Certificate.marks op))(Certificate.marks arg).
Proof.
 rewrite fires.
 destruct(contracted n (full t)(Converted.body_wire(Certificate.marks op))(full u)(Certificate.marks arg))as [subject labels].
 split;[rewrite subject|exact labels].
 symmetry;unfold single,subst;rewrite full_sub;apply replace_ext;intro i;dependent elimination i;reflexivity.
Qed.
End Hit.
Print Assumptions marker.
Print Assumptions fires.
Print Assumptions wires.
