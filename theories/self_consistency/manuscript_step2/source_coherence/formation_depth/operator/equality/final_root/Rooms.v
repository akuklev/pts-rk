(** Interface for recursive calls that retain the global ceiling. Every
    ordinary register fits the receiver width. The three exceptional fields
    are the raw, six and label table codes, including fresh allocations. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptFinalRoot Require Ceiling.
From ManuscriptWholePair Require Schema.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedEnvironmentBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Lemma moved z R H K f:rename_term f(Ceiling.limit z R H K)=Ceiling.limit(rename_term f z)(rename_term f R)(rename_term f H)(rename_term f K).
Proof. reflexivity. Qed.
Lemma fresh G z R H K w table (width:le G w z)(allocation:le G table(cap w)):le G table(Ceiling.limit z R H K).
Proof.
 exact(transitive _ _ _ _ allocation(transitive _ _ _ _ (ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ width)
   (fst(fst(fst(fst(Ceiling.room G z R H K))))))).
Qed.
Theorem child_fit G e v z R H K (covers:le G(Ceiling.limit z R H K)(e 0))
 (visible:forall i,i<23->~In i[16;18;20]->le G(v i)z)
 (raw:le G(v 16)(Ceiling.limit z R H K))(six:le G(v 18)(Ceiling.limit z R H K))(labels:le G(v 20)(Ceiling.limit z R H K)):
 Schema.fit G e v.
Proof.
 pose(digit:=snd(fst(fst(fst(Ceiling.room G z R H K))))).
 intros i bound. eapply transitive;[|exact covers].
 destruct(Nat.eq_dec i 16)as [->|a];[exact raw|].
 destruct(Nat.eq_dec i 18)as [->|b];[exact six|].
 destruct(Nat.eq_dec i 20)as [->|c];[exact labels|].
 apply(transitive _ _ _ _ (visible i bound ltac:(cbn;intuition))digit).
Qed.
Print Assumptions child_fit.
