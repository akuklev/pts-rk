(** Bounds on symmetry padding at an externally fixed length. All the
    inequalities concluded here are deductions in the object arithmetic. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticNumeralDeductions
 ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticSuccessorDeductions ArithmeticExponentLaws.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPaddedHit Require Padding.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G(Le x y)).

Lemma spine G k t B (tag:le G(atom ESym)B)(base:le G(unary ERefl t)B):
 le G(Padding.proof k t)(Double.ceiling(Double.score B(numeral k))).
Proof.
 pose(floor:=fun j=>transitive _ _ _ _ (Double.operand G B(numeral j))
  (ArithmeticTermTowerBounds.increasing 2 G(Double.score B(numeral j)))).
 induction k;[exact(transitive _ _ _ _ base(floor 0))|].
 eapply right_equality;[apply symmetry,exponential,exponential,Double.step|].
 apply Double.join.
 - eapply transitive;[exact tag|]. eapply transitive;[exact(floor k)|].
   apply Double.mono,ArithmeticAdditionOrder.left_monotone,successor_right,reflexive.
 - eapply transitive;[exact IHk|].
   apply Double.mono,ArithmeticAdditionOrder.left_monotone,successor_right,reflexive.
Qed.

Lemma spine_width G k t B (tag:le G(atom ESym)B)(base:le G(unary ERefl t)B)
 (depth:le G(numeral k)B)(eight:le G(numeral 8)B):le G(Padding.proof k t)(it 7 B).
Proof.
 eapply transitive;[exact(spine G k t B tag base)|].
 apply Double.mono,ArithmeticTermTowerBounds.sum_bound.
 - exact(ArithmeticTermTowerBounds.increasing 3 G B).
 - apply (ArithmeticTermTowerBounds.product_bound G _ _ B);assumption.
Qed.

Lemma cells G B a b (a0:le G a B)(b0:le G b B):le G(pair_term a b)(it 48 B).
Proof.
 pose(s:=fun i=>match i with 0=>a|_=>b end).
 assert (hs:forall i,le G(s i)B) by (intros [|i];assumption).
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (pair_term(Var 0)(Var 1)) G s B hs)|].
 apply ArithmeticTermTowerBounds.height_monotone;cbv;lia.
Qed.
Lemma lists G B xs (empty:le G(atom GEmpty)B)(each:forall i,le G (nth i xs Zero) B):
 le G(codes xs)(it (48*length xs) B).
Proof.
 induction xs as [|x xs ih];[exact empty|].
 replace (48*length (x::xs)) with (48+48*length xs) by (cbn [length];lia).
 rewrite ArithmeticTermTowerBounds.iterate_add;apply cells.
 - eapply transitive;[exact(each 0)|apply ArithmeticTermTowerBounds.increasing].
 - apply ih;intro i;exact(each(S i)).
Qed.
Lemma fee G B xs (empty:le G(atom GEmpty)B)(each:forall i,le G (nth i xs Zero) B)
 (arity:length xs<=4):le G(SignedRows.price xs)(it 448 B).
Proof.
 apply (ArithmeticTermTowerBounds.monotone 256 G (codes xs) (it 192 B)).
 eapply transitive;[exact(lists G B xs empty each)|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Lemma total G k n t F (base:le G(SignedRows.price[n;t])F)
 (step:forall j,j<k->le G(SignedRows.price[n;Padding.proof j t;t;t])F):
 le G(Padding.price k n t)(Mul F(numeral(S k))).
Proof.
 induction k;[eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|exact base]|].
 eapply right_equality;[apply symmetry,arithmetic,multiplication_successor|].
 apply ArithmeticAdditionOrder.monotone;[apply IHk;intros;apply step;lia|apply step;lia].
Qed.
Theorem signed_width G k n t B (depth:le G(numeral k)B)(nn:le G n B)(tt:le G t B)
 (large:le G(numeral 32)B)(base:le G(unary ERefl t)B):
 le G(Padding.price k n t)(it 458 B).
Proof.
 assert(tags:forall tag,le G(atom tag)B).
 { intro tag;eapply transitive;[|exact large];apply ArithmeticNumeralDeductions.order;pose proof(tag_bound tag);lia. }
 pose(lift:=fun x (h:le G x B)=>transitive _ _ _ _ h(ArithmeticTermTowerBounds.increasing 7 G B)).
 assert(pr:forall j,j<k->le G(Padding.proof j t)(it 7 B)).
 { intros j bound;apply spine_width;[apply tags|exact base| |].
   - eapply transitive;[|exact depth];apply ArithmeticNumeralDeductions.order;lia.
   - eapply transitive;[|exact large];apply ArithmeticNumeralDeductions.order;lia. }
 eapply transitive with(t:=Mul(it 455 B)(numeral(S k))).
 - apply total.
   + apply (fee G(it 7 B));[apply lift,tags| |cbn;lia].
     intros [|[|i]];[apply lift,nn|apply lift,tt|destruct i;apply zero].
   + intros j bound;apply (fee G(it 7 B));[apply lift,tags| |cbn;lia].
     intros [|[|[|[|i]]]];[apply lift,nn|apply pr,bound|apply lift,tt|apply lift,tt|destruct i;apply zero].
 - apply (ArithmeticTermTowerBounds.product_bound G _ _ (it 455 B));[apply reflexive|].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact depth|].
   eapply transitive;[apply ArithmeticExponentLaws.lower|exact(ArithmeticTermTowerBounds.height_monotone 1 455 ltac:(lia) G B)].
Qed.
Print Assumptions spine_width.
Print Assumptions signed_width.
