(** A single height for the common receiver, including changed operands and
    converted operators. Its argument contains only the three input widths. *)
From Stdlib Require Import Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptHitGeneration Require Tables.
From ManuscriptHitReturn Require Price.
From ManuscriptHitCommon Require Receiver.
From ManuscriptHitDeletion Require Principal.
From ManuscriptHitFamilies Require Bank.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition width (e:env):=it 8385 (Tables.seed e).
Definition stage(e:env):=it 1026(Tables.width e).
Lemma width_ren e f:rename_term f(width e)=width(mapped(rename_term f)e).
Proof. unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma lift k j G a b (p:le G a(it j b)):le G(it k a)(it(k+j)b).
Proof. rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone,p. Qed.
Lemma more k j G a b (kj:k<=j)(p:le G a(it k b)):le G a(it j b).
Proof. exact(transitive _ _ _ _ p(ArithmeticTermTowerBounds.height_monotone _ _ kj _ _)). Qed.
Lemma plus k G a b z (p:le G a(it k z))(q:le G b(it k z)):le G(Add a b)(it(2+k)z).
Proof. rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.sum_bound;assumption. Qed.
Lemma triple G z:le G(Add(Add z z)z)(it 4 z).
Proof.
 apply(plus 2);[apply(plus 0);apply reflexive|apply ArithmeticTermTowerBounds.increasing].
Qed.
Lemma principal G z:le G(Principal.mid z z z)(it 417 z).
Proof.
 change(le G(it 256(Add(Add(it 153(Add(Add z z)z))z)z))(it 417 z)).
 apply(lift 256 161);apply(plus 159);[|apply ArithmeticTermTowerBounds.increasing].
 apply(plus 157);[apply(lift 153 4),triple|apply ArithmeticTermTowerBounds.increasing].
Qed.
Lemma deletion G z:le G(Price.width z z z)(it 6693 z).
Proof.
 unfold Price.width,Price.finish,Price.stage,Workspace.price,Bank.width.
 apply(lift 256 6437);apply(lift 4226 2211);unfold Price.donor.
 apply(plus 2209);[apply(more 4);[lia|apply triple]|apply(lift 1792 417),principal].
Qed.
Lemma stage_fee G e:le G(stage e)(it 1692(Tables.seed e)).
Proof. unfold stage,Tables.width,Workspace.price,Tables.stage,Tables.raw_width.
 apply(lift 1026 666),(lift 256 410),(lift 36 374);apply reflexive.
Qed.
Theorem contract G e:le G(Price.width(stage e)(stage e)(stage e))(width e).
Proof. eapply transitive;[apply deletion|];apply(lift 6693 1692),stage_fee. Qed.
Lemma subject G e:le G(it 2754(Tables.width e))(width e).
Proof. apply(more 3420 8385);[apply Nat.leb_le;reflexivity|]. apply(lift 2754 666);unfold Tables.width,Workspace.price,Tables.stage,Tables.raw_width.
 apply(lift 256 410),(lift 36 374);apply reflexive. Qed.
Lemma subject_raw G e:le G(it 2112(Tables.width e))(width e).
Proof. eapply transitive;[|apply subject];apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Print Assumptions contract.
Print Assumptions subject.

Lemma tables G e:le G(Supply.price(width e))(it 8393(Tables.seed e)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Supply.price(Var 0)) G(fun _=>width e)(width e)(fun _=>reflexive _ _))as bill.
 eapply transitive;[exact bill|];unfold width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone.
 assert(h:ArithmeticTermTowerBounds.height(Supply.price(Var 0))<=8)by(vm_compute;lia).
 change(ArithmeticTermTowerBounds.height(Supply.price(Var 0))+8385<=8+8385);lia.
Qed.
Lemma input_widths G e b (v:le G(e 0)b)(w:le G(e 2)b)(l:le G(e 4)b):
 le G(Tables.seed e)(it 4 b).
Proof. apply(plus 2);[apply ArithmeticTermTowerBounds.sum_bound;assumption|
 eapply transitive;[exact l|apply ArithmeticTermTowerBounds.increasing]]. Qed.
Theorem at_digit G e v (six:le G(e 0)(it 1824 v))(raw:le G(e 2)(it 1824 v))(labels:le G(e 4)(it 1824 v)):
 le G(Supply.price(width e))(it 10221 v).
Proof.
 pose(seed:=input_widths _ _ _ six raw labels).
 eapply transitive;[apply tables|];apply(lift 8393 1828).
 rewrite (ArithmeticTermTowerBounds.iterate_add 4 1824);exact seed.
Qed.
Print Assumptions at_digit.
