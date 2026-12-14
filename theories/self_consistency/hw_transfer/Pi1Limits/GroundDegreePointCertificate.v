(** Direct six-rule certificates for every selector used by the finite
    observation. The size estimate includes the full stored classifiers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels OriginalEndpoint.
From ManuscriptElaborationCost Require Import TaggedPrice.
From ManuscriptPricedSubstitution Require Import Certificate Serialization WrittenSize.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From Pi1Limits Require Import FixedDegreeQuoteCap.
Import ListNotations CommonCodes Structural FiniteTables TaggedSyntax ScopedEvaluation OriginalEndpoint TaggedPrice Certificate.
Local Notation select := ActiveLabels.select.
Unset Implicit Arguments.

Fixpoint level k:=match k with 0=>0|S j=>ScopedEvaluation.rank 0(level j) end.
Fixpoint carrier k {n}:expr n:=match k with
 |0=>sort 1|S j=>product 0(level j)(sort 1)(carrier j) end.
Lemma level_bound k:level k<=1.
Proof. induction k;cbn [level];unfold rank;lia. Qed.
Lemma carrier_price k:forall n,span(@carrier k n)<=67*(S k).
Proof. induction k;intro n;cbn [carrier span];[lia|pose proof(IHk(S n));pose proof(level_bound k);lia]. Qed.
Lemma original_carrier k:forall n,forget(@carrier k n)=Structural.selector_type k.
Proof. induction k;intro n;cbn [carrier forget Structural.selector_type];congruence. Qed.

Record slot {n} (G:telescope n):= Slot {ix:Fin n; declared:lookup G ix=sort 1; assigned:grade G ix=0}.
Arguments ix {n G} _.
Arguments Slot {n} G ix declared assigned.
Arguments declared {n} G _.
Arguments assigned {n} G _.
Definition here {n} G:@slot (S n)(extend G(sort 1)0):=Slot (extend G(sort 1)0) fzero eq_refl eq_refl.
Definition there {n} (G:telescope n)(v:slot G):slot(extend G(sort 1)0).
Proof.
 refine(Slot (extend G(sort 1)0) (fsucc(ix v)) _ _).
 - change(ren fsucc(lookup G(ix v))=sort 1);now rewrite(declared _ v).
 - exact(assigned _ v).
Defined.

Definition variables {n G} (xs:list(@slot n G)):=map(fun v:slot G=>@Syntax.var nat n(ix v))xs.
Definition extend_slots {n G}(xs:list(@slot n G)):=map(there G)xs++[here G].
Lemma extended {n G}(xs:list(@slot n G)):
 variables(extend_slots xs)=map (@Syntax.shift nat n)(variables xs)++[V0].
Proof. unfold extend_slots,variables;rewrite map_app,!map_map;reflexivity. Qed.

Definition result {n} (G:telescope n) k (t:Term nat n) :=
 {s:expr n & {p:judgment G s (carrier k)(level k) |
 forget s=t /\ span s<=70*S k /\ mass p<=256*(S k)^2 /\ FixedDegreeQuoteCap.degree(select p)<=1}}.
Lemma move_variable n (G:telescope n) i A a (ha:lookup G i=A)(hg:grade G i=a):
 {p:judgment G(variable i)A a | mass p=1 /\ FixedDegreeQuoteCap.degree(select p)=0}.
Proof. destruct ha,hg;exists(ax_var G i);split;reflexivity. Defined.
Definition pick {n}(G:telescope n)i (xs:list(slot G)):
 result G 0(nth i(variables xs)(lift_closed Bottom)).
Proof.
 revert i;induction xs as [|v xs ih];intros [|i];cbn [variables map nth].
 1,2: exists(product 0 0 (sort 0)(variable fzero)),(ax_product G 0 0 _ _);repeat split;try reflexivity;vm_compute;lia.
 - destruct(move_variable _ G (ix v) _ _ (declared _ v)(assigned _ v))as [p [size cap]].
   exists(variable(ix v)),p;split;[reflexivity|];split;[cbn;lia|];change(mass p<=256 /\ FixedDegreeQuoteCap.degree(select p)<=1);lia.
 - apply ih.
Defined.
Definition build k:forall n (G:telescope n)i (xs:list(slot G)),
 result G k(FiniteTables.projection k i(variables xs)).
Proof.
 induction k;intros n G i xs;[apply pick|].
 destruct(IHk _ (extend G(sort 1)0) i (extend_slots xs))as [s [p [eq [ss [ps cap]]]]].
 exists(abstraction(sort 1)s),(intro_abs G 0(level k)(sort 1)s(carrier k)p).
 split;[cbn [forget projection];now rewrite eq,extended|].
 pose proof(level_bound k);pose proof(carrier_price k(S n))as cs.
 change(mass p<=256*(S k)^2)in ps;change(span s<=70*S k)in ss.
 cbn [span mass FixedDegreeQuoteCap.degree select];repeat split;try nia.
 eapply Nat.le_trans with(m:=66+137*S k+256*(S k)^2);[lia|].
 generalize(S k);intro z;cbn [Nat.pow];nia.
 change(Nat.max (level(S k))(FixedDegreeQuoteCap.degree(select p))<=1);apply Nat.max_lub;[apply level_bound|assumption].
Defined.
Theorem point_key q i:
 {s:expr 0 & {p:judgment empty s(carrier q)(level q)|
  forget s=FiniteTables.point q i /\ forget(@carrier q 0)=Structural.selector_type q /\
  FixedDegreeQuoteCap.degree(select p)<=1 /\ mass p<=256*(S q)^2 /\
  ArithmeticTreeCodes.encode(written p)<WrittenSize.limit 0 (256*(S q)^2)}}.
Proof.
 destruct(build q _ empty i [])as [s [p [e [size [bill rank]]]]].
 exists s,p;repeat split;try assumption;[apply original_carrier|apply WrittenSize.key_size,bill].
Defined.
Print Assumptions point_key.
