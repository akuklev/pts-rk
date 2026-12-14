(** The numerical checker selects one occurrence of an earlier formula.
    Retain its five wire equalities while generalizing the selected proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Syntax Theories SyntaxCodec.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From ModelChoice Require Virtual.
From ClosedCut Require Laws.
From ClosedLine Require Wire Graph Manifest Symbolic.
From GenRule Require Rule.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Definition header i p :=
 Both(Eq(V 2)(N i))(Both(Eq(V 3)(N(Wire.body p)))
 (Both(Eq(V 4)(N(Wire.body(H.All p))))(Both(Eq(V 5)(N(Wire.code(Wire.reason i))))
 (Eq(V 6)(N(Wire.code(SyntaxCodec.enc_line(Wire.line(H.All p)i)))))))).

Fixpoint selected L I {n} (bank wires:nat->term n) d i
 (lines:Hilbert.proof_data Theories.axiom_tag) : formula n :=
 match lines with []=>falsity | l::ls=>
 disjunction (conjunction(fm wires(header i(Hilbert.claim l)))
       (Rule.valid L I bank d(H.All(Hilbert.claim l))))
       (selected L I bank wires d (S i) ls) end.

Lemma from_list L I {n} G (bank wires:nat->term n) d i lines
 (closed:derives G(Virtual.closed(Laws.extend L)))
 (prior:forall l, In l lines -> derives G(Rule.valid L I bank(S d)(Hilbert.claim l)))
 (hit:derives G(fm wires(Symbolic.listed i lines))) :
 derives G(selected L I bank wires d i lines).
Proof.
 revert G i prior closed hit. induction lines as [|l ls IH];intros;[exact hit|].
 eapply disjunction_elim;[exact hit| |].
 - apply disjunction_left,conjunction_intro;[apply here_rule|apply under].
   eapply implication_elim;[apply Rule.generalize;exact closed|apply prior;now left].
 - apply disjunction_right,IH;[intros;apply under,prior;now right|apply under;exact closed|apply here_rule].
Qed.

(** Replace the seven independent wire registers under their actual object
    quantifiers. The remaining registers belong to the numerical chart. *)
Fixpoint load {X} (base input:nat->X) i count :=
 match count with O=>base |S t=>load (set base i(input i)) input (S i) t end.
Lemma unchanged {X} (base input:nat->X) i count j (outside:j<i \/ i+count<=j):
 load base input i count j=base j.
Proof. revert i base outside;induction count;intros;[reflexivity|].
 cbn [load];rewrite IHcount by lia;unfold set;destruct(Nat.eqb_spec j i);[lia|reflexivity]. Qed.
Lemma loaded {X} (base input:nat->X) i count j (inside:i<=j<i+count):
 load base input i count j=input j.
Proof. revert i base inside;induction count;intros;[lia|].
 cbn [load];destruct(Nat.eq_dec j i)as[->|diff].
 - rewrite unchanged by lia;unfold set;now rewrite Nat.eqb_refl.
 - apply IHcount;lia.
Qed.
Lemma specialize_wires {n} G (v input:nat->term n) i count A (fresh:i+count<=9)
 (h:derives G(fm v(Symbolic.close_from i count A)))
 (bounds:forall j,i<=j<i+count -> derives G(less_equal(input j)(v 9))) :
 derives G(fm(load v input i count)A).
Proof. revert i v fresh h bounds;induction count as[|t IH];intros;[exact h|].
 apply IH;[lia| |].
 - apply (implication_elim _ _ _ _ (all_read G v i
     (Arr(Le(V i)(V 9))(Symbolic.close_from(S i)t A)) (input i) h)).
   change(derives G(less_equal(set v i(input i)i)(set v i(input i)9))).
   unfold set;rewrite Nat.eqb_refl;assert(E:(9=?i)=false)by(apply Nat.eqb_neq;lia).
   rewrite E;apply bounds;lia.
 - intros;unfold set;assert(E:(9=?i)=false)by(apply Nat.eqb_neq;lia).
   rewrite E;apply bounds;lia.
Qed.

Definition wires {n} bound (input:nat->term n) := load (names(fun _=>bound)) input 0 7.

Theorem from_manifest L I {n} G (bank input:nat->term n) d D slots lines bound
 (room:length lines<=slots)(fit:Manifest.fits D lines)
 (closed:derives G(Virtual.closed(Laws.extend L)))
 (prior:forall l, In l lines -> derives G(Rule.valid L I bank(S d)(Hilbert.claim l)))
 (bounds:forall j,j<7->derives G(less_equal(input j)(numeral bound)))
 (array:derives G(equal(input 0)(numeral(Manifest.pack D lines))))
 (count:derives G(equal(input 1)(numeral(length lines))))
 (manifest:derives G(fm(wires bound input)(Graph.manifest D slots))) :
 derives G(selected L I bank(wires bound input)d 0 lines).
Proof.
 pose proof(Symbolic.close_ground 0 7 (Symbolic.chart D slots lines) ltac:(lia)
   (fun v=>proj1(ModelPacking.Reflection.ground _ (Symbolic.chart_bounded D slots lines) v)
                (Symbolic.chart_true D slots lines v room fit)) (fun _=>bound) n G) as all.
 pose proof(specialize_wires G _ input 0 7 _ ltac:(lia) all (fun j h=>bounds j(proj2 h)))as chart.
 assert (sizes:derives G(fm(wires bound input)
    (Both(Eq(V 0)(N(Manifest.pack D lines)))(Eq(V 1)(N(length lines)))))).
 { apply conjunction_intro;cbn [fm tm];unfold wires;rewrite loaded by lia;assumption. }
 apply from_list;[exact closed|exact prior|].
 exact(implication_elim _ _ _ _ (conjunction_left _ _ _ _
   (implication_elim _ _ _ _ chart sizes)) manifest).
Qed.
Print Assumptions from_manifest.
