(** Evaluate the literal Hw graphs on arbitrary finite carrier elements.
    In the unary power case only the first input is inspected. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories HSetoidSemantics HSetoidFacts
 HSetoidScopedSemantics HFullNatGraphs HNativeFullNatSyntax.
From AppendixA Require FiniteModel.
From Pi1Stages Require Names.
From FiniteArithmetic Require Atoms GraphTable Addition.
From Pi1Limits Require ReverseFiniteNames ReverseFiniteLayers ReverseSeedLayers ReverseSeedTable.
Import ListNotations.
Unset Implicit Arguments.

Section Level.
Variable k:nat.
Local Abbreviation M := (FiniteModel.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation slot := (GraphTable.slot k).

Definition ordinal_index (a:FiniteModel.element k) :=
 find (fun i => FiniteModel.val k a =? AppendixA.FiniteCodes.ordinal i) (seq 0 (S k)).

Lemma index_exact a i : ordinal_index a = Some i <-> name a i.
Proof.
 unfold ordinal_index. set(test:=fun j => FiniteModel.val k a =? AppendixA.FiniteCodes.ordinal j).
 split.
 - intro found. apply find_some in found as [_ yes]. exact(proj1(Nat.eqb_eq _ _)yes).
 - intro ni. destruct(find test (seq 0 (S k)))as[j|]eqn:found.
   + apply find_some in found as [_ yes]. apply Nat.eqb_eq in yes.
     now rewrite (ReverseSeedTable.index k a j i yes ni).
   + pose proof(find_none _ _ found i)as missing.
     assert(inside:In i (seq 0 (S k)))by(apply in_seq;pose proof(ReverseFiniteNames.fits k a i ni);lia).
     specialize(missing inside). unfold test in missing. rewrite ni,Nat.eqb_refl in missing. discriminate.
Qed.

Definition row o (a b c:FiniteModel.element k) :=
 hs_template_denote M (GraphTable.args o a b c) (GraphTable.template o).
Definition right_input (o:GraphTable.op) (a b:FiniteModel.element k) :=
 match o with GraphTable.power=>a | _=>b end.

Lemma named_row o x y a b c (left:name a x)(right:name (right_input o a b) y):
 row o a b c <-> name c (GraphTable.value o x y).
Proof.
 destruct o.
 - exact(ReverseSeedLayers.add k x y a b c left right).
 - exact(ReverseSeedLayers.product k x y a b c left right).
 - exact(ReverseSeedLayers.power k x a c left).
Qed.

Lemma input_names o a b c (hit:row o a b c) :
 exists x y, name a x /\ name (right_input o a b) y.
Proof.
 assert(naturals:hss_nat M a /\ hss_nat M (right_input o a b)).
 { destruct o;unfold row,GraphTable.args,GraphTable.template in hit.
   - rewrite hns_add_exact_syntax in hit. unfold hs_template_denote in hit.
     apply (proj1(Addition.layer k _ _ (hns_add_stage_scoped 4))) in hit.
     exact(conj (proj1 hit) (proj1(proj2 hit))).
   - rewrite hns_mul_exact_syntax in hit. apply (proj1(ReverseFiniteLayers.product k 4 a b c)) in hit.
     exact(conj (proj1 hit) (proj1(proj2 hit))).
   - rewrite hns_exp_exact_syntax in hit. apply (proj1(ReverseFiniteLayers.power k 4 a c)) in hit.
     exact(conj (proj1 hit) (proj1 hit)). }
 destruct naturals as [nl nr]. destruct(Names.named k _ nl)as[x nx].
 destruct(Names.named k _ nr)as[y ny]. now exists x,y.
Qed.

(** A failed ordinal lookup or an output beyond rank k gives None. *)
Definition compute o a b :=
 match ordinal_index a, ordinal_index (right_input o a b) with
 | Some x, Some y =>
   let z:=GraphTable.value o x y in if z <=? k then Some(slot z) else None
 | _,_ => None
 end.

Theorem compute_exact o a b c : compute o a b = Some c <-> row o a b c.
Proof.
 split.
 - unfold compute. destruct(ordinal_index a)as[x|]eqn:l;[|discriminate].
   destruct(ordinal_index(right_input o a b))as[y|]eqn:r;[|discriminate].
   destruct(GraphTable.value o x y <=? k)eqn:fits;[|discriminate].
   intro out;inversion out;subst c. apply index_exact in l,r.
   apply(proj2(named_row o x y a b _ l r)),GraphTable.named,Nat.leb_le,fits.
 - intro hit. destruct(input_names o a b c hit) as (x & y & left & right).
   pose proof(proj1(named_row o x y a b c left right)hit)as output.
   pose proof(ReverseFiniteNames.fits k c _ output)as fits.
   unfold compute. rewrite (proj2(index_exact _ _)left), (proj2(index_exact _ _)right).
   rewrite (proj2(Nat.leb_le _ _)fits). f_equal.
   exact(ReverseSeedTable.same k _ _ _ (GraphTable.named k _ fits) output).
Qed.

Theorem output_exists o x y a b (left:name a x)(right:name (right_input o a b) y):
 (exists c,row o a b c) <-> GraphTable.value o x y <= k.
Proof.
 split.
 - intros [c hit]. exact(ReverseFiniteNames.fits k c _ (proj1(named_row o x y a b c left right)hit)).
 - intro fits. exists(slot(GraphTable.value o x y)).
   exact(proj2(named_row o x y a b _ left right)(GraphTable.named k _ fits)).
Qed.
End Level.
Print Assumptions compute_exact.
Print Assumptions output_exists.
