(** Simultaneously substitute typed ports into a fixed original PTS term.
    A port in function position can create a redex: reflection of its type
    rank in the template pays its application label. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Morphisms RedexRanks.
From Interpretation_of_R Require Import DirectRKernel.
From Pi1Limits Require Import GroundDegree GroundDegreeContext GroundDegreeNormal GroundDegreeMarks.
Import DirectRKernel.Core.
Unset Implicit Arguments.

Lemma rename_live {n} (t:Term nat n) : forall m G D (f:Fin n->Fin m) T d,
 @wf nat RankSorts n G -> @wf nat RankSorts m D -> TypedRen G D f ->
 Typed G t T -> live G t d -> live D (rename f t) d.
Proof.
 induction t as [n i|n A l B r|n i|n A l b r|n p l u r];
   intros m G D f T d wG wD move typed paid;cbn [rename live] in *;try exact I.
 - destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   split; [exact(move_ranks G D f _ T d wG wD move typed (proj1 paid))|].
   eapply r; [exact (wf_cons _ wG dom)|eapply wf_cons;[exact wD|exact(typing_rename G D f _ _ move dom)]|
     eapply typed_ren_lift;exact move|exact body|exact (proj2 paid)].
 - destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
   destruct paid as [head [left right]]. split;[eapply move_ranks;eassumption|].
   split;[eapply l|eapply r];eassumption.
Qed.

Lemma substitute_live {n} (t:Term nat n) : forall m G D (s:Fin n->Term nat m) T d,
 @wf nat RankSorts n G -> @wf nat RankSorts m D -> TypedSub G D s ->
 Typed G t T -> live G t d -> (forall i,live D (s i) d) -> live D (replace s t) d.
Proof.
 induction t as [n i|n A l B r|n i|n A l b r|n p l u r];
   intros m G D s T d wG wD move typed paid ports;cbn [replace live] in *;try exact I.
 - exact (ports i).
 - destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   assert (ext:@wf nat RankSorts _ (D & replace s A)).
   { eapply wf_cons;[exact wD|exact(typing_replace _ _ _ dom _ _ _ move)]. }
   split.
   + intros q hq;apply (proj1 paid q). eapply type_rank_replace_reflect; [exact wG|exact wD|exact move|exact typed|exact hq].
   + eapply r;[exact (wf_cons _ wG dom)|exact ext|apply typed_sub_lift,move|exact body|exact (proj2 paid)|].
     intro i;dependent elimination i as [fzero|fsucc i];[exact I|].
     apply (rename_live (s i) _ D _ fsucc (replace s (G !! i)) d wD ext (typed_ren_shift D _) (move i) (ports i)).
 - destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
   destruct paid as [head [left right]]. split.
   + intros q hq;apply (head q);eapply type_rank_replace_reflect;[exact wG|exact wD|exact move|exact fn|exact hq].
   + split;[eapply l|eapply r];eassumption.
Qed.

Theorem instantiate {n m} G D (s:Fin n->Term nat m) t T d width
 (source:@wf nat RankSorts n G)(target:@wf nat RankSorts m D)(ports:TypedSub G D s)
 (typed:Typed G t T)(active:live G t d)(paid:forall i,live D (s i) d)
 (positive:1<=width)(size:forall i,nodes(s i)<=width):
 Typed D (replace s t)(replace s T) /\ nodes(replace s t)<=nodes t*width /\
 exists labels,GroundDegreeMarks.labels D (replace s t) labels /\ lambda_max labels<=d.
Proof.
 pose proof(typing_replace _ _ _ typed _ _ _ ports) as result.
 split;[exact result|]. split;[apply nodes_replace;assumption|].
 destruct(mark_original _ _ _ target result)as [labels identified].
 exists labels;split;[exact identified|eapply label_bound;[exact identified|eapply substitute_live;eassumption]].
Qed.
Print Assumptions substitute_live.
Print Assumptions instantiate.
