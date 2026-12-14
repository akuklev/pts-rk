(** Cost of reusing an open proof in the original five-constructor syntax.
    Rank is paid once for the finitely many local templates. The size of an
    unshared expansion is exponential in the height of template composition. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds SortBounds AutomaticBound Morphisms.
From Interpretation_of_R Require Import DirectRKernel.
From Pi1Limits Require Import GroundDegreeSearch GroundDegreeNormal GroundDegreeMarks GroundProofTemplate.
Import DirectRKernel.Core RankEstimate.
Unset Implicit Arguments.

Fixpoint context_max (measure:forall n, Term nat n->nat) {n} (G:Ctx nat n) :=
 match G with ε => 0 | D & A => Nat.max (context_max measure D) (measure _ A) end.
Lemma ctx_literals {n} (G:Ctx nat n) d : context_max (@maxRankLiteral) G<=d -> ContextLiterals G d.
Proof. induction G;cbn [context_max ContextLiterals];intros;[exact I|split;[apply IHG|];lia]. Qed.
Lemma ctx_nodes {n} (G:Ctx nat n) d : context_max (@nodes) G<=d -> ContextNodes G d.
Proof. induction G;cbn [context_max ContextNodes];intros;[exact I|split;[apply IHG|];lia]. Qed.
Definition stamp {n} (G:Ctx nat n)(t:Term nat n) :=
 S(Nat.max (context_max (@maxRankLiteral) G)(maxRankLiteral t)+Nat.max(context_max (@nodes) G)(nodes t)).
Lemma stamped {n} (G:Ctx nat n) t T d : @wf nat RankSorts n G -> Typed G t T -> stamp G t<=d -> live G t d.
Proof.
 intros wfG typ cap;apply inside_live.
 eapply GroundDegreeContext.relax;[exact cap|]. unfold stamp;apply(fixed_interior _ _ G T _ _ wfG);
   eauto using ctx_literals,ctx_nodes,Nat.le_max_l,Nat.le_max_r.
Qed.

(** The object term is an index. A leaf may be a large input whose marks
    have already been paid. Each graft is a genuine simultaneous substitution
    under the declared dependent telescope. *)
Inductive assembly {n} (D:Ctx nat n) (degree template_size leaf_size:nat) :
  nat -> Term nat n -> Term nat n -> Prop :=
 | port t T : Typed D t T -> live D t degree -> nodes t<=leaf_size -> assembly D degree template_size leaf_size 0 t T
 | graft {k} (G:Ctx nat k) t T (s:Fin k->Term nat n) h :
   @wf nat RankSorts k G -> Typed G t T -> stamp G t<=degree -> nodes t<=template_size ->
   (forall i,assembly D degree template_size leaf_size h (s i)(replace s(G !! i))) ->
   assembly D degree template_size leaf_size (S h)(replace s t)(replace s T)
 | lift h t T : assembly D degree template_size leaf_size h t T ->
   assembly D degree template_size leaf_size (S h)t T.

Theorem price {n} (D:Ctx nat n) d c base h t T (tree:assembly D d c base h t T) :
 @wf nat RankSorts n D -> 1<=c -> 1<=base ->
 Typed D t T /\ live D t d /\ nodes t <= c^h*base.
Proof.
 intros target pos seed;induction tree as [t T typed paid size|k G t T s h source typed paid size ports ih|h t T prev ih].
 - split;[exact typed|split;[exact paid|cbn;lia]].
 - assert (morphism:TypedSub G D s) by (intro i;exact(proj1(ih i))).
   split;[exact(typing_replace _ _ _ typed _ _ _ morphism)|]. split.
   + eapply substitute_live;[exact source|exact target|exact morphism|exact typed|eapply stamped;eassumption|intro i;exact(proj1(proj2(ih i)))].
   + assert (p:0<c^h) by (assert (c^h<>0) by (apply Nat.pow_nonzero;lia);lia).
     eapply Nat.le_trans;[apply(nodes_replace t _ s (c^h*base));[nia|intro i;exact(proj2(proj2(ih i)))]|].
     cbn [Nat.pow];nia.
 - destruct ih as [typed [paid size]]. split;[exact typed|]. split;[exact paid|cbn [Nat.pow];nia].
Qed.
Theorem marked {n} (D:Ctx nat n) d c base h t T (tree:assembly D d c base h t T) :
 @wf nat RankSorts n D -> 1<=c -> 1<=base ->
 Typed D t T /\ nodes t<=c^h*base /\ exists m,labels D t m /\ lambda_max m<=d.
Proof.
 intros wfD width seed;destruct(price _ _ _ _ _ _ _ tree wfD width seed)as [typ [active size]].
 split;[exact typ|split;[exact size|]]. destruct(mark_original _ _ _ wfD typ)as [m labelled].
 exists m;split;[exact labelled|exact(label_bound _ _ _ labelled _ active)].
Qed.
Print Assumptions price.
Print Assumptions marked.
