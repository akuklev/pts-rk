(** Dependent lookup readback from two identified occurrences of the same
    checked binary source, with the older variable still needed after the
    second application. The input acceptance here is the published bit. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks AbstractRewriting DefEq.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitJudgments.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Observation.
From DirectBinder Require Source.
From DirectCounted Require Physical Control Binder.
Import Core CommonCodes Structural ListNotations.
Module E := ExplicitJudgments.ExplicitJudgments.
Module R := Physical.R.
Module C := Physical.C.
Module D := Physical.D.
Definition located c path j := exists node, Physical.field path c=Some node /\ C.claim node=R.encode_judgment j.
Lemma recover bottom p w c path j (ok:accepts(Source.query bottom)p w=true)
 (dec:Source.Binary.decode p=Some c)(place:located c path j) : inhabited(D.derivation j).
Proof.
 destruct(Source.accepted_source _ _ _ ok)as [z [encoded checked]];assert(z=c)by congruence;subst z.
 destruct place as [node [at_ label]];constructor.
 exact(D.recover_claim _ _ (D.recover_tree _ _ (Physical.subtree _ _ _ _ checked at_)) label).
Qed.
Definition source_side {n} rev (A B:Term nat n) := if rev:bool then B else A.
Definition target_side {n} rev (A B:Term nat n) := source_side (negb rev) A B.
Definition op_type {n} (A:Term nat n):Term nat n := Π A (Arrow (var fzero) (var fzero)).
Definition target_context {n} (G:Ctx nat n) B := (G & B) & var fzero.
Definition two_uses {n} (f:Term nat n) := app (shift (app(shift f)(var fzero))) (var fzero).

Lemma body n (G:Ctx nat n) f A B k (op:Typed G f(op_type A)) (formed:Typed G A (𝓤 k))
 (edge:def_equiv nat n B A) : Typed(target_context G B)(two_uses f)(var(fsucc fzero)).
Proof.
 assert (x:Typed(G & B)(var fzero)(shift A)).
 { apply (tConv (r:=k) (tV _ fzero));[exact(weakening RankSorts _ _ B formed)|apply rename_equiv,edge]. }
 pose proof(weakening RankSorts _ _ B op)as lifted.
 change (Typed(G & B)(shift f)(op_type(shift A))) in lifted.
 pose proof(tApp lifted x)as first;change(Typed(G & B)(app(shift f)(var fzero))(Arrow(var fzero)(var fzero)))in first.
 pose proof(weakening RankSorts _ _ (var fzero) first)as second.
 change(Typed(target_context G B)(shift(app(shift f)(var fzero)))(Arrow(var(fsucc fzero))(var(fsucc fzero))))in second.
 exact(arrow_application _ _ _ _ _ second (tV _ fzero)).
Qed.
Theorem from_query bottom p w c eqpath oppath n (G:Ctx nat n) f A B k rev
 (ok:accepts(Source.query bottom)p w=true)(dec:Source.Binary.decode p=Some c)
 (signed:located c eqpath(R.EqualityJudgment G A B (𝓤 k)))
 (operator:located c oppath(R.TypingJudgment G f(op_type(source_side rev A B)))) :
 Typed(target_context G(target_side rev A B))(two_uses f)(var(fsucc fzero)).
Proof.
 destruct(recover _ _ _ _ _ _ ok dec signed)as [sign].
 destruct(recover _ _ _ _ _ _ ok dec operator)as [fn].
 destruct(E.equality_original _ _ _ _ _ sign)as [fa [fb eq]].
 pose proof(E.typing_original _ _ _ _ fn)as term.
 destruct rev;[eapply body;[exact term|exact fb|exact eq]|eapply body;[exact term|exact fa|symmetry;exact eq]].
Qed.
Print Assumptions from_query.

Definition product_child := [0;0;1;0].
Definition function_child rev := if rev:bool then [0;0] else [0;0;0].
Lemma specimen_signed h j : located (C.quote_typing(Control.twice h j)) product_child
 (R.EqualityJudgment ε (Binder.domain h) (𝓤 0) (𝓤 0)).
Proof.
 exists(C.quote_equality(Binder.equation E.wf_empty h));split.
 - unfold product_child;cbn [Control.twice Control.once Control.converted Control.change C.quote_equality C.quote_typing C.node Physical.field];
   repeat rewrite R.list_roundtrip;reflexivity.
 - exact(proj1(proj2(proj2 C.quotation_complete) _ _ _ _ _ (Binder.equation E.wf_empty h))).
Qed.
Lemma specimen_op h j rev :located (C.quote_typing(Control.twice h j))(function_child rev)
 (R.TypingJudgment ε (Control.operator h)(op_type(source_side rev (Binder.domain h)(𝓤 0)))).
Proof.
 destruct rev;[exists(C.quote_typing(Control.converted h))|exists(C.quote_typing(Control.original h))];split.
 all:try solve[unfold function_child;cbn [Control.twice Control.once Control.converted C.quote_typing C.node Physical.field];
    repeat rewrite R.list_roundtrip;reflexivity].
 all:reflexivity.
Qed.
Theorem specimen h j w rev (ok:accepts Published.ProofTrace(Control.code (S h) j)w=true) :
 Typed(target_context ε(target_side rev (Binder.domain(S h))(𝓤 0)))
      (two_uses(Control.operator (S h)))(var(fsucc fzero)).
Proof.
 eapply(from_query false _ _ _ product_child (function_child rev) _ _ _ _ _ 0 rev ok
          (Source.Binary.roundtrip _) (specimen_signed _ _) (specimen_op _ _ _)).
Qed.
Print Assumptions specimen.
