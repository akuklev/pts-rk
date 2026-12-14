From PTSrk Require Import Syntax Context DefEq Inversions Ranks.
From CutTransform Require Import OriginalCut CheckedCut WeightedCut.
From BinderTransport Require Import Transport Endpoints.

(* Every possible accepted repair has this comparison, even if it uses a
   different transformer. *)
Lemma necessary_lookup n (D:Ctx nat n) j T c
    (ok:accepts c (K.TypingJudgment D (var j) T)): T =ᵝ (D !! j).
Proof.
  pose (p:=read c _ ok:E.typ D (var j) T).
  apply (var_inversion RankSorts j T).
  exact (proj1 (proj1 (proj2 E.original_projection) _ _ _ _ p)).
Qed.

Definition sorted_binder k:=E.typ_sort ε k E.wf_empty.
Definition original_variable:=E.typ_variable _ fzero (E.wf_extend _ _ _ (sorted_binder 0)).
Theorem formations_insufficient:
    accepts (C.quote_typing original_variable) (K.TypingJudgment (ε & 𝓤 0) (var fzero) (𝓤 0)) /\
    accepts (C.quote_typing (sorted_binder 1)) (K.TypingJudgment ε (𝓤 1) (𝓤 0)) /\
    forall c, ~accepts c (K.TypingJudgment (ε & 𝓤 1) (var fzero) (𝓤 0)).
Proof.
  split; [apply C.typing_quotation_checked|]. split; [apply C.typing_quotation_checked|].
  intros c ok. pose proof (necessary_lookup _ _ _ _ c ok) as eq.
  change (@def_equiv nat 1 (𝓤 0) (𝓤 1)) in eq.
  discriminate (equiv_𝓤_inversion 0 1 eq).
Qed.

(* An open beta domain. Its right-hand classifier is a free variable that
   changes de Bruijn index at both weakenings. The common suffix mentions x. *)
Local Notation U := (𝓤 0).
Definition G:Ctx nat 1:=ε & U.
Definition wG:=E.wf_extend _ _ _ (sorted_binder 0).
Definition R:Term nat 1:=var fzero.
Definition A:Term nat 1:=app (lam U (shift R)) U.
Definition formed_R:E.typ G R U:=E.typ_variable _ fzero wG.
Definition uG:=E.typ_sort G 0 wG.
Definition wGU:=E.wf_extend _ _ _ uG.
Definition formed_A:E.typ G A U:=
  E.typ_application G U U _ _ (E.typ_lambda G U U _ 0 0 uG
    (E.typ_sort _ 0 wGU) (weaken formed_R U wGU)) uG.
Definition edge:E.equal G A R U:=
  E.equal_beta G U U (shift R) U 0 0 uG (E.typ_sort _ 0 wGU) (weaken formed_R U wGU) uG.
Definition wGA:=E.wf_extend _ _ _ formed_A.
Definition decl:Term nat 2:=app (lam (shift A) U) (var fzero).
Definition a1:=weaken formed_A A wGA.
Definition wGAA:=E.wf_extend _ _ _ a1.
Definition formed_decl:E.typ (G & A) decl U:=
  E.typ_application _ (shift A) U _ _ (E.typ_lambda _ (shift A) U _ 0 0 a1
    (E.typ_sort _ 0 wGAA) (E.typ_sort _ 0 wGAA)) (E.typ_variable _ fzero wGA).
Definition wTail:=E.wf_extend _ _ _ formed_decl.
Definition xs:=add_decl empty_suffix decl.
Definition old_var:=E.typ_variable _ (fsucc fzero) wTail.
Definition old_type:=weaken a1 decl wTail.
Definition old_eq:=E.equal_reflexive _ _ _ old_var.
Definition old_conv:=E.equal_reflexive _ _ _ old_type.
Definition result:=conversion_right formed_R edge xs old_eq old_conv.
Theorem open_comparison:
    A<>R /\ (extend xs (G & R)) !! (fsucc fzero)=var (fsucc (fsucc fzero)) /\
    accepts (C.quote_equality (proj1_sig result))
      (K.EqualityJudgment (extend xs (G & R)) (var (fsucc fzero)) (var (fsucc fzero)) (shift (shift A))).
Proof.
  split; [discriminate|]. split; [reflexivity|].
  destruct (proj2 (proj2 C.quotation_complete) _ _ _ _ _ (proj1_sig result)) as [claim ok].
  split; [exact claim|apply ok; reflexivity].
Qed.
Print Assumptions necessary_lookup.
Print Assumptions formations_insufficient.
Print Assumptions open_comparison.
