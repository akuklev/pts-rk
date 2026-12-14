From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From CutTransform Require Import OriginalCut WeightedCut CheckedCut.
From BinderTransport Require Import Transport.

Section Manuscript.
Context {n} {G:Ctx nat n} {A R:Term nat n} {a}
        (formation:E.typ G R (𝓤 a)) (domain:E.equal G A R (𝓤 a)).
Local Definition wd:=E.wf_extend G R a formation.
Local Definition back:=E.equal_symmetric _ _ _ _ domain.
Definition cost h:=S (ht formation)+S (S (he domain))*h.

Definition product_right {B:Term nat (S n)} {b} (p:E.typ (G & A) B (𝓤 b)):
    {q:E.typ G (Π R B) (𝓤 (Nat.max (S a) b)) |
       ht q<=S (Nat.max (ht formation) (cost (ht p)))}.
Proof.
  destruct (move_t wd back empty_suffix p) as [moved bound].
  exists (E.typ_product _ _ _ a b formation moved). cbn [ht].
  apply le_n_S, Nat.max_le_compat_l. exact bound.
Defined.

Definition lambda_right {B u:Term nat (S n)} {b}
    (family:E.typ (G & A) B (𝓤 b)) (body:E.typ (G & A) u B):
    {q:E.typ G (lam R u) (Π A B) |
       ht q <= let f:=cost (ht family) in let t:=cost (ht body) in
               S (Nat.max (S (Nat.max (ht formation) (Nat.max f t)))
                          (S (Nat.max (he back) (S f))))}.
Proof.
  destruct (move_t wd back empty_suffix family) as [formed pf].
  destruct (move_t wd back empty_suffix body) as [typed pt].
  pose (lam_right:=E.typ_lambda _ _ _ _ a b formation formed typed).
  pose (same:=E.equal_reflexive _ _ _ formed).
  pose (products:=E.equal_product _ _ _ _ _ a b back same).
  exists (E.typ_conversion _ _ _ _ _ lam_right products).
  cbn zeta. unfold lam_right,products,same. cbn [ht he].
  apply le_n_S,Nat.max_le_compat.
  - apply le_n_S,Nat.max_le_compat_l,Nat.max_le_compat; assumption.
  - apply le_n_S,Nat.max_le_compat_l,le_n_S,pf.
Defined.

(* Rule 15 may end the source equality, even below the shared suffix. *)
Definition conversion_right {m} (xs:suffix (S n) m) {x y B C} {c}
    (xy:E.equal (extend xs (G & A)) x y B)
    (bc:E.equal (extend xs (G & A)) B C (𝓤 c)):
    {out:E.equal (extend xs (G & R)) x y C | he out<=cost (S (Nat.max (he xy) (he bc)))} :=
  move_e wd back xs (E.equal_conversion _ _ _ _ _ c xy bc).
End Manuscript.
Print Assumptions product_right.
Print Assumptions lambda_right.
Print Assumptions conversion_right.
