From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptSourceDecoration Require Import SourceCut.
From ManuscriptFormationDepth Require Import Transform Cut.

Definition rename_signed {n m} {G:Ctx nat n} {D:Ctx nat m} {x y T}
    (p:E.equal G x y T) (rho:Fin n -> Fin m)
    (embedding:thin G D rho) (wd:E.wf D) :
    {o:E.equal D (rename rho x) (rename rho y) (rename rho T) | he o <= hw wd + he p}.
Proof.
  pose (s:=fun i=>@var nat m (rho i)).
  assert (names:Names G D s).
  { intro i. exists (rho i). split; [reflexivity|].
    unfold s. rewrite replace_as_rename. apply embedding. }
  pose (out:=bounded_e (@Names) names_up 1 ltac:(lia) bounded_name
      _ _ _ _ _ p _ _ s (base _ _ _ _ wd names)).
  unfold s in out. cbn [charge Nat.mul] in out.
  rewrite !replace_as_rename, Nat.add_0_r in out. exact out.
Defined.

Lemma positive_signed n G x y T (p:@E.equal n G x y T): 0 < he p.
Proof. destruct p; simpl; lia. Qed.

Section Binder.
Context {n} {G:Ctx nat n} {A R:Term nat n} {a}
        (back:E.equal G R A (𝓤 a)).

(* A changed lookup carries the embedding of the original comparison. *)
Inductive lookup_image {m} (D:Ctx nat m) (x B:Term nat m):Type :=
| unchanged (j:Fin m): x=var j -> B=D !! j -> lookup_image D x B
| changed (j:Fin m) (rho:Fin n->Fin m): thin G D rho ->
    x=var j -> D !! j=rename rho R -> B=rename rho A -> lookup_image D x B.
Definition slots {l m} (L:Ctx nat l) (D:Ctx nat m) (s:Fin l->Term nat m) :=
  forall i,lookup_image D (s i) (replace s (L !! i)).
Definition under l m (L:Ctx nat l) (D:Ctx nat m) s X (e:slots L D s):
    slots (L & X) (D & replace s X) (transpose s).
Proof.
  intro i. dependent elimination i as [fzero|fsucc i].
  - apply (unchanged _ _ _ fzero); [reflexivity|apply replace_lift_shift].
  - change (lookup_image (D & replace s X) (shift (s i))
              (replace (transpose s) (shift (L !! i)))).
    rewrite replace_lift_shift. destruct (e i) as [j -> ->|j rho embed -> fresh ->].
    + apply (unchanged _ _ _ (fsucc j)); reflexivity.
    + apply (changed _ _ _ (fsucc j) (fun k=>fsucc (rho k))).
      * intro k. change (rename (fun i=>fsucc (rho i)) (G !! k)=shift (D !! rho k)).
        unfold shift. rewrite <-embed,rename_comp. reflexivity.
      * reflexivity.
      * change (shift (D !! j)=rename (fun k=>fsucc (rho k)) R).
        rewrite fresh. unfold shift. apply rename_comp.
      * unfold shift. apply rename_comp.
Defined.
Definition root_slots:slots (G & A) (G & R) (@var nat (S n)).
Proof.
  intro i. rewrite replace_var. dependent elimination i as [fzero|fsucc i].
  - apply (changed _ _ _ fzero fsucc); [intro j| | |]; reflexivity.
  - apply (unchanged _ _ _ (fsucc i)); reflexivity.
Defined.
Definition rate:=S (he back).
Definition fetch l m (L:Ctx nat l) (D:Ctx nat m) s (e:slots L D s) (wd:E.wf D) i :
    {p:E.typ D (s i) (replace s (L !! i)) | ht p<=hw wd+rate}.
Proof.
  destruct (e i) as [j -> ->|j rho embed -> fresh ->].
  - exists (E.typ_variable _ j wd). unfold rate. cbn [ht]. lia.
  - destruct (rename_signed back rho embed wd) as [edge price].
    assert (actual:{p:E.typ D (var j) (rename rho R) | ht p=S (hw wd)}).
    { rewrite <-fresh. exists (E.typ_variable _ j wd). reflexivity. }
    destruct actual as [p height].
    exists (E.typ_conversion _ _ _ _ a p edge).
    unfold rate. cbn [ht]. pose proof (positive_signed _ _ _ _ _ back).
    rewrite Nat.add_succ_r. apply le_n_S, Nat.max_lub; [rewrite height; lia|exact price].
Defined.
End Binder.

Inductive suffix (b:nat):nat -> Type :=
| empty_suffix:suffix b b
| add_decl {m}:suffix b m -> Term nat m -> suffix b (S m).
Arguments empty_suffix {b}.
Arguments add_decl {b m}.
Fixpoint extend {b m} (xs:suffix b m) (G:Ctx nat b):Ctx nat m :=
  match xs with empty_suffix=>G | add_decl ys X=> extend ys G & X end.

Section RightContext.
Context {n} {G:Ctx nat n} {A R:Term nat n} {a}
        (wd:E.wf (G & R)) (back:E.equal G R A (𝓤 a)).
Local Definition env:=@slots n G A R.
Local Definition axis {m} (xs:suffix (S n) m) s :=
  @Frames env m m (extend xs (G & A)) (extend xs (G & R)) s.
Definition suffix_frame {m} (xs:suffix (S n) m):
  sigT (fun s => {F:axis xs s | charge env F=hw wd /\ forall i,s i=var i}).
Proof.
  induction xs as [|k ys ih X].
  - exists (@var nat (S n)), (base _ _ _ _ wd (@root_slots _ G A R)).
    split; reflexivity.
  - destruct ih as [s [F [paid ident]]].
    assert (literal:replace s X=X).
    { rewrite <-(replace_var X) at 2. apply replace_ext. exact ident. }
    pose (next:=@lift env _ _ _ _ s X F).
    assert (h:charge env next=hw wd /\ forall i,transpose s i=var i).
    { split; [exact paid|]. intro i. dependent elimination i as [fzero|fsucc i].
      - reflexivity.
      - change (shift (s i)=var (fsucc i)). rewrite ident. reflexivity. }
    exists (transpose s).
    assert (lifted:{Z:@Frames env _ _ (extend ys (G & A) & X)
                        (extend ys (G & R) & replace s X) (transpose s) |
                        charge env Z=hw wd /\ forall i,transpose s i=var i}).
    { exists next. exact h. }
    now rewrite literal in lifted.
Defined.
Local Lemma literal_term {m} (s:Fin m->Term nat m) (ident:forall i,s i=var i) t:
    replace s t=t.
Proof. rewrite <-(replace_var t) at 2. apply replace_ext,ident. Qed.
Definition move_t {m} (xs:suffix (S n) m) {t T}
    (src:E.typ (extend xs (G & A)) t T):
    {out:E.typ (extend xs (G & R)) t T | ht out <= hw wd+rate back*ht src}.
Proof.
  destruct (suffix_frame xs) as [s [F [paid ident]]].
  pose (out:=bounded_t env (@under _ G A R) (rate back) (Nat.lt_0_succ _)
    (@fetch _ G A R _ back) _ _ _ _ src _ _ s F).
  rewrite paid, !(literal_term s ident) in out. exact out.
Defined.
Definition move_e {m} (xs:suffix (S n) m) {t u T}
    (src:E.equal (extend xs (G & A)) t u T):
    {out:E.equal (extend xs (G & R)) t u T | he out <= hw wd+rate back*he src}.
Proof.
  destruct (suffix_frame xs) as [s [F [paid ident]]].
  pose (out:=bounded_e env (@under _ G A R) (rate back) (Nat.lt_0_succ _)
    (@fetch _ G A R _ back) _ _ _ _ _ src _ _ s F).
  rewrite paid, !(literal_term s ident) in out. exact out.
Defined.
End RightContext.
Print Assumptions move_t.
Print Assumptions move_e.
