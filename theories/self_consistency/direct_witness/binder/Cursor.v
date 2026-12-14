(** A field reader generated from a finite path. Its state is a table of
    low cells, one for each nonempty suffix of the path. All such tables
    have sort four, regardless of the path length or the source depth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectREval.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
Import Core CommonCodes Structural ListNotations.

Fixpoint raw c := match c with
 | Atom t => let i:=InternalCarrier.tag_number t in fork tip (fork (num (i mod 6)) (num (i / 6)))
 | Pair a b => fork (raw a) (raw b) end.
Definition path := list bool.  (* false goes left; true goes right *)
Fixpoint seek (p:path) t := match p,t with
 | [],_=>Some t | d::ds,fork a b=>seek ds (if d then b else a) | _,tip=>None end.

Fixpoint selector_type k : closed_term := match k with
 | 0=>Run.cell | S j=>Arrow Run.cell (selector_type j) end.
Fixpoint keep k {n} (x:Term nat n) := match k with
 | 0=>x | S j=>lam Run.cell_at (keep j (shift x)) end.
Fixpoint select k i : closed_term := match k,i with
 | 0,_=>Run.empty | S k,0=>lam Run.cell (keep k (var fzero))
 | S k,S i=>lam Run.cell (lift_closed (select k i)) end.
Definition state (p:path) := Arrow (selector_type (length p)) Run.cell.
Definition choose {n} (p:path) j (x:Term nat n) := app x (lift_closed (select (length p) j)).
Definition direction {n} (d:bool) (l r:Term nat n) := if d then r else l.
Definition transition {n} (p:path) j l r (sl sr:Term nat n) :=
 let d:=nth j p false in
 if Nat.eqb (S j) (length p) then direction d l r else choose p (S j) (direction d sl sr).
Definition motive (p:path) := lam Run.cell (lift_closed (state p)).
Definition blank (p:path) := lam (selector_type (length p)) (lift_closed Run.empty).
Definition joins (p:path) : closed_term :=
 lam Run.cell (lam Run.cell_at (lam (lift_closed (state p)) (lam (lift_closed (state p))
 (lam (lift_closed (selector_type (length p)))
 (table_apply V0 (map (fun j=>transition p j (var (fsucc (fsucc (fsucc (fsucc fzero)))))
   (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc (fsucc fzero))) (var (fsucc fzero)))
   (seq 0 (length p)))))))).
Definition observe {n} p j (g:Term nat n) :=
 choose p j (app (app (app g (lift_closed (motive p))) (lift_closed (blank p))) (lift_closed (joins p))).
Definition reader (p:path) := lam Run.cell (lam (Shape.G V0) (observe p 0 V0)).
Definition reader_type := Π Run.cell (Arrow (Shape.G V0) Run.cell_at).

Definition fork_proof {n} (x y gx gy:Term nat n) :=
 app (app (app (app (lift_closed Shape.branch) x) y) gx) gy.
Definition X : Term nat 4 := var (fsucc (fsucc (fsucc fzero))).
Definition Y : Term nat 4 := var (fsucc (fsucc fzero)).
Definition GX : Term nat 4 := var (fsucc fzero).
Definition GY : Term nat 4 := V0.
Definition next {n} (p:path) j x y (gx gy:Term nat n) := let d:=nth j p false in
 if Nat.eqb (S j) (length p) then direction d x y else observe p (S j) (direction d gx gy).
Definition test p j := match RkEval.convert 256 (observe p j (fork_proof X Y GX GY))
 (next p j X Y GX GY) with RkEval.ConvEqual=>true | _=>false end.
Definition certified p := forallb (test p) (seq 0 (length p))=true.

Lemma fork_step p j x y gx gy : certified p -> j < length p ->
 observe p j (fork_proof x y gx gy) =ᵝ @next 0 p j x y gx gy.
Proof.
 intros OK bound. unfold certified in OK. apply forallb_forall with (x:=j) in OK;
 [|apply in_seq; auto with arith].
 unfold test in OK. assert (E:observe p j (fork_proof X Y GX GY) =ᵝ next p j X Y GX GY).
 { apply (RkEval.convert_equal_sound 256); destruct (RkEval.convert _ _ _); congruence. }
 pose (env:=fin_match gy (fin_match gx (fin_match y (fin_match x (fun i:Fin 0=>match i with end))))).
 pose proof (replace_equiv env _ _ E) as H.
 unfold next in *. destruct (S j =? length p), (nth j p false); unfold direction,observe,choose,fork_proof in *;
 repeat rewrite replace_application in H; repeat rewrite replace_lift_closed in H; exact H.
Qed.

Lemma suffix p j ds t u : certified p -> skipn j p=ds -> ds<>[] -> seek ds t=Some u ->
 observe p j (Shape.provide t) =ᵝ Run.quote u.
Proof.
 revert j t u; induction ds as [|d ds IH]; intros j t u cert atIndex nonempty found; [contradiction|].
 destruct t as [|a b]; [discriminate|].
 assert (size:j < length p).
 { pose proof (f_equal (@length bool) atIndex) as H. rewrite length_skipn in H. simpl in H. lia. }
 assert (first:nth j p false=d).
 { pose proof (nth_skipn j p 0 false) as E. rewrite Nat.add_0_r, atIndex in E. rewrite <- E. reflexivity. }
 change (observe p j (fork_proof (Run.quote a) (Run.quote b) (Shape.provide a) (Shape.provide b)) =ᵝ Run.quote u).
 etransitivity; [apply fork_step; assumption|]. unfold next. rewrite first. destruct ds as [|e es].
 - replace (S j =? length p) with true.
   + destruct d; injection found as <-; reflexivity.
   + symmetry; apply Nat.eqb_eq. pose proof (f_equal (@length bool) atIndex) as H.
     rewrite length_skipn in H; simpl in H; lia.
 - replace (S j =? length p) with false.
   + assert (rest:skipn (S j) p=e::es).
     { change (skipn (1+j) p=e::es). rewrite <- skipn_skipn, atIndex; reflexivity. }
     destruct d; apply IH; try assumption; discriminate.
   + symmetry; apply Nat.eqb_neq. pose proof (f_equal (@length bool) atIndex) as H.
     rewrite length_skipn in H; simpl in H; lia.
Qed.
Print Assumptions fork_step.
Print Assumptions suffix.
