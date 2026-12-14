(** Traversal for the one-retained-binder experiment. Each node offers its
    readback and its action on a further argument. At an active variable the
    latter calls the replacement. All binders and applications are read from
    the original syntax. The two depth cases are the two used in this test. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectREval.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape Cursor Fields SyntaxFold Evaluate.
Import CommonCodes Core Structural ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Definition boolC := nArrow C (nArrow C C).
Definition yes := close (nlams [(0,C);(1,C)] (v 0)) eq_refl.
Definition no := close (nlams [(0,C);(1,C)] (v 1)) eq_refl.
Definition flag b := if b:bool then yes else no.
Definition get_args := [(30,Evaluate.endo);(31,boolC);(32,boolC);(33,C)].
Definition state := npis get_args C.
Definition motive := close (NLam 0 C state) eq_refl.
Definition unit := NClosed Run.empty.
Definition use read := napps (v 32) [SyntaxFold.bin TApp read (v 33);read].
Definition sort_case := close (NLam 0 C (nlams get_args (use (SyntaxFold.un TSort (v 0))))) eq_refl.
Definition xv := NClosed (SyntaxFold.literal (@var nat 1 fzero)).
Definition u0 := NClosed (SyntaxFold.literal (@𝓤 nat 0 0)).
Definition active := napps (v 32) [NApp (v 30) (v 33);
 SyntaxFold.bin TLam u0 (NApp (v 30) xv)].
Definition var_case k := close (NLam 0 C (nlams get_args (match k with
 | zero=>napps (v 31) [use xv;active] | one=>napps (v 31) [active;use xv]
 | even | odd=>use (SyntaxFold.un TVar (SyntaxFold.numberN k (v 0))) end)))
 (ltac:(destruct k;reflexivity)).
Definition child i depth mode arg := napps (v i) [v 30;depth;NClosed (flag mode);arg].
Definition inputs := [(0,C);(1,C);(2,state);(3,state)].
Definition compound k := close (nlams (inputs++get_args) (use (match k with
 | apply_node=>child 2 (v 31) true (child 3 (v 31) false unit)
 | product|lambda=>SyntaxFold.bin (opcode k) (child 2 (v 31) false unit)
    (child 3 (NClosed yes) false unit) end))) (ltac:(destruct k;reflexivity)).
Definition methods := [motive;sort_case;var_case zero;var_case one;var_case even;var_case odd;
 compound product;compound lambda;compound apply_node].
Definition run {n} (g h:Term nat n) d m (x:Term nat n) :=
 app (app (app (app (table_apply g (map (@lift_closed n) methods)) h)
  (lift_closed (flag d))) (lift_closed (flag m))) x.
Definition walk := lam Run.cell (lam (SyntaxFold.E V0)
 (lam (Arrow Run.cell_at Run.cell_at)
 (run (var (fsucc fzero)) V0 false false (lift_closed Run.empty)))).
Definition walk_type := Π Run.cell (Arrow (SyntaxFold.E V0) (Arrow (Arrow Run.cell_at Run.cell_at) Run.cell_at)).
Theorem walk_typed : Typed ε walk walk_type.
Proof. Retained.check_term. Qed.

Definition apply_if {n} m (val x:Term nat n) :=
 if m:bool then SyntaxFold.binary apply_node val x else val.
Definition reduct {n} k (l r gl gr h:Term nat n) d m (x:Term nat n) := let nil:=lift_closed Run.empty in
 apply_if m (match k with
 | apply_node=>run gl h d true (run gr h d false nil)
 | product|lambda=>SyntaxFold.binary k (run gl h d false nil) (run gr h true false nil)
 end) x.
Definition red_var {n} d m k r (h x:Term nat n) :=
 let z:=lift_closed (SyntaxFold.literal (@var nat 1 fzero)) in
 let u:=lift_closed (SyntaxFold.literal (@𝓤 nat 0 0)) in
 let inserted:=if m:bool then app h x else SyntaxFold.binary lambda u (app h z) in
 match k with zero=>if d:bool then apply_if m z x else inserted
 | one=>if d then inserted else apply_if m z x
 | _=>apply_if m (SyntaxFold.unary TVar (number_code k r)) x end.

Local Abbreviation x0 := (@var nat 6 fzero).
Local Abbreviation x1 := (@var nat 6 (fsucc fzero)).
Local Abbreviation x2 := (@var nat 6 (fsucc (fsucc fzero))).
Local Abbreviation x3 := (@var nat 6 (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation x4 := (@var nat 6 (fsucc (fsucc (fsucc (fsucc fzero))))).
Local Abbreviation x5 := (@var nat 6 (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Definition env (l r gl gr h x:closed_term) := fin_match x (fin_match h (fin_match gr (fin_match gl
 (fin_match r (fin_match l (fun i:Fin 0=>match i with end)))))).
Ltac special H :=
 unfold run,table_apply,methods,red_var,reduct,apply_if,SyntaxFold.binary,SyntaxFold.unary,
 SyntaxFold.intro,Evaluate.atom,Evaluate.index,Run.combine in *; cbn [map fold_left] in *;
 structural_substitution_in H; exact H.
Ltac schematic := apply (HeadConversionCheck.compare_sound 128); vm_compute; reflexivity.
Lemma branch k l r gl gr h d m x :
 @run 0 (SyntaxFold.intro k l r gl gr) h d m x =ᵝ reduct k l r gl gr h d m x.
Proof.
 assert (P:run (SyntaxFold.intro k x5 x4 x3 x2) x1 d m x0 =ᵝ reduct k x5 x4 x3 x2 x1 d m x0)
 by (destruct k,d,m; schematic).
 pose proof (replace_equiv (env l r gl gr h x) _ _ P) as H.
 destruct k,d,m; special H.
Qed.
Lemma sort_beta r h d m x :
 @run 0 (Evaluate.atom r) h d m x =ᵝ apply_if m (SyntaxFold.unary TSort r) x.
Proof.
 assert (P:run (Evaluate.atom x5) x1 d m x0 =ᵝ apply_if m (SyntaxFold.unary TSort x5) x0)
 by (destruct d,m; schematic).
 pose proof (replace_equiv (env r r r r h x) _ _ P) as H. destruct d,m; special H.
Qed.
Lemma var_beta k r h d m x :
 @run 0 (Evaluate.index k r) h d m x =ᵝ red_var d m k r h x.
Proof.
 assert (P:run (Evaluate.index k x5) x1 d m x0 =ᵝ red_var d m k x5 x1 x0)
 by (destruct k,d,m; schematic).
 pose proof (replace_equiv (env r r r r h x) _ _ P) as H. destruct k,d,m; special H.
Qed.
Print Assumptions walk_typed.
Print Assumptions branch.
Print Assumptions var_beta.
