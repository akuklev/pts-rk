(** Assemble one literal Hilbert certificate for successor functionality.
    The small tree language is used only to write this fixed proof. Bracket
    abstraction discharges a temporary premise using the Hilbert K/S rules.
    The ordinary TH checker independently verifies the serialized result. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates TheoryPropositionalSeeds.
From Pi1Syntactic Require Successor.
Import ListNotations.

Inductive tree :=
| premise (p : formula)
| axiom_line (tag : axiom_tag) (p : formula)
| apply_line (p : formula) (major minor : tree)
| generalize (p : formula) (body : tree).

Definition conclusion t := match t with
 | premise p | axiom_line _ p | apply_line p _ _ | generalize p _ => p end.
Definition mp t u := match conclusion t with
 | Imp _ q => apply_line q t u | p => apply_line p t u end.
Definition gen t := generalize (All (conclusion t)) t.
Definition ax a := match axiom_formula TH a with
 | Some p => axiom_line a p | None => premise theory_false end.
Definition weaken p t := mp (ax (LK (conclusion t) p)) t.
Definition identity p :=
  mp (mp (ax (LS p (Imp p p) p)) (ax (LK p (Imp p p)))) (ax (LK p p)).
Definition compose p q r pq qr :=
  mp (mp (ax (LS p q r)) (weaken p qr)) pq.

Fixpoint uses p t :=
  match t with
  | premise q => formula_eqb p q
  | axiom_line _ _ => false
  | apply_line _ major minor => orb (uses p major) (uses p minor)
  | generalize _ body => uses (ren S p) body
  end.

Fixpoint discharge p t : tree :=
  if negb (uses p t) then weaken p t else
  match t with
  | premise q => if formula_eqb p q then identity p else weaken p t
  | axiom_line _ _ => weaken p t
  | apply_line r major minor =>
      mp (mp (ax (LS p (conclusion minor) r)) (discharge p major)) (discharge p minor)
  | generalize goal body =>
      let point := discharge (ren S p) body in
      let source := All (ren S p) in
      compose p source goal (ax (LVacuous p))
        (mp (ax (LAllDist (ren S p) (conclusion body))) (gen point))
  end.

Definition truth := gen (ax (LEqRefl (Var 0))).
Definition falsum := Not (conclusion truth).
Definition absurd (pos neg : tree) q :=
  mp (mp (ax (LC q (conclusion pos))) (weaken (Not q) neg)) pos.
Definition reductio p bad :=
  mp (mp (ax (LC p (conclusion truth))) (discharge (Not p) bad)) truth.
Definition negative p bad :=
  let nn := premise (Not (Not p)) in
  let np := premise (Not p) in
  let positive := reductio p (absurd np nn falsum) in
  reductio (Not p) (mp (discharge p bad) positive).
Definition intro_and a b :=
  let bad := Imp (conclusion a) (Not (conclusion b)) in
  negative bad (absurd b (mp (premise bad) a) falsum).
Definition left_and p q both :=
  reductio p (absurd (discharge p (absurd (premise p) (premise (Not p)) (Not q))) both falsum).
Definition right_and p q both :=
  reductio q (absurd (weaken p (premise (Not q))) both falsum).
Definition forward p q := left_and (Imp p q) (Imp q p).
Definition backward p q := right_and (Imp p q) (Imp q p).
Definition inst (t : tree) a := match conclusion t with
 | All p => mp (ax (LInstantiate p a)) t | _ => t end.

Definition fixed_tree :=
  let i := Var 2 in let j := Var 1 in let k := Var 0 in
  let j' := ren_term S j in let k' := ren_term S k in let i' := ren_term S i in
  let x := Var 0 in let l := mem x j' in let r := mem x k' in
  let middle := Or (Eq x i') (mem x i') in
  let first := successor i j in let second := successor i k in
  let a := inst (premise (ren S first)) x in let b := inst (premise (ren S second)) x in
  let lr := compose l middle r (forward l middle a) (backward r middle b) in
  let rl := compose r middle l (forward r middle b) (backward l middle a) in
  let ext := backward (Eq j k) (All (Iff l r)) (ax (HExt j k)) in
  gen (gen (gen (discharge first (discharge second (mp ext (gen (intro_and lr rl))))))).

Fixpoint emit t : proof_data axiom_tag :=
 match t with
 | premise _ => []
 | axiom_line a p => ax_certificate a p
 | apply_line p major minor => mp_certificate (emit major) (emit minor) p
 | generalize _ body => gen_certificate (emit body) (conclusion body)
 end.

Definition law i j k := Imp (Successor.edge i j)
  (Imp (Successor.edge i k) (Eq (Var j) (Var k))).
Definition schema := All (All (All (law 2 1 0))).
Definition certificate := emit fixed_tree.

Theorem checked : check_proof TH certificate schema = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions checked.
