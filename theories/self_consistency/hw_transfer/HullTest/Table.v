(** The cutoff-one classifier. States 0,1,2 denote empty, singleton empty,
    and overflow. The last state is absorbing for both operations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From ClassifierTest Require Observation.
From HullTest Require Singleton.
Import ListNotations CommonCodes Core.
Definition F := nSelectorType 3.
Definition pt := nSelector 3.
Definition pts := map pt [0;1;2].
Definition suc i := Nat.min 2 (S i).
Definition add i j := Nat.min 2 (i+j).
Definition has i j := Nat.leb i j.
Definition proper i j := (j =? 2) || (i <? j).
Definition tab (p:nat -> nat -> bool) := nRelationTable 3 (fun i j => negb (p i j)).
Definition unary := nUnaryTable 3 suc.
Definition binary := nBinaryTable 3 add.
Definition predicate := NLam 50 F (NPi 51 (NArrow F (NSort 4))
  (fold_right NArrow (NApp (NVar 51) (NVar 50)) (map (NApp (NVar 51)) pts))).
Definition data := [F;pt 0;unary;binary;predicate;tab Nat.eqb;tab has;tab proper].
Definition eval u := napps u (firstn 4 data).
Definition delta := NApp predicate.
Definition guard i := (60+i,delta (NVar (20+i))).
Definition slot i := [(20+i,F);guard i].
Definition selector_branch i := NLam 51 (NArrow F (NSort 4))
  (nlams (combine [52;53;54] (map (NApp (NVar 51)) pts)) (NVar (52+i))).
Definition unary_closure := nlams (slot 0) (NLam 51 (NArrow F (NSort 4))
  (nlams (combine [52;53;54] (map (NApp (NVar 51)) pts))
    (napps (NVar 60) (NLam 55 F (NApp (NVar 51) (NApp unary (NVar 55))) ::
      map (fun i => NVar (52+suc i)) [0;1;2])))).
Definition binary_closure := nlams (slot 0 ++ slot 1) (NLam 51 (NArrow F (NSort 4))
  (nlams (combine [52;53;54] (map (NApp (NVar 51)) pts))
    (napps (NVar 60) (NLam 55 F (NApp (NVar 51) (napps binary [NVar 55;NVar 21])) ::
      map (fun i => napps (NVar 61) (NLam 55 F (NApp (NVar 51) (napps binary [pt i;NVar 55])) ::
        map (fun j => NVar (52+add i j)) [0;1;2])) [0;1;2])))).

(** The remaining laws are Horn clauses on the three states. Eliminate each
    guard at rank 4; all literal true conclusions and false premises have
    their original negative proof types. *)
Inductive expr := zero | arg (i:nat) | single (t:expr) | join (s t:expr).
Inductive rel := eqr | cont | propdesc.
Definition atom := (rel * expr * expr)%type.
Definition relation r := match r with eqr => Nat.eqb | cont => has | propdesc => proper end.
Fixpoint value (e:expr) (v:nat -> nat) := match e with zero => 0 | arg i => v i
  | single t => suc (value t v) | join s t => add (value s v) (value t v) end.
Fixpoint term (e:expr) (v:nat -> named) := match e with zero => pt 0 | arg i => v i
  | single t => NApp unary (term t v) | join s t => napps binary [term s v;term t v] end.
Definition test '(r,s,t) v := relation r (value s v) (value t v).
Definition raw '(r,s,t) v := napps (tab (relation r)) [term s v;term t v].
Definition star a v := Singleton.neg (Singleton.neg (raw a v)).
Definition update {A} (v:nat -> A) i (b:A) j := if i =? j then b else v j.
Definition ident := NLam 91 nBottom (NVar 91).
Definition leaf (ins:list atom) (out:atom) vals :=
  let v := fun i => pt (vals i) in
  let names := seq 80 (length ins) in
  nlams (combine names (map (fun a => star a v) ins))
    (NLam 90 (Singleton.neg (raw out v))
      (if test out vals then NApp (NVar 90) nTopProof else
        let failed := find (fun a => negb (test (snd a) vals)) (combine names ins) in
        NApp (NVar (match failed with Some (i,_) => i | None => 0 end)) ident)).
Local Definition pad3 := NArrow (NArrow (NArrow (NSort 0) (NSort 0)) (NSort 0)) (NSort 0).
Local Definition unit3 := NLam 92 (NArrow (NArrow (NSort 0) (NSort 0)) (NSort 0)) (NSort 0).
Fixpoint split_guards (slots:list nat) (ins:list atom) (out:atom)
    (v:nat -> named) (vals:nat -> nat) : named :=
  match slots with
  | [] => leaf ins out vals
  | i::rest =>
    let body w := fold_right NArrow (star out w) (map (fun a => star a w) ins) in
    let motive := NLam 93 F (NArrow pad3 (body (update v i (NVar 93)))) in
    let at_state j := NLam 92 pad3 (split_guards rest ins out (update v i (pt j)) (update vals i j)) in
    napps (NVar (60+i)) (motive :: map at_state [0;1;2] ++ [unit3])
  end.
Definition law arity ins out := let slots := seq 0 arity in
  nlams (flat_map slot slots) (split_guards slots ins out (fun i => NVar (20+i)) (fun _ => 0)).
Local Abbreviation a := (arg 0). Local Abbreviation b := (arg 1).
Local Abbreviation c := (arg 2). Local Abbreviation d := (arg 3).
Definition respects r := law 4 [(eqr,a,b);(eqr,c,d);(r,a,c)] (r,b,d).
Definition laws := [selector_branch 0;unary_closure;binary_closure;
  law 1 [] (eqr,a,a);law 2 [(eqr,a,b)] (eqr,b,a);
  law 3 [(eqr,a,b);(eqr,b,c)] (eqr,a,c);
  law 2 [(eqr,a,b)] (eqr,single a,single b);
  law 4 [(eqr,a,b);(eqr,c,d)] (eqr,join a c,join b d);
  law 3 [] (eqr,join (join a b) c,join a (join b c));
  law 2 [] (eqr,join a b,join b a);law 1 [] (eqr,join a zero,a);
  respects cont;respects propdesc;law 1 [] (cont,a,a);
  law 2 [(cont,a,b)] (propdesc,a,single b);
  law 2 [(propdesc,a,b)] (cont,a,b);
  law 3 [(propdesc,a,b)] (propdesc,a,join b c);
  law 3 [(propdesc,a,c)] (propdesc,a,join b c)].
Definition at_specimen u := Singleton.neg (Singleton.neg
  (napps (tab has) [eval u;pt 1])).
Definition observe_code := nlams [(30,Singleton.raw);(40,Singleton.sub_at Singleton.x Singleton.one)]
    (napps (NVar 40) (data ++ laws)).
Definition observe_type := close (NPi 30 Singleton.raw
  (NArrow (Singleton.sub_at Singleton.x Singleton.one) (at_specimen Singleton.x))) eq_refl.
Definition observe := close observe_code ltac:(vm_compute; reflexivity).
Theorem observe_typed : Typed ε observe observe_type.
Proof. RkCheck.certify_with 256. Qed.
Print Assumptions observe_typed.
