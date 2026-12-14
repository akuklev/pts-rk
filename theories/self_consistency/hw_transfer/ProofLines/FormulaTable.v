(** Immutable formula IDs. Each compound node can read only earlier entries.
    The tree value and signature check are computed once at insertion. *)
From Stdlib Require Import Lists.List Bool.Bool PArith.PArith FSets.FMapPositive.
From Hw Require Import Syntax Theories.
Import ListNotations.
Module Table := PositiveMap.

Inductive node :=
| Leaf (p : formula)
| ImpIds (antecedent consequent : positive)
| NotId (body : positive)
| AllId (body : positive).

Record entry := Entry { shape : node; tree : formula; language : bool }.
Definition arena := Table.t entry.
Definition value (db : arena) i :=
  match Table.find i db with Some e => tree e | None => Eq (Var 0) (Var 0) end.

Definition read_node T (db : arena) n : option (formula * bool) :=
  match n with
  | Leaf p => Some (p, formula_wf T p)
  | ImpIds i j =>
      match Table.find i db, Table.find j db with
      | Some p, Some q => Some (Imp (tree p) (tree q), language p && language q)
      | _, _ => None
      end
  | NotId i =>
      match Table.find i db with
      | Some p => Some (Not (tree p), language p)
      | None => None
      end
  | AllId i =>
      match Table.find i db with
      | Some p => Some (All (tree p), language p)
      | None => None
      end
  end.

Definition coherent T (db : arena) := forall i e, Table.find i db = Some e ->
  read_node T db (shape e) = Some (tree e, language e) /\
  language e = formula_wf T (tree e).
Definition extends (db larger : arena) := forall i e,
  Table.find i db = Some e -> Table.find i larger = Some e.

Lemma read_extends T db larger n pair :
  extends db larger -> read_node T db n = Some pair -> read_node T larger n = Some pair.
Proof.
  intros ext. destruct n; cbn; try tauto;
  repeat match goal with |- context [Table.find ?i db] =>
    let H := fresh "found" in destruct (Table.find i db) as [?e|] eqn:H; try discriminate;
    rewrite (ext _ _ H)
  end; tauto.
Qed.

Lemma read_language T db n p b :
  coherent T db -> read_node T db n = Some (p,b) -> b = formula_wf T p.
Proof.
  intros good. destruct n; cbn;
  repeat match goal with |- context [Table.find ?i db] =>
    let H := fresh "found" in destruct (Table.find i db) as [?e|] eqn:H; try discriminate;
    rewrite (proj2 (good _ _ H))
  end; intros E; inversion E; reflexivity.
Qed.

Definition insert T (db : arena) i n :=
  match Table.find i db, read_node T db n with
  | None, Some (p,b) => Some (Table.add i (Entry n p b) db)
  | _, _ => None
  end.

Lemma insert_coherent T db i n larger :
  coherent T db -> insert T db i n = Some larger -> coherent T larger.
Proof.
  intros good. unfold insert. destruct (Table.find i db) eqn:fresh; [discriminate|].
  destruct (read_node T db n) as [[p b]|] eqn:read; [|discriminate].
  intros E. inversion E; subst larger.
  assert (ext : extends db (Table.add i (Entry n p b) db)).
  { intros j e found. destruct (Pos.eq_dec j i) as [->|ne]; [congruence|].
    now rewrite Table.gso. }
  intros j e found. destruct (Pos.eq_dec j i) as [->|ne].
  - rewrite Table.gss in found. inversion found; subst e. split; cbn.
    + exact (read_extends _ _ _ _ _ ext read).
    + exact (read_language _ _ _ _ _ good read).
  - rewrite Table.gso in found by exact ne. destruct (good j e found) as [old wf].
    split; [exact (read_extends _ _ _ _ _ ext old)|exact wf].
Qed.

Fixpoint build_from T (db : arena) (nodes : list (positive * node)) :=
  match nodes with
  | [] => Some db
  | (i,n)::rest =>
      match insert T db i n with Some larger => build_from T larger rest | None => None end
  end.
Definition build T := build_from T (Table.empty entry).

Theorem build_coherent T nodes db : build T nodes = Some db -> coherent T db.
Proof.
  unfold build. assert (empty : coherent T (Table.empty entry))
    by (intros i e H; rewrite Table.gempty in H; discriminate).
  revert empty. generalize (Table.empty entry) as initial. revert db.
  induction nodes as [|[i n] rest IH]; intros db initial good; cbn.
  - now intros [= <-].
  - destruct (insert T initial i n) eqn:E; [|discriminate].
    apply IH, (insert_coherent _ _ _ _ _ good E).
Qed.

(** Match bounded logical schema shapes against IDs. A reference is a
    literal ID comparison, so it never walks the formula represented by it. *)
Inductive pattern :=
| Ref (i : positive)
| Arrow (p q : pattern)
| Neg (p : pattern)
| ForallP (p : pattern).
Fixpoint instantiate db pat :=
  match pat with
  | Ref i => value db i
  | Arrow p q => Imp (instantiate db p) (instantiate db q)
  | Neg p => Not (instantiate db p)
  | ForallP p => All (instantiate db p)
  end.
Fixpoint matches db pat i :=
  match pat with
  | Ref j => Pos.eqb i j
  | _ =>
    match Table.find i db with
    | Some e =>
        match pat, shape e with
        | Arrow p q, ImpIds a b => matches db p a && matches db q b
        | Neg p, NotId a | ForallP p, AllId a => matches db p a
        | _, _ => false
        end
    | None => false
    end
  end.

Lemma matched_shape T db pat : coherent T db -> forall i,
  matches db pat i = true -> value db i = instantiate db pat.
Proof.
  intro good. induction pat as [j|p Ip q Iq|p Ip|p Ip]; intros i hit.
  - cbn in hit. apply Pos.eqb_eq in hit. now subst.
  - cbn in hit. destruct (Table.find i db) as [[n t b]|] eqn:E; try discriminate.
    destruct n as [|a c| |]; try discriminate. apply andb_true_iff in hit as [hp hq].
    destruct (good _ _ E) as [edge _]. cbn in edge.
    destruct (Table.find a db) eqn:A, (Table.find c db) eqn:C; try discriminate.
    specialize (Ip _ hp). specialize (Iq _ hq). unfold value in *.
    rewrite E. rewrite A in Ip. rewrite C in Iq. inversion edge. cbn in *. congruence.
  - cbn in hit. destruct (Table.find i db) as [[n t b]|] eqn:E; try discriminate.
    destruct n as [| |a|]; try discriminate.
    destruct (good _ _ E) as [edge _]. cbn in edge.
    destruct (Table.find a db) eqn:A; try discriminate.
    specialize (Ip _ hit). unfold value in *. rewrite E. rewrite A in Ip.
    inversion edge; cbn in *; congruence.
  - cbn in hit. destruct (Table.find i db) as [[n t b]|] eqn:E; try discriminate.
    destruct n as [| | |a]; try discriminate.
    destruct (good _ _ E) as [edge _]. cbn in edge.
    destruct (Table.find a db) eqn:A; try discriminate.
    specialize (Ip _ hit). unfold value in *. rewrite E. rewrite A in Ip.
    inversion edge; cbn in *; congruence.
Qed.
