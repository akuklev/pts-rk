(** Compact axiom parameters. Four logical schemata have constant-size
    shape checks; each successful lookup implies the original axiom lookup. *)
From Stdlib Require Import Bool.Bool PArith.PArith.
From Hw Require Import Syntax Theories.
From ProofLines Require Import FormulaTable.

Inductive schema :=
| K (p q : positive)
| SRule (p q r : positive)
| Classical (p q : positive)
| AllDistribution (p q : positive).

Definition schema_tag db s :=
  let f := value db in
  match s with
  | K p q => LK (f p) (f q)
  | SRule p q r => LS (f p) (f q) (f r)
  | Classical p q => LC (f p) (f q)
  | AllDistribution p q => LAllDist (f p) (f q)
  end.

Definition schema_shape s :=
  match s with
  | K p q => Arrow (Ref p) (Arrow (Ref q) (Ref p))
  | SRule p q r => Arrow (Arrow (Ref p) (Arrow (Ref q) (Ref r)))
                         (Arrow (Arrow (Ref p) (Ref q)) (Arrow (Ref p) (Ref r)))
  | Classical p q => Arrow (Arrow (Neg (Ref p)) (Neg (Ref q))) (Arrow (Ref q) (Ref p))
  | AllDistribution p q => Arrow (ForallP (Arrow (Ref p) (Ref q)))
                                 (Arrow (ForallP (Ref p)) (ForallP (Ref q)))
  end.

Lemma schema_raw T db s :
  raw_axiom T (schema_tag db s) = Some (instantiate db (schema_shape s)).
Proof. destruct s; reflexivity. Qed.

(** The remaining formula-bearing tags can also use IDs. A literal tag
    admits every constructor of the original format. *)
Inductive axref :=
| Schema (s : schema)
| LiteralTag (a : axiom_tag)
| Vacuous (p : positive)
| InstantiateAt (p : positive) (t : term)
| InductionAt (p : positive)
| SeparationAt (t : term) (p : positive).

Definition original_tag db a :=
  match a with
  | Schema s => schema_tag db s
  | LiteralTag tag => tag
  | Vacuous p => LVacuous (value db p)
  | InstantiateAt p t => LInstantiate (value db p) t
  | InductionAt p => EAInd (value db p)
  | SeparationAt t p => HSep t (value db p)
  end.

Definition parameter_present (db : arena) a :=
  match a with
  | Vacuous i | InstantiateAt i _ | InductionAt i | SeparationAt _ i =>
      match Table.find i db with Some _ => true | None => false end
  | _ => true
  end.

Definition literal_ok T db a (e : entry) :=
  if parameter_present db a then
    match axiom_formula T (original_tag db a) with
    | Some p => formula_eqb p (tree e)
    | None => false
    end
  else false.

Lemma literal_lookup T db a e : literal_ok T db a e = true ->
  axiom_formula T (original_tag db a) = Some (tree e).
Proof.
  unfold literal_ok. destruct (parameter_present db a); [|discriminate].
  destruct (axiom_formula T (original_tag db a)); [|discriminate].
  intro hit. apply formula_eqb_eq in hit. now subst.
Qed.

Definition axiom_ok T db i a :=
  match Table.find i db with
  | None => false
  | Some e =>
      match a with
      | Schema s => language e && matches db (schema_shape s) i
      | _ => literal_ok T db a e
      end
  end.

Theorem axiom_lookup_agrees T db i a :
  coherent T db -> axiom_ok T db i a = true ->
  axiom_formula T (original_tag db a) = Some (value db i).
Proof.
  intros good. unfold axiom_ok. destruct (Table.find i db) as [e|] eqn:E; [|discriminate].
  destruct a as [s|tag|p|p t|p|t p]; try (unfold value at 1; rewrite E; apply literal_lookup).
  intros H. apply andb_true_iff in H as [wf hit].
  pose proof (matched_shape T db _ good i hit) as exact_shape.
  unfold original_tag, axiom_formula. rewrite schema_raw, <- exact_shape.
  unfold value. rewrite E. unfold guard. rewrite <- (proj2 (good _ _ E)), wf. reflexivity.
Qed.
