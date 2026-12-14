(** Residual R syntax with scoped formula inputs. Domains and both arguments
    of a relation are explicit at every object-language binder. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From UniformLogic Require Branch Replay.
From RankCountermodel Require Certificate.
From ProofSpecific Require Target.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.

Record fields := Fields { admission : formula 1; equality : formula 2;
                           membership : formula 2 }.
Definition one {n} (p : formula 1) (x : term n) :=
  fsubst (fin_match x (fun _ => zero)) p.
Definition two {n} (p : formula 2) (x y : term n) :=
  fsubst (fin_match x (fin_match y (fun _ => zero))) p.
Local Notation fresh := (variable fzero).
Definition lift_env {n} (env : nat -> term n) i := trename fsucc (env i).

(** The graph has input in slot 0 and output in slot 1. *)
Fixpoint value (f : fields) (graph : formula 2) (t : H.term) {n}
    (env : nat -> term n) (result : term n) : formula n :=
  match t with
  | H.Var i => two (equality f) (env i) result
  | H.Fn1 0 (H.Var i) => two graph (env i) result
  | H.Fn1 0 a => existential (conjunction (one (admission f) fresh)
      (conjunction (value f graph a (lift_env env) fresh)
                   (two graph fresh (trename fsucc result))))
  | _ => falsity
  end.

Definition relation f graph {n} (env : nat -> term n) (p : formula 2) a b :=
  match a, b with
  | H.Var i, H.Var j => two p (env i) (env j)
  | H.Var i, t => existential (conjunction (one (admission f) fresh)
      (conjunction (value f graph t (lift_env env) fresh)
                   (two p (trename fsucc (env i)) fresh)))
  | t, H.Var j => existential (conjunction (one (admission f) fresh)
      (conjunction (value f graph t (lift_env env) fresh)
                   (two p fresh (trename fsucc (env j)))))
  | t, u =>
      let next := lift_env (lift_env env) in
      let left := variable (fsucc fzero) in
      existential (conjunction (one (admission f) fresh)
        (existential (conjunction (one (admission f) fresh)
          (conjunction (value f graph t next left)
            (conjunction (value f graph u next fresh) (two p left fresh))))))
  end.

Definition scheme f graph := Branch.Scheme (fun n => @one n (admission f))
  (fun n env a =>
    match a with
    | H.Eq t u => relation f graph env (equality f) t u
    | H.Rel2 0 t u => relation f graph env (membership f) t u
    | _ => falsity
    end).

Lemma graph_unused f g h p (ok : Target.field_only p = true) :
  forall n (env : nat -> term n),
    Branch.translate (scheme f g) env p = Branch.translate (scheme f h) env p.
Proof.
 induction p as [a b|r a|[|r] a b|r a b c|a ia b ib|a ia|a ia];
   intros n env; cbn [Target.field_only] in ok; try discriminate.
 - destruct a,b; try discriminate; reflexivity.
 - destruct a,b; try discriminate; reflexivity.
 - apply andb_true_iff in ok as [ha hb]. cbn [Branch.translate]; now rewrite (ia ha), (ib hb).
 - cbn [Branch.translate]; now rewrite (ia ok).
 - cbn [Branch.translate]; now rewrite (ia ok).
Qed.

Theorem target_graph_unused f g h n (env : nat -> term n) :
  Branch.translate (scheme f g) env Target.target =
  Branch.translate (scheme f h) env Target.target.
Proof. exact (graph_unused f g h _ Target.target_fields n env). Qed.

Theorem hierarchy_atom f g n (env : nat -> term n) a b :
  Branch.translate (scheme f g) env (Theories.mem (H.Var b) (Theories.vh (H.Var a))) =
  existential (conjunction (one (admission f) fresh)
    (conjunction (two g (trename fsucc (env a)) fresh)
                 (two (membership f) (trename fsucc (env b)) fresh))).
Proof. reflexivity. Qed.

Theorem reached_leaf f g n (env : nat -> term n) context :
  let I := scheme f g in
  Replay.needed I Certificate.lines n env context =
  derives (Replay.extend I (Replay.extend I context))
    (Branch.translate I (Branch.bind (Branch.bind env)) Certificate.law).
Proof. reflexivity. Qed.

Theorem specimen f g n (env : nat -> term n) context
    (paid : let I := scheme f g in
      derives (Replay.extend I (Replay.extend I context))
        (Branch.translate I (Branch.bind (Branch.bind env)) Certificate.law)) :
  derives context (Branch.translate (scheme f g) env Certificate.claim).
Proof.
 exact (Replay.from_lines _ _ _ _ (proj1 Certificate.accepted) n env context paid).
Qed.

Print Assumptions target_graph_unused.
Print Assumptions hierarchy_atom.
Print Assumptions reached_leaf.
Print Assumptions specimen.
