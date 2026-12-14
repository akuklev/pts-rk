(** Finite queries at premise-index paths in the literal sixteen-rule source.
    Signed application rebuilds a proof tree at the other dependent fibre. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
  ExplicitBinaryProofs ProofBinaryCodec ArithmeticCheckerProgram ArithmeticCheckerMeaning
  ArithmeticCheckerCoverageBase ArithmeticCheckerSubstitutionCoverage ArithmeticCheckerCoverage ArithmeticCheckerSoundness ArithmeticTreeCodes.
Import ListNotations ExplicitRuleCodes.ExplicitRuleCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerCoverageBase.ArithmeticCheckerCoverageBase.
Local Abbreviation enc := ArithmeticCheckerMeaning.enc.
Local Abbreviation node := ExplicitProofChecker.node.

Definition children c : option (instance * list code) :=
  match c with
  | Pair _ (Pair ri ps) =>
      match decode_instance ri,decode_list ps with
      | Some r,Some cs => Some (r,cs) | _,_ => None end
  | _ => None end.
Fixpoint follow (path:list nat) c : option (instance * list code) :=
  match path with
  | [] => children c
  | i::rest => match children c with
    | Some (_,cs) => match nth_error cs i with Some p=>follow rest p | None=>None end
    | None=>None end end.
Lemma node_children r ps : children (node r ps)=Some (r,ps).
Proof. unfold children,ExplicitProofChecker.node;rewrite instance_roundtrip,list_roundtrip;reflexivity. Qed.
Lemma node_child i rest r ps c : nth_error ps i=Some c ->
  follow (i::rest) (node r ps)=follow rest c.
Proof. intro E;cbn [follow];rewrite node_children,E;reflexivity. Qed.

Definition row := (opcode * list nat)%type.
Definition valid (q:row) := computes (fst q) (snd q).
Definition typed_tree j c : row := (Tree,[enc c;enc (encode_judgment j)]).
Definition sub {n} (B:Term nat (S n)) (u:Term nat n) : row :=
  (Substitute,[0;enc (encode_term u);enc (encode_term B);enc (encode_term (subst B u))]).
Lemma sub_valid n B u : valid (@sub n B u).
Proof. apply ArithmeticCheckerSubstitutionCoverage.typed_substitution_coverage. Qed.
Definition connected js cs := Forall2 (fun j c=>valid (typed_tree j c)) js cs.
Lemma forest r cs : connected (premises r) cs -> valid (typed_tree (conclusion r) (node r cs)).
Proof. intro H;apply ArithmeticCheckerCoverage.node_coverage,ArithmeticCheckerCoverage.children_coverage,H. Qed.

Definition flip {n} (G:Ctx nat n) x y A c := node (RSymmetry G x y A) [c].
Lemma flip_valid n G x y A c : valid (typed_tree (@EqualityJudgment n G x y A) c) ->
  valid (typed_tree (EqualityJudgment G y x A) (flip G x y A c)).
Proof. intro H;apply (forest (RSymmetry G x y A));constructor;[exact H|constructor]. Qed.
Definition other_tree {n} (G:Ctx nat n) A B f g u v p q :=
  flip G (app g v) (app f u) (subst B v)
    (node (RApplicationEquality G A B g f v u) [flip G f g (Π A B) p;flip G u v A q]).
Definition other {n} (G:Ctx nat n) A B f g u v p q :=
  typed_tree (EqualityJudgment G (app f u) (app g v) (subst B v))
    (other_tree G A B f g u v p q).
Theorem other_valid n G A B f g u v p q :
  valid (typed_tree (@EqualityJudgment n G f g (Π A B)) p) ->
  valid (typed_tree (EqualityJudgment G u v A) q) ->
  valid (other G A B f g u v p q).
Proof. intros F U;apply flip_valid,(forest (RApplicationEquality G A B g f v u)).
  constructor;[apply flip_valid,F|constructor;[apply flip_valid,U|constructor]]. Qed.

Definition child_rows js cs := map (fun jc=>typed_tree (fst jc) (snd jc)) (combine js cs).
Definition demands r cs : list row :=
  match r with
  | RApplication G A B f u => sub B u :: child_rows (premises r) cs
  | RBeta G A B t u a b => sub B u :: sub t u :: child_rows (premises r) cs
  | RApplicationEquality G A B f g u v =>
      sub B u :: sub B v :: (match cs with [p;q] => [other G A B f g u v p q] | _ => [] end)
        ++ child_rows (premises r) cs
  | _ => [] end.
Lemma children_valid js cs : connected js cs -> Forall valid (child_rows js cs).
Proof. induction 1;cbn [child_rows combine map];constructor;assumption. Qed.
Lemma demands_valid r cs : connected (premises r) cs -> Forall valid (demands r cs).
Proof.
  intro H;destruct r;cbn [demands];try constructor;try apply sub_valid;try apply children_valid,H.
  - constructor;[apply sub_valid|apply children_valid,H].
  - constructor;[apply sub_valid|];apply Forall_app;split;[|apply children_valid,H].
    destruct cs as [|p [|q [|x tail]]];try constructor.
    inversion H;subst;match goal with K:Forall2 _ _ [q] |- _ => inversion K;subst end.
    apply other_valid;assumption.
    constructor.
Qed.
Lemma children_checked fuel c r cs : ExplicitProofChecker.check_tree fuel c=true ->
  children c=Some (r,cs) ->
  Forall2 (fun j p=>ExplicitProofChecker.claim p=encode_judgment j /\
    ExplicitProofChecker.check_tree (Nat.pred fuel) p=true) (premises r) cs.
Proof.
  destruct fuel as [|k];[discriminate|];destruct c as [t|j [t|i ps]];try discriminate.
  unfold children;cbn [ExplicitProofChecker.check_tree];
  destruct (decode_instance i), (decode_list ps);try discriminate.
  intros H N;injection N as <- <-.
  apply ExplicitProofChecker.children_spec;apply andb_true_iff in H;tauto.
Qed.
Lemma checked_path path : forall fuel c r cs, ExplicitProofChecker.check_tree fuel c=true ->
  follow path c=Some (r,cs) -> connected (premises r) cs.
Proof.
  induction path as [|i path IH];intros fuel c r cs H F;cbn [follow] in F.
  - pose proof (children_checked _ _ _ _ H F) as C;clear F;induction C as [|j p js ps [E K] _ D].
    + constructor.
    + constructor;[|exact D]. unfold valid,typed_tree;cbn [fst snd];rewrite <-E; eapply ArithmeticCheckerCoverage.tree_coverage;exact K.
  - destruct (children c) as [[k ps]|] eqn:C;[|discriminate].
    destruct (nth_error ps i) as [p|] eqn:N;[|discriminate].
    apply (IH (Nat.pred fuel) p);[|exact F].
    pose proof (children_checked _ _ _ _ H C) as K.
    apply nth_error_In in N;clear -K N;induction K;[contradiction|].
    destruct N as [<-|N];[tauto|auto].
Qed.

Definition at_path c p := match follow p c with Some (r,cs)=>demands r cs|None=>[] end.
Definition table c paths := flat_map (fun p=>map (pair p) (at_path c p)) paths.
Lemma table_spec c paths p q : In (p,q) (table c paths) <-> In p paths /\ In q (at_path c p).
Proof.
  unfold table;rewrite in_flat_map;split.
  - intros [a [I E]];apply in_map_iff in E as [s [K H]];inversion K;subst;auto.
  - intros [I H];exists p;split;[exact I|now apply in_map].
Qed.
Lemma table_append c xs ys : table c (xs++ys)=table c xs++table c ys.
Proof. apply flat_map_app. Qed.
Theorem table_valid c paths : ExplicitProofChecker.check c=true -> forall p q,
  In (p,q) (table c paths) -> valid q.
Proof. intros H p q [_ I]%table_spec;unfold at_path in I;destruct (follow p c) as [[r cs]|] eqn:F;[|contradiction].
  exact (proj1 (Forall_forall _ _) (demands_valid _ _ (checked_path _ _ _ _ _ H F)) q I). Qed.
Print Assumptions other_valid.
Print Assumptions checked_path.
Print Assumptions table_valid.

(** The typed-application site already supplies the four beta children when its
    operator premise is the literal matching lambda introduction. *)
Theorem source_redex n (G:Ctx nat n) A B t u a b dom fam body arg fuel
    (H:ExplicitProofChecker.check_tree fuel
      (node (RApplication G A B (lam A t) u)
        [node (RLambda G A B t a b) [dom;fam;body];arg])=true) :
    valid (typed_tree (EqualityJudgment G (app (lam A t) u) (subst t u) (subst B u))
      (node (RBeta G A B t u a b) [dom;fam;body;arg])).
Proof.
  assert (F:follow [0] (node (RApplication G A B (lam A t) u)
      [node (RLambda G A B t a b) [dom;fam;body];arg])=Some (RLambda G A B t a b,[dom;fam;body])).
  { cbn [follow];rewrite node_children;cbn [nth_error];apply node_children. }
  pose proof (checked_path [0] fuel _ _ _ H F) as L.
  pose proof (checked_path [] fuel _ _ _ H (node_children _ _)) as R.
  cbn [premises] in L,R.
  apply (forest (RBeta G A B t u a b)).
  repeat match goal with X : connected _ _ |- _ => unfold connected in X end.
  repeat match goal with X:Forall2 _ (_::_) (_::_) |- _ => inversion X;subst;clear X end.
  repeat constructor;assumption.
Qed.
Print Assumptions source_redex.

(** Enumerate all successfully decoded occurrence paths of length below k.
    Failed selections have no demand rows. *)
Fixpoint paths k c : list (list nat) :=
  match k with
  | 0=>[]
  | S h=>match children c with
    | None=>[]
    | Some (_,cs)=> []::flat_map (fun i=>match nth_error cs i with
        | Some d=>map (List.cons i) (paths h d) | None=>[] end) (seq 0 (length cs))
    end end.
Theorem paths_exact k : forall c p, In p (paths k c) <->
    length p<k /\ exists r cs,follow p c=Some (r,cs).
Proof.
  induction k as [|k IH];intros c p;[cbn [paths In];split;[tauto|intros [L _];lia]|].
  cbn [paths];destruct (children c) as [[r cs]|] eqn:C.
  - destruct p as [|i p].
    + split;[intro;split;[cbn;lia|exists r,cs;exact C]|now left].
    + cbn [In follow length];rewrite C,in_flat_map;split.
      * intros [E|[j [J P]]];[discriminate|]. destruct (nth_error cs j) as [d|] eqn:D;[|contradiction].
        apply in_map_iff in P as [q [E P]];inversion E;subst.
        apply IH in P as [L F];split;[lia|rewrite D;exact F].
      * intros [L F];right;exists i;destruct (nth_error cs i) as [d|] eqn:D.
        -- split;[apply in_seq;split;[lia|apply nth_error_Some;congruence]|].
           apply in_map,IH;split;[lia|exact F].
        -- destruct F as [? [? F]];discriminate.
  - split;[contradiction|]. intros [_ [r [cs F]]];destruct p;cbn [follow] in F;rewrite C in F;discriminate.
Qed.
Print Assumptions paths_exact.

Lemma tree_checked j c : valid (typed_tree j c) -> ExplicitProofChecker.check c=true.
Proof.
  intro H;pose proof (ArithmeticCheckerSoundness.opcode_sound Tree [enc c;enc (encode_judgment j)] H) as K.
  destruct K as [k [d [E [_ Q]]]];pose proof (ArithmeticTreeCodes.encode_injective d c E) as DC;subst d.
  apply (proj2 Q);reflexivity.
Qed.

(** One genuine transition at a typed application. The operator stays put
    and the selected operand contracts a literal typed redex. Both resulting
    signed classifiers and the fresh family substitution are demanded. *)
Local Opaque ArithmeticCheckerCoverageBase.computes ArithmeticCheckerMeaning.enc.
Lemma refl_valid n G f T p : valid (typed_tree (@TypingJudgment n G f T) p) ->
    valid (typed_tree (EqualityJudgment G f f T) (node (RReflexivity G f T) [p])).
Proof. intro F;apply (forest (RReflexivity G f T) [p]);constructor;[exact F|constructor]. Qed.
Section OperandStep.
Context {n} (G:Ctx nat n) (B:Term nat (S n)) (f D:Term nat n)
   (C t:Term nat (S n)) (x:Term nat n) (a b:nat) (fn dom fam body arg:code).
Let A:=subst C x.
Let u:=app (lam D t) x.
Let v:=subst t x.
Let cf:=node (RReflexivity G f (Π A B)) [fn].
Let cu:=node (RBeta G D C t x a b) [dom;fam;body;arg].
Definition operand_source:=node (RApplication G D C (lam D t) x)
  [node (RLambda G D C t a b) [dom;fam;body];arg].
Definition old_signed:=typed_tree (EqualityJudgment G (app f u) (app f v) (subst B u))
  (node (RApplicationEquality G A B f f u v) [cf;cu]).
Definition operand_step_rows:=
  [sub t x;sub B u;sub B v;old_signed;other G A B f f u v cf cu].
Theorem operand_step root path (checked:ExplicitProofChecker.check root=true)
  (site:follow path root=Some (RApplication G A B f u,[fn;operand_source]))
  : Forall valid operand_step_rows.
Proof.
  pose proof (checked_path _ _ _ _ _ checked site) as K;cbn [premises] in K;unfold connected in K.
  inversion K as [|? ? ? ? F tail];subst.
  inversion tail as [|? ? ? ? U rest];subst.
  pose proof (source_redex _ G D C t x a b dom fam body arg _ (tree_checked _ _ U)) as red.
  assert (op:valid (typed_tree (EqualityJudgment G f f (Π (subst C x) B)) cf)).
  { exact (refl_valid n G f (Π A B) fn F). }
  unfold operand_step_rows;repeat (constructor;[apply sub_valid|]).
  constructor.
  - apply (forest (RApplicationEquality G A B f f u v) [cf;cu]);constructor;[exact op|constructor;[exact red|constructor]].
  - constructor;[exact (other_valid _ G A B f f u v cf cu op red)|constructor].
Qed.
End OperandStep.
Print Assumptions tree_checked.
Print Assumptions operand_step.
