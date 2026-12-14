From Stdlib Require Import List PeanoNat.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk Require Import Reduction Congruence DefEq AbstractRewriting.
From PTSrk.MM0Compiler.Explicit Require Import Scoped.
From PTSrk.MM0Compiler.Explicit Require Conversion ConversionMachine Sharing.
Import ListNotations.

(** A witness consists only of syntax, references, and freshness tests. The
    interpretation supplies arbitrary PTS terms for the primitive operators. *)
Section Interpretation.
Variable b:nat.
Variables car op:nat->Term nat b.
Variable ds:nat->list nat.
Variable F:nat->family b.
Variable es:nat->expr.
Local Abbreviation val := (read b car op ds F).
Definition eqn_at a z := Conversion.equivalent b car op ds F (es a) (es z).

Inductive unfolds (a m:nat) : Prop :=
| expand body args l r (dependencies:nat->list nat) (result:list nat) (private:nat->bool) (known:nat->Prop) :
    es a=instance l args body -> es m=instance r args body ->
    (forall i, In i (Conversion.names body) -> known i) ->
    (forall i, Conversion.free dependencies body i -> In i result) ->
    (forall i, In i result -> private i=false) ->
    (forall i, known i -> private i=false -> l i=r i) ->
    (forall i j, known i -> known j -> private i=true -> l i=l j -> i=j) ->
    (forall i j, known i -> known j -> private i=true -> r i=r j -> i=j) ->
    (forall i k x, known i -> private i=true -> In x (uses ds (args k)) -> l i<>x /\ r i<>x) ->
    unfolds a m.
Lemma unfold_step a m : unfolds a m -> eqn_at a m.
Proof.
  destruct 1 as [body args l r deps result priv known A B K bound public fixed L R apart].
  intros n s rho. rewrite A,B.
  assert (E:val (instance l args body) s rho=val (instance r args body) s rho).
  { eapply (Conversion.unfold_fresh b car op ds F l r args priv known); eauto.
    - intros i k x Kp P X; apply (apart i k x Kp P),Conversion.free_occurs,X.
    - intros; apply public,bound,Conversion.free_atom; auto. }
  rewrite E; reflexivity.
Qed.

Inductive operands (a z:nat) (ps:list ConversionMachine.pair) : Prop :=
| within body ren xs ys :
    es a=instance ren xs body -> es z=instance ren ys body ->
    (forall k, xs k=ys k \/ exists i j, In (i,j) ps /\ xs k=es i /\ ys k=es j) ->
    operands a z ps.
Lemma congruence_step a z ps : operands a z ps -> Forall (ConversionMachine.holds eqn_at) ps -> eqn_at a z.
Proof. intros [body ren xs ys A Z slots] H. unfold eqn_at; rewrite A,Z; apply Conversion.congruent_template.
  intro k; destruct (slots k) as [E|[i [j [I [L R]]]]].
  - rewrite E; intros n s rho; reflexivity.
  - rewrite L,R; exact ((proj1 (Forall_forall _ _) H) (i,j) I).
Qed.

Variables (children:nat->nat->option (list ConversionMachine.pair)) (matches:nat->nat->bool).
Hypotheses (parts:forall a z ps, children a z=Some ps -> operands a z ps)
           (expands:forall a m, matches a m=true -> unfolds a m).
Theorem replay cs a z h :
  ConversionMachine.run children matches cs [ConversionMachine.owed (a,z);ConversionMachine.ticket (a,z)] []=Some ([ConversionMachine.ticket (a,z)],h) ->
  eqn_at a z.
Proof.
  apply (ConversionMachine.discharged children matches eqn_at).
  - intros i n s rho; reflexivity.
  - intros i j E n s rho; symmetry; apply E.
  - intros i j k X Y n s rho; transitivity (val (es j) s rho); [apply X|apply Y].
  - intros; eapply congruence_step; eauto.
  - intros; apply unfold_step,expands; auto.
Qed.

Theorem replay_adapter cs a z h n (s:sub b n) rho (G:Ctx nat n) (Pr:Term nat n) i j :
  ConversionMachine.run children matches cs [ConversionMachine.owed (a,z);ConversionMachine.ticket (a,z)] []=Some ([ConversionMachine.ticket (a,z)],h) ->
  let A:=app Pr (val (es a) s rho) in let B:=app Pr (val (es z) s rho) in
  @typ nat RankSorts n G A (𝓤 i) -> @typ nat RankSorts n G B (𝓤 j) ->
  @typ nat RankSorts n G (lam A (var fzero)) (Sharing.arr A B).
Proof. cbn zeta; intros R HA HB; apply (Conversion.transport_arrow G _ _ i j); auto.
  apply app_cong_r; exact (replay cs a z h R n s rho). Qed.
End Interpretation.
Print Assumptions unfold_step.
Print Assumptions congruence_step.
Print Assumptions replay.
Print Assumptions replay_adapter.
