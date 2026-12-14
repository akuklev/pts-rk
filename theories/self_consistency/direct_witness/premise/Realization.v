(** Compile the finite tests into original annotated PTS terms. The final
    table entry is a type at U1, either the inhabited Top or closed Bottom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural
 DirectRLogic DirectRFiniteTables DirectRBinaryTables.
From DirectWitness Require Import Run Machine Graph.
From DirectBinder Require Import Shape.
From DirectPremise Require Import Separator Patterns Automaton.
Import Core CommonCodes Structural NegativeLogic FiniteTables BinaryTables ListNotations.
Local Infix "◁" := subst (at level 45, left associativity).
Fixpoint encode s := match s:list bool with
 | []=>0 | b::rest=>if b then S(2*encode rest) else 2*encode rest end.
Fixpoint decode n i := match n with
 | 0=>[] | S k=> Nat.odd i :: decode k (Nat.div2 i) end.
Lemma roundtrip s : decode(length s)(encode s)=s.
Proof.
 induction s as [|b s IH];[reflexivity|]. destruct b;cbn [length encode decode].
 - rewrite Nat.odd_succ,Nat.even_mul,Nat.div2_succ_double,IH;reflexivity.
 - rewrite Nat.odd_mul,Nat.div2_double,IH;reflexivity.
Qed.
Lemma fits_state s : encode s<2^(length s).
Proof. induction s as [|b s IH];[cbn;lia|]. destruct b;cbn [length encode Nat.pow];lia. Qed.
Definition width (ps:list Patterns.pat) := 2^length ps.
Definition delta ps i j := encode(join ps (decode(length ps)i)(decode(length ps)j)).
Definition z ps := encode(leaf ps).
Lemma initial ps : z ps<width ps.
Proof. unfold z,width;pose proof(fits_state(leaf ps)) as H;unfold leaf,represent in H;now rewrite length_map in H. Qed.
Lemma bounded ps i j : delta ps i j<width ps.
Proof. unfold delta,width;pose proof(fits_state(join ps (decode(length ps)i)(decode(length ps)j))) as H;
 unfold join in H;now rewrite length_map in H. Qed.
Lemma fold_size ps t : length(fold ps t)=length ps.
Proof. destruct t;apply length_map. Qed.
Lemma indices ps t : compute(z ps)(delta ps)t=encode(fold ps t).
Proof.
 induction t;[reflexivity|]. cbn [compute fold]. rewrite IHt1,IHt2.
 unfold delta. rewrite <-(fold_size ps t1) at 1;rewrite roundtrip.
 rewrite <-(fold_size ps t2) at 1;rewrite roundtrip;reflexivity.
Qed.
Definition flag b := if b:bool then Top else Bottom.
Definition answers log := let ps:=patterns log in map (fun i=>flag(decide log(decode(length ps)i))) (seq 0(width ps)).
Definition state_term log t := let ps:=patterns log in state_at(width ps)(z ps)(delta ps)t.
Definition result log t := table_apply(state_term log t)(answers log).
Theorem reads log t : result log t =ᵝ flag(decide log(fold(patterns log)t)).
Proof.
 set (ps:=patterns log). unfold result,state_term;fold ps.
 etransitivity;[apply table_apply_congruent;apply computed;auto using initial,bounded|].
 rewrite indices. rewrite <- (lift_closed_zero (point (width ps)(encode(fold ps t)))).
 etransitivity;[apply point_application;unfold answers;now rewrite length_map,length_seq|].
 unfold answers;fold ps. rewrite nth_map_seq.
 - rewrite <-(fold_size ps t),roundtrip;reflexivity.
 - unfold width;rewrite <-(fold_size ps t);apply fits_state.
Qed.
Definition suffix {n} (s:Term nat n) :=
 Arrow s (Arrow (Arrow s (Arrow s s)) (Π Run.cell_at (Arrow (Shape.G V0)(shift s)))).
Lemma suffix_subst s : suffix V0 ◁ s = @suffix 0 s.
Proof.
 unfold suffix. rewrite !subst_arrow. unfold subst at 1.
 change (Arrow s (Arrow (Arrow s (Arrow s s)) ((Π Run.cell_at (Arrow (Shape.G V0)(shift V0))) ◁ s))=suffix s).
 unfold suffix,subst;rewrite replace_product,replace_arrow,replace_shift;unfold Run.cell_at;rewrite !replace_lift_closed.
 unfold Shape.G;rewrite replace_application,replace_lift_closed;reflexivity.
Qed.
Lemma state_sorted log t : Typed ε (state_term log t) (selector_type(width(patterns log))).
Proof.
 set (ps:=patterns log). pose (q:=width ps).
 assert (sort:Typed ε (selector_type q) (𝓤 1)).
 { unfold q,width. pose proof (selector_type_formation (2^length ps) ε) as S.
   destruct (2^length ps) eqn:N;[exfalso;pose proof (initial ps);unfold width in *;lia|exact S]. }
 pose proof (tApp Automaton.typed sort) as H.
 change (Typed ε (app worker(selector_type q)) (suffix V0 ◁ selector_type q)) in H.
 rewrite suffix_subst in H;unfold suffix in H.
 pose proof (arrow_application _ _ _ _ _ H (point_typed q(z ps))) as I.
 pose proof (arrow_application _ _ _ _ _ I (binary_table_typed q(delta ps))) as B.
 pose proof (tApp B (quote_typed t)) as X.
 rewrite subst_arrow,substitute_shift in X. unfold Shape.G in X;rewrite subst_app,subst_closed,subst_V0 in X.
 exact (arrow_application _ _ _ _ _ X (Shape.provided t)).
Qed.
Theorem sorted log t : Typed ε (result log t) (𝓤 1).
Proof.
 unfold result;apply table_apply_typed.
 - unfold answers;apply Forall_map,Forall_forall;intros i _;unfold flag;destruct(decide _ _);
   [apply top_formation|apply bottom_in_context].
 - unfold answers;rewrite length_map,length_seq;apply state_sorted.
Qed.
Theorem exact_run p x : {log:list step | forall y, result log (claim p x y) =ᵝ
    flag(Dictionary.equal y (run p x))}.
Proof.
 destruct (separates p x) as [log [laws correct]]. exists log;intro y.
 etransitivity;[apply reads|]. unfold claim. rewrite recognized. fold(claim p x y).
 assert (E:finite_test log (claim p x y)=Dictionary.equal y (run p x)).
 { apply Bool.eq_true_iff_eq;rewrite correct,Separator.equality;reflexivity. }
 now rewrite E.
Defined.
Print Assumptions sorted.
Print Assumptions exact_run.
