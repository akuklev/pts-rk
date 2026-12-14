(** A six-state instance small enough for flat Wasm replay. It excludes
    the spurious claim Nil(empty)=one while accepting every rule head. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural
 DirectRLogic DirectRFiniteTables DirectRBinaryTables.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectBinder Require Import Shape.
From DirectPremise Require Import Separator Automaton Realization.
Import Core CommonCodes Structural NegativeLogic FiniteTables BinaryTables ListNotations.
Definition bad := claim Nil tip (num 1).
Definition delta i j := match i,j with
 |0,0=>1 |1,0=>2 |0,1=>3 |2,3=>4 |_,_=>5 end.
Lemma bounded i j : delta i j<6.
Proof. destruct i as [|[|[|i]]],j as [|[|[|[|j]]]];cbn;lia. Qed.
Definition meaning t i := match i with
 |0=>t=tip |1=>t=num 1 |2=>t=code Nil |3=>t=fork tip(num 1)
 |4=>t=bad |_=>True end.
Lemma valid t : meaning t(compute 0 delta t).
Proof.
 induction t as [|x X y Y];[reflexivity|]. cbn [compute].
 destruct (compute 0 delta x) as [|[|[|i]]],
 (compute 0 delta y) as [|[|[|[|j]]]];cbn [delta meaning] in *;subst;try reflexivity;exact I.
Qed.
Lemma no_rule r xs : parent r xs<>bad.
Proof. destruct r;cbn [parent schema fill bad claim code goal num instruction binary instr leaf zero v];
 discriminate. Qed.
Definition accept i := negb(Nat.eqb i 4).
Lemma all_rules r xs : accept(compute 0 delta(parent r xs))=true.
Proof.
 unfold accept;apply negb_true_iff,Nat.eqb_neq. intro F.
 pose proof (valid(parent r xs)) as V;rewrite F in V;apply (no_rule r xs);exact V.
Qed.
Definition entries := map (fun i=>flag(accept i))(seq 0 6).
Definition tested t := table_apply(state_at 6 0 delta t)entries.
Lemma computes t : tested t =ᵝ flag(accept(compute 0 delta t)).
Proof.
 unfold tested. etransitivity;[apply table_apply_congruent;apply computed;auto using bounded;lia|].
 rewrite <- (lift_closed_zero (point 6 (compute 0 delta t))).
 etransitivity;[apply point_application;reflexivity|]. unfold entries;rewrite nth_map_seq;[reflexivity|].
 apply within;auto using bounded;lia.
Qed.
Lemma rejects : tested bad =ᵝ Bottom.
Proof. apply computes. Qed.
Lemma accepts_actual : tested(claim Nil tip tip) =ᵝ Top.
Proof. apply computes. Qed.

Local Abbreviation v := NVar.
Definition evaluateN x g := napps(NClosed worker)
 [NClosed(@selector_type 6 0);NClosed(point 6 0);NClosed(binary_table 6 delta);x;g].
Definition booleanN x g := napps(evaluateN x g)(map NClosed entries).
Definition guarded := close (NLam 70 Run.C (NPi 71 (Shape.gen(v 70))(booleanN(v 70)(v 71)))) eq_refl.
Lemma guarded_rank : Typed ε guarded (Arrow Run.cell(𝓤 7)).
Proof. Retained.check_term. Qed.
Lemma cannot_specialize : ~Typed ε guarded (Arrow Run.cell(𝓤 1)).
Proof.
 intros H;pose proof(uniqueness_of_typing _ _ _ _ guarded_rank H) as E.
 apply equiv_Π_inversion in E as [_ E];apply equiv_𝓤_inversion in E;discriminate.
Qed.
Print Assumptions all_rules.
Print Assumptions rejects.
Print Assumptions accepts_actual.
Print Assumptions guarded_rank.
Print Assumptions cannot_specialize.
