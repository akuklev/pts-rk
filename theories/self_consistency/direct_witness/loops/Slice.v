(** For a supplied trace bound, a saturated counter of w+2 states suffices
    on all standard proof numbers. Its final entries are the published
    bounded arithmetic test. The compiler builds a separate term for each w. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural
 DirectRFiniteTables DirectRBinaryTables DirectRLogic.
From DirectWitness Require Import Graph Machine Run Observation.
From DirectBinder Require Import Shape.
From DirectPremise Require Import Automaton Realization.
From DirectLoops Require Import Bound.
Import Core CommonCodes Structural FiniteTables BinaryTables NegativeLogic ListNotations.
Definition width w := S(S w).
Definition next w (_ j:nat) := Nat.min (S j) (S w).
Lemma bounded w i j : next w i j<width w.
Proof. unfold next,width;lia. Qed.
Lemma counted w p : compute 0 (next w)(num p)=Nat.min p (S w).
Proof. induction p;[reflexivity|]. cbn [num compute];rewrite IHp;unfold next;lia. Qed.
Definition entries op w := map(fun i=>flag(accepts(Bound.test op)i w))(seq 0(width w)).
Definition value op w p := table_apply(state_at(width w)0(next w)(num p))(entries op w).
Lemma exact op p w : value op w p =ᵝ flag(accepts(Bound.test op)p w).
Proof.
 unfold value. etransitivity;[apply table_apply_congruent;apply computed;unfold width;try lia;auto using bounded|].
 rewrite counted, <- (lift_closed_zero(point (width w)(Nat.min p(S w)))).
 etransitivity;[apply point_application;unfold entries;rewrite length_map,length_seq;reflexivity|].
 unfold entries;rewrite nth_map_seq by (unfold width;lia).
 destruct (Nat.le_gt_cases p (S w)) as [le|gt];[now rewrite Nat.min_l|rewrite Nat.min_r by lia].
 assert (no:forall i,w<i -> accepts(Bound.test op)i w=false).
 { intros i big;destruct(accepts(Bound.test op)i w) eqn:E;[|reflexivity]. apply input_bound in E;lia. }
 rewrite !no by lia;reflexivity.
Qed.
Lemma rank op w p : Typed ε (value op w p)(𝓤 1).
Proof.
 unfold value. apply table_apply_typed.
 - unfold entries;apply Forall_map,Forall_forall;intros i _;unfold flag;destruct(accepts _ _ _);
   [apply top_formation|apply bottom_in_context].
 - unfold entries;rewrite length_map,length_seq. unfold state_at,run_at.
   pose proof(tApp Automaton.typed (selector_type_formation (width w) ε)) as H.
   change (Typed ε (app worker(selector_type(width w)))(subst (Realization.suffix V0)(selector_type(width w)))) in H.
   rewrite Realization.suffix_subst in H;unfold Realization.suffix in H.
   pose proof(arrow_application _ _ _ _ _ H (point_typed(width w)0)) as Z.
   pose proof(arrow_application _ _ _ _ _ Z (binary_table_typed(width w)(next w))) as N.
   pose proof(tApp N (Run.quote_typed(num p))) as T;rewrite subst_arrow,substitute_shift in T.
   unfold Shape.G in T;rewrite subst_app,subst_closed,subst_V0 in T.
   exact (arrow_application _ _ _ _ _ T (Shape.provided(num p))).
Qed.
(** Package the same table once as a function on a symbolic tree and its
    structural generator. Its two arguments are independent of success. *)
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From DirectWitness Require Import Retained.
Local Abbreviation v := NVar.
Definition lookup op w := FiniteTables.test(entries op w).
Lemma lookup_typed op w : Typed ε (lookup op w)(Arrow(selector_type(width w))(𝓤 1)).
Proof.
 assert (len:length(entries op w)=width w) by (unfold entries;rewrite length_map,length_seq;reflexivity).
 rewrite <- len;apply test_typed. unfold entries;apply Forall_map,Forall_forall;intros i _.
 unfold flag;destruct(accepts _ _ _);[apply top_formation|apply bottom_in_context].
Qed.
Definition result := Π Run.cell(Arrow(Shape.G V0)(𝓤 1)).
Definition params {n} (s:Term nat n) := Arrow s (Arrow(Arrow s(Arrow s s))
 (Arrow(Arrow s(𝓤 1))(lift_closed result))).
Definition template := close(nlams[(20,NSort 1);(21,v 20);(22,nArrow(v 20)(nArrow(v 20)(v 20)));
 (23,nArrow(v 20)(NSort 1));(24,Run.C);(25,Shape.gen(v 24))]
 (NApp(v 23)(napps(NClosed worker)(map v [20;21;22;24;25])))) eq_refl.
Lemma template_typed : Typed ε template (Π (𝓤 1)(params V0)).
Proof. Retained.check_term. Qed.
Definition apply4 {n}(s z f d:Term nat n) := app(app(app(app(lift_closed template)s)z)f)d.
Definition reader op w := apply4(selector_type(width w))(point(width w)0)
 (binary_table(width w)(next w))(lookup op w).
Theorem reader_typed op w : Typed ε (reader op w) result.
Proof.
 pose proof(tApp template_typed(selector_type_formation(width w)ε)) as T.
 change (Typed ε (app template(selector_type(width w)))(subst(params V0)(selector_type(width w)))) in T.
 unfold params in T;rewrite !subst_arrow,!subst_V0,subst_closed,lift_closed_zero in T.
 pose proof(arrow_application _ _ _ _ _ T(point_typed(width w)0)) as Z.
 pose proof(arrow_application _ _ _ _ _ Z(binary_table_typed(width w)(next w))) as B.
 exact(arrow_application _ _ _ _ _ B(lookup_typed op w)).
Qed.
Lemma action (S0 z f d x g:closed_term) : app(app(apply4 S0 z f d)x)g =ᵝ app d(run_at S0 z f x g).
Proof.
 pose (e:=fun i:Fin 7=>nth(Run.number i)[S0;z;f;d;x;g]Run.empty).
 assert(open_beta:let u:=Run.variable in
   app(app(apply4(u 0)(u 1)(u 2)(u 3))(u 4))(u 5) =ᵝ app(u 3)(run_at(u 0)(u 1)(u 2)(u 4)(u 5))).
 { apply(HeadConversionCheck.compare_sound 128);vm_compute;reflexivity. }
 pose proof(replace_equiv e _ _ open_beta) as E.
 unfold apply4,run_at in *;structural_substitution_in E. exact E.
Qed.
Theorem reader_exact op w p : app(app(reader op w)(Run.quote(num p)))(Shape.provide(num p)) =ᵝ
 flag(accepts(Bound.test op)p w).
Proof.
 unfold reader;etransitivity;[apply action|]. etransitivity;[exact (test_beta (entries op w) (state_at(width w)0(next w)(num p)))|exact (exact op p w)].
Qed.
Print Assumptions reader_typed.
Print Assumptions reader_exact.
Print Assumptions exact.
