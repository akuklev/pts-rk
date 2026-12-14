(** The literal closed rank-nine term can instantiate Good.  Reading its
    relation variables as bounded-definable binary predicates gives the
    separating arithmetic motive on the stream model. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFunctionalCases.
From Hw Require Import Theories EARelationalSemantics EARelationalModelLaws HSetSemantics.
From Pi1Models Require Import Arithmetic Model TowerCut.
From Pi1Models Require Product Filter.
From Pi1Reflection Require Guard Motive.
From Pi1Stages Require TowerMotive.
From Pi1Limits Require ClosureLanguage ClosureTerms ClosureReadback ClosureTower.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes.
Unset Implicit Arguments.

Theorem instantiate {n} (G:Ctx nat n) d x
 (parameter:Typed G d(lift_closed Domain))(number:Typed G x(lift_closed Domain))
 (good:NegativeLogic.inhabited G(GoodAt x)):
 NegativeLogic.inhabited G(FunctionalCases.induction_result
    (app(lift_closed Motive.abstraction)(TowerMotive.at_graph(lift_closed ClosureTerms.graph)d))x).
Proof. apply TowerMotive.use_at_good;auto using lift_closed_typed,ClosureTerms.graph_typed. Qed.

Definition valuation (h y:carrier) i:=match i with 0=>h|1=>y|_=>number 0 end.
Definition graph_at (h y:carrier):=ClosureLanguage.interpret (number 0) (unary 0)
  (binary 0) (ClosureTower.bounded_binary model) (valuation h y)
  (fun _ _ _=>False) ClosureTerms.source.
Definition induction_test x:=forall y h:carrier,
 TowerMotive.tests (er_order model) (binary 0) graph_at
   (fun P Q:Prop=>P->Q) (fun P:Prop=>~P) diagonal x y h.

Lemma at_source (classic:h_classical) h y :graph_at h y <->
 EANativeTowerSemantics.ent_bounded_tower model h y.
Proof.
 change(ClosureLanguage.iterate (number 0)(unary 0)(binary 0)(ClosureTower.bounded_binary model) h y <-> EANativeTowerSemantics.ent_bounded_tower model h y).
 refine(ClosureReadback.tower_read model (ea classic) (number 0)(unary 0)(binary 0) _ _ _ classic h y).
 - apply Filter.all;reflexivity.
 - intro i;apply Filter.all;reflexivity.
 - intros i j;apply Filter.all;reflexivity.
Qed.
Lemma arithmetic_reading (classic:h_classical) x:induction_test x <-> Product.selected x.
Proof.
 unfold induction_test,TowerMotive.tests,Product.selected,Product.motive,Product.matrix.
 
 split;intros all y h;
 set(rho:=er_extend model h(er_extend model y(er_extend model x(fun _=>diagonal)))).
 all: pose proof(er_var_eval model algebra rho 0)as hterm;
      pose proof(er_var_eval model algebra rho 3)as dterm;
      pose proof(er_var_eval model algebra rho 2)as xterm;
      pose proof(er_var_eval model algebra rho 1)as yterm.
 all: assert(total:er_term_denote model rho(add(Hw.Syntax.Var 0)(Hw.Syntax.Var 2))(binary 0 h x)) by
       (eapply er_fn2_eval;[exact hterm|exact xterm|apply Filter.all;reflexivity]).
 all: pose proof(er_le_values model algebra rho _ _ _ _ hterm dterm)as left;
      pose proof(er_le_values model algebra rho _ _ _ _ dterm total)as right;
      pose proof(EANativeTowerSemantics.ent_bounded_tower_denote model classic (ea classic)
         rho _ _ _ _ hterm yterm)as tower.
 - intros hle dle has;apply(all y h (proj1 left hle)(proj1 right dle)),
      (proj2(at_source classic h y)),(proj1 tower),has.
 - intros hle dle has;apply(all y h (proj2 left hle)(proj2 right dle)),
      (proj2 tower),(proj1(at_source classic h y)),has.
Qed.

Theorem distinguishes (classic:h_classical) :
 (forall x,induction_test x <-> Guard.standard model x) /\ inside half /\ ~induction_test half.
Proof.
 assert(same:forall x,induction_test x <-> Guard.standard model x) by
   (intro x;rewrite arithmetic_reading by exact classic;apply Product.defines_standard,classic).
 split;[exact same|]. split;[apply (proj2(characterize classic half)),half_fits|].
 intro h;apply(Product.half_nonstandard classic),(proj1(same half)),h.
Qed.
Print Assumptions instantiate.
Print Assumptions distinguishes.
