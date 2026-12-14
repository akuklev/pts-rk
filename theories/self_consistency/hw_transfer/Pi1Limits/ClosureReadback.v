(** The very formula compiled into the closed rank-nine term reads the
    original bounded tower test in EA, for the bounded-definable Henkin
    interpretation of its binary predicates. *)
From Hw Require Import Theories Syntax HSetSemantics EARelationalSemantics EARelationalModelLaws
 EARelationalValueHelpers SuperexponentialCut EANativeTowerSemantics.
From Pi1Limits Require ClosurePower ClosureTower ClosureTerms ClosureLanguage.
Unset Implicit Arguments.
Module C:=ClosureLanguage.

Section Reading.
Variable M:ea_rel_structure.
Variable hm:er_model M.
Let A:=er_model_algebra M hm.
Variable z:er_carrier M.
Variable s:er_carrier M->er_carrier M.
Variable plus:er_carrier M->er_carrier M->er_carrier M.
Hypotheses (zero:er_zero M z)(next:forall i,er_successor M i(s i))
 (add:forall a b,er_addition M a b (plus a b)).
Local Abbreviation stock:=(ClosureTower.bounded_binary M).
Local Abbreviation power:=(C.exponential z s plus stock).
Lemma at_zero i (hi:er_zero M i) :er_equality M z i.
Proof. exact(er_zero_unique M A _ _ zero hi). Qed.
Lemma at_succ i j (ij:er_successor M i j):er_equality M(s i)j.
Proof. exact(er_unary_unique M A 0 _ _ _ (next i) ij). Qed.
Lemma at_double i j (ij:er_addition M i i j):er_equality M(plus i i)j.
Proof. exact(er_binary_unique M A 0 _ _ _ _ (add i i) ij). Qed.

Theorem power_read a b : power a b <-> er_exponent M a b.
Proof.
 rewrite <-(ClosurePower.exp_agreement_value_first M hm a b).
 split;intros use P definable base step;apply(use P definable).
 - exact(base z (s z) zero(next z)).
 - intros i t ih;exact(step i t (s i)(plus t t)ih(next i)(add t t)).
 - intros i o zi io;pose proof(at_zero _ zi)as eq.
   assert(same:er_successor M z o)by
    (apply(proj2(er_unary_proper M A 0 z i o o eq (er_eq_refl M A o))),io).
   exact(ClosureTower.binary_proper M hm P definable _ _ _ _ eq (at_succ _ _ same) base).
 - intros i t j u prev ij tu.
   exact(ClosureTower.binary_proper M hm P definable _ _ _ _ (at_succ _ _ ij)(at_double _ _ tu)(step i t prev)).
Qed.

Theorem tower_read (classic:h_classical) a b :
 C.iterate z s plus stock a b <-> ent_bounded_tower M a b.
Proof.
 rewrite(ClosureTower.agreement M classic hm a b).
 split;intros use P def base step;apply(use P def).
 - exact(base z zero).
 - intros i t u prev pow;exact(step i (s i)t u prev (next i)(proj1(power_read _ _)pow)).
 - intros i zi;exact(ClosureTower.binary_proper M hm P def _ _ _ _ (at_zero _ zi)(at_zero _ zi)base).
 - intros i j t u prev ij pow.
   exact(ClosureTower.binary_proper M hm P def _ _ _ _ (at_succ _ _ ij)(er_eq_refl M A u)
      (step i t u prev (proj2(power_read _ _)pow))).
Qed.

Theorem exact_source (classic:h_classical) rho predicates :
 C.interpret z s plus stock rho predicates ClosureTerms.source <->
 er_formula_denote M rho(bounded_tower_formula(Var 0)(Var 1)).
Proof.
 unfold ClosureTerms.source; rewrite C.read_tower. transitivity(ent_bounded_tower M (rho 0)(rho 1)).
 - apply tower_read,classic.
 - symmetry;apply ent_bounded_tower_denote;auto;apply er_var_eval,A.
Qed.
End Reading.
Print Assumptions power_read.
Print Assumptions tower_read.
Print Assumptions exact_source.
