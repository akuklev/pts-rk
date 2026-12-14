(** The published bound bounds the table containing the actual query.
    In particular a successful proof query cannot have a larger proof number. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ArithmeticTableDigits ArithmeticTreeCodes
 ArithmeticCheckerProgram ElementaryArithmeticSyntax ProofBinaryCodec ExplicitRuleCodes ExplicitProofChecker.
From DirectWitness Require Import Observation.
Import ListNotations.
Module E := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module D := ArithmeticTableDigits.ArithmeticTableDigits.
Module Op := ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Tree := ArithmeticTreeCodes.ArithmeticTreeCodes.
Module BC := ProofBinaryCodec.ProofBinaryCodec.
Lemma digit_le T b i : D.digit T b i<=T.
Proof.
 destruct (proj2(D.digit_relation_exact T b i _)(eq_refl)) as [q [r [k [eqT [_ [eqQ _]]]]]].
 pose proof(D.power_positive(b*i));nia.
Qed.
Definition test op := Rows.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program(Op.invoke op [E.Var 0]).
Theorem input_bound op p w : accepts (test op) p w=true -> p<=w.
Proof.
 intro H;apply exact_eval in H. unfold test, environment in H.
 destruct H as [T [small [b [_ [n [_ [_ last]]]]]]].
 apply Steps.flatten_standard_sound in last; apply Clause.earlier_exact in last.
 destruct last as [j [_ J]].
 match type of J with _ = ?rhs =>
  assert (view:rhs=Op.call op [p]) by (destruct op;reflexivity);rewrite view in J end.
 change (D.digit T b j=Tree.pair (Op.opcode_number op)(Tree.pair p 0)) in J.
 change(T<=w) in small. pose proof (digit_le T b j).
 unfold Tree.pair in J;nia.
Qed.
Definition proof_bound := input_bound Op.ProofQuery.
Definition axiom_at j := Observation.Source.typ_sort ε j Observation.Source.wf_empty.
Definition number j := Check.quote(axiom_at j).
Theorem injective i j : number i=number j -> i=j.
Proof.
 intro eq. apply(f_equal BC.decode) in eq.
 unfold number,Check.quote in eq;rewrite !BC.roundtrip in eq;injection eq as E.
 apply (f_equal StructuralCodes.decode_nat) in E;rewrite !StructuralCodes.nat_roundtrip in E;congruence.
Qed.
Theorem inhabited j : exists w,accepts Published.ProofTrace(number j)w=true.
Proof.
 destruct (proj2(Published.proof_trace_exact(E.extend (number j)(fun _=>0)))
  (Check.quoted_proof_checked _ _ _ _ (axiom_at j))) as [w H].
 exists w;apply exact_eval;exact H.
Qed.
Print Assumptions input_bound.
Print Assumptions injective.
Print Assumptions inhabited.
