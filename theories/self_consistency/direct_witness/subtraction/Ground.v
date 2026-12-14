(** Build an annotated lockstep proof on every input, including empty
    fuel, exhausted operands, and nonnumeric trees. Use the same result
    tree as the original primitive-recursive program. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.

From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Graph Run Machine Retained.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Demand.
From DirectSubtraction Require Import Lockstep.
Import Core CommonCodes Structural ListNotations.
Definition evidence f e y := {t:closed_term|Typed ε t(at_ (Algebra.quote f)(Algebra.quote e)(Algebra.quote y))}.
Definition schema c := Run.compile_open (napps(NClosed(constructor c))(map NVar(arguments c))).
Definition rule_type c : Term nat 7 := match c with
 |both_empty=>at_ (lift_closed Algebra.empty)(lift_closed Algebra.empty)(lift_closed Algebra.empty)
 |fresh=>let e:=Algebra.join(Run.variable 0)(Run.variable 1) in at_ (lift_closed Algebra.empty)e e
 |exhausted=>Arrow(at_(Run.variable 3)(lift_closed Algebra.empty)(lift_closed Algebra.empty))
    (at_(Algebra.join(Run.variable 2)(Run.variable 3))(lift_closed Algebra.empty)(lift_closed Algebra.empty))
 |descend=>Arrow(at_(Run.variable 3)(Run.variable 1)(Run.variable 4))
    (at_(Algebra.join(Run.variable 2)(Run.variable 3))(Algebra.join(Run.variable 0)(Run.variable 1))(Run.variable 4)) end.
Lemma open_rule c : Typed (Algebra.context 7) (schema c)(rule_type c).
Proof. destruct c. all: eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition put c xs := typing_replace _ _ _ (open_rule c) 0 ε
 (fun i=>Algebra.values xs(Run.number i)) (ltac:(intro i;rewrite Algebra.lookup,replace_lift_closed,lift_closed_zero;apply Algebra.quote_typed)).
Ltac unpack H := cbn [rule_type] in H;unfold at_,Algebra.join in H;
 repeat (rewrite replace_arrow in H || rewrite replace_application in H || rewrite replace_lift_closed in H);
 repeat rewrite lift_closed_zero in H.
Fixpoint produce f : forall e,evidence f e(drop f e).
Proof.
 destruct f as [|l r];intro e;destruct e as [|a b].
 - pose proof(put both_empty []) as T;unpack T;exact(exist _ _ T).
 - pose proof(put fresh [a;b]) as T;unpack T;exact(exist _ _ T).
 - pose proof(put exhausted [tip;tip;l;r]) as T;unpack T.
   destruct(produce r tip) as [q Q];rewrite empty_right in Q;rewrite empty_right.
   eexists;exact(arrow_application _ _ _ _ _ T Q).
 - pose proof(put descend [a;b;l;r;drop r b]) as T;unpack T.
   destruct(produce r b) as [q Q];eexists;exact(arrow_application _ _ _ _ _ T Q).
Defined.
Definition original f e : evidence f e(run strip(Machine.fork f e)).
Proof. rewrite <-Lockstep.original;apply produce. Defined.
Print Assumptions open_rule.
Print Assumptions original.
