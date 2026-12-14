(** Fuse the two actual program evaluations and the lockstep comparison
    at the subtraction macro. The consumer chooses its observations
    before receiving the two intermediate trees. Both observations
    of a given intermediate are indexed by that very tree. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectAlgebra Require Import Algebra.
From DirectSubtraction Require Import Lockstep Ground Fusion.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition j p x y := Lockstep.node p(Lockstep.node x y).
Definition ordinary t := NApp(NClosed(Algebra.relation implications))t.
Definition inspected t := NApp(v 83)(Algebra.read t).
Definition local_rule c := npis(Lockstep.data(arguments c)++ match child c with
 |Some h=>[(20,row(v 210)h)]|None=>[]end)(row(v 210)(parent c)).
Definition local_methods := [(210,pred_type)]++List.combine[211;212;213;214](map local_rule clauses).
Definition indices := Lockstep.data [100;101;102;103].
Definition middle := Lockstep.data [104;105].
Definition coherent t := NApp(NClosed Fusion.family)t.
Definition certificates := [(193,coherent(v 104));(194,coherent(v 105))].
Definition fields := Algebra.slots implications++local_methods++[(200,NSort 5);
 (201,npis (middle++certificates)(nArrow(inspected(j(v 100)(v 102)(v 104)))
  (nArrow(inspected(j(v 101)(v 102)(v 105)))(nArrow(row(v 210)(v 104,v 105,v 103))(v 200)))))].
Definition formula := close(nlams indices(npis fields(v 200)))eq_refl.
Lemma rank : Typed ε formula(close(npis indices(NSort 7))eq_refl).
Proof. Retained.check_term. Qed.
Definition premises := [(190,ordinary(j(v 100)(v 102)(v 104)));
 (191,ordinary(j(v 101)(v 102)(v 105)));(192,Lockstep.cert(v 104,v 105,v 103))].
Definition args (xs:list(nat*named)) := map(fun x=>v(fst x))xs.
Definition build := close(nlams(indices++middle++certificates++premises++fields)
 (napps(v 201)[v 104;v 105;v 193;v 194;napps(v 190)(args(Algebra.slots implications));
 napps(v 191)(args(Algebra.slots implications));napps(v 192)(args local_methods)]))eq_refl.
Definition signature := close(npis(indices++middle++certificates++premises)(napps(NClosed formula)(args indices)))eq_refl.
Theorem typed : Typed ε build signature.
Proof. Retained.check_term. Qed.
Infix "∙" := app (at level 29, left associativity).
Definition result {n}(a b x y:Term nat n) := lift_closed formula ∙ a ∙ b ∙ x ∙ y.
Definition old {n}(p x y:Term nat n) := Algebra.at_row implications(Algebra.join p(Algebra.join x y)).
Definition required {n}(a b x y f e:Term nat n) := Arrow(Fusion.cert f)(Arrow(Fusion.cert e)(Arrow(old a x f)(Arrow(old b x e)(Arrow(at_ f e y)(result a b x y))))).
Definition assemble {n}(a b x y f e:Term nat n) := lift_closed build ∙ a ∙ b ∙ x ∙ y ∙ f ∙ e.
Definition open_call := assemble(Run.variable 0)(Run.variable 1)(Run.variable 2)(Run.variable 3)(Run.variable 4)(Run.variable 5).
Lemma open_rule : Typed (Algebra.context 7) open_call(required(Run.variable 0)(Run.variable 1)(Run.variable 2)(Run.variable 3)(Run.variable 4)(Run.variable 5)).
Proof. eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition provide lhs rhs input :
 {u:closed_term|Typed ε u(result(Algebra.quote(code rhs))(Algebra.quote(code lhs))(Algebra.quote input)(Algebra.quote(run(minus lhs rhs)input)))}.
Proof.
 pose(f:=run rhs input);pose(e:=run lhs input);pose(y:=run(minus lhs rhs)input).
 pose(xs:=[code rhs;code lhs;input;y;f;e]).
 pose proof(typing_replace _ _ _ open_rule 0 ε(fun i=>Algebra.values xs(Run.number i))) as H.
 specialize(H ltac:(intro i;rewrite Algebra.lookup,replace_lift_closed,lift_closed_zero;apply Algebra.quote_typed)).
 unfold required,result,Fusion.cert,old,Algebra.at_row,at_,Algebra.join in H;
 repeat (rewrite replace_arrow in H ||rewrite replace_application in H||rewrite replace_lift_closed in H).
 destruct(Algebra.evaluation implications rhs input) as [q Q];
 destruct(Algebra.evaluation implications lhs input) as [p P];
 destruct(Ground.original f e) as [s S].
 destruct(Fusion.provide f) as [uf F];destruct(Fusion.provide e) as [ue E].
 pose proof(arrow_application _ _ _ _ _ H F) as Hf.
 pose proof(arrow_application _ _ _ _ _ Hf E) as He.
 eexists;eapply arrow_application;[eapply arrow_application;[eapply arrow_application;[exact He|exact Q]|exact P]|exact S].
Defined.
Print Assumptions rank.
Print Assumptions typed.
Print Assumptions provide.
