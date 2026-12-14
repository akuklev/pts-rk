(** A closed three-universal refutation with a literal positive table row
    and a negative equality. Both interiors depend on the input triple. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRCommonCodes.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRFunctionalSourceAxioms.
From ModelData Require Lookup.
From Uniform Require FiniteTable Validation.
From Pi1Limits Require GroundDegree GroundDegreeContext GroundDegreeSearch GroundDegreeArithmetic
 GroundDegreeMarks GroundDegreeDiagram GroundDegreeCounter GroundDegreeTableSize GroundDegreeObservationSize
 GroundDegreeWireSize GroundProofSequent GroundProofArguments GroundProofOriginalRow.
Import ListNotations DirectRKernel.Core Structural FirstOrder.
Module Row := GroundProofOriginalRow.
Unset Implicit Arguments.

Lemma apply_ports k (p:formula k) env degree ps args
 (sigs:Forall2(fun P a=>Typed ε a(translate_formula P env) /\ GroundDegreeNormal.live ε a degree)ps args):
 Forall(fun a=>GroundDegree.inside ε a degree)args -> forall f,
 Typed ε f(translate_formula(GroundProofSequent.curried ps p)env) ->
 GroundDegree.bounded ε f degree -> GroundDegree.bounded ε(fold_left(@app nat 0)args f)degree.
Proof.
 induction sigs as [|A a ps args [arg _] tail ih];intros paid f fn old;[exact old|].
 inversion paid;subst. pose proof(arrow_application _ _ _ _ _ fn arg)as call.
 apply ih;auto. eapply GroundDegreeContext.application; eauto;constructor.
Qed.
Lemma row_bound c b x y q (factor:b=q*FiniteTable.divisor c(FiniteTable.address x y))(le:q<=b):
 GroundDegree.bounded ε(Row.witness c b x y q)Row.degree.
Proof.
 pose proof(GroundProofSequent.operator_typed 9 Row.context Row.goal Row.diagram)as ty.
 set(f:=GroundProofSequent.operator 9 Row.context Row.goal Row.diagram)in *.
 destruct(GroundDegreeSearch.fixed_bound _ _ ty)as [r interior].
 assert(root:GroundDegree.bounded ε f Row.degree).
 { split;[intros i hi;eapply Nat.le_trans;[exact(r i hi)|apply Nat.le_max_r]|].
   eapply GroundDegreeContext.relax;[apply Nat.le_max_r|exact interior]. }
 apply(apply_ports 9 Row.goal _ _ _ _ (Row.supplied c b x y q factor le)).
 - unfold Row.leaves. repeat first[apply Forall_cons|apply Forall_nil].
   all:eapply GroundDegreeContext.relax;[apply Nat.le_max_l|].
   all:first [exact(proj2(proj1(proj2(proj2(GroundDegreeArithmetic.ground_families _ _)))))
   |exact(proj2(proj1(proj2(proj2(proj2(GroundDegreeArithmetic.ground_families _ _))))))
   |exact(proj2(proj2(proj2(proj2(proj2(GroundDegreeArithmetic.ground_families _ _)))) le))].
 - apply GroundProofArguments.run_typed,ty.
 - apply GroundProofArguments.run_bound with(p:=GroundProofSequent.curried Row.context Row.goal);
   eauto using Nat.le_max_l;try constructor.
Qed.

Local Abbreviation top := (@variable 3(fsucc(fsucc fzero))).
Local Abbreviation period := (@variable 3(fsucc fzero)).
Local Abbreviation data := (@variable 3 fzero).
Definition premise := Lookup.row period data top top.
Definition conclusion := equal period data.
Definition claim := GroundDegreeDiagram.triple premise conclusion.
Definition output i c b q := GroundDegreeDiagram.assembled premise conclusion i c b
 (Row.witness c b i i q)(GroundDegreeCounter.r3 c b).
Definition grade := GroundDegreeDiagram.allowance premise conclusion (Nat.max Row.degree 31).
Definition observation c b :=
 let batch:=2+Nat.min c b in
 nodes Codes.Equality+2+2*nodes Codes.zero+(c+b)*(1+nodes Codes.successor)+3+
 nodes Codes.top_proof+31*S(GroundDegreeTableSize.budget batch+
 GroundDegreeObservationSize.law_budget batch*nodes Codes.Bottom).
Definition allowance i c b :=
 let feed_bound n:=3*GroundProofArguments.coefficient*(S n)^2+2 in
 4+nodes(sentence_translation claim)+Row.budget c b i i+observation c b+
 feed_bound i+feed_bound c+feed_bound b.
Lemma same i c b :
 Row.literal c b i i=translate_formula premise(GroundDegreeDiagram.values i c b).
Proof.
 pose(env:=fun j=>@FunctionalSyntax.numeral 0 (fin_match b(fin_match c(fin_match i(fun _:Fin 0=>0))) j)).
 assert(eqv:FunctionalSyntax.fsubst env premise=Lookup.row(FunctionalSyntax.numeral c)(FunctionalSyntax.numeral b)
  (FunctionalSyntax.numeral i)(FunctionalSyntax.numeral i)).
 { unfold premise;rewrite Lookup.row_sub;reflexivity. }
 unfold Row.literal,sentence_translation;rewrite <-eqv,FunctionalTranslation.formula_source_subst.
 apply FunctionalTranslation.formula_ext;intro j;unfold env;rewrite FunctionalSourceAxioms.numeral_translation,lift_closed_zero.
 repeat match goal with v:Fin(S _) |- _ =>dependent elimination v end;try reflexivity.
 match goal with v:Fin 0|-_=>inversion v end.
Qed.
Theorem counterexample i c b (entry:Validation.entry c b i i)(unequal:c<>b):
 exists q,q<=b /\ Typed ε(output i c b q)(sentence_translation(FunctionalSyntax.neg claim)) /\
 GroundDegree.bounded ε(output i c b q)grade /\ nodes(output i c b q)<=allowance i c b /\
 exists m,GroundDegreeMarks.labels ε(output i c b q)m /\ GroundDegreeMarks.lambda_max m<=grade.
Proof.
 destruct entry as [q fac]. assert(le:q<=b)by(unfold FiniteTable.divisor in fac;nia).
 destruct(Row.selected c b i i q fac le)as [ty [size _]].
 destruct(GroundDegreeCounter.r3_certificate c b unequal)as [no [old _]].
 rewrite same in ty.
 destruct(GroundDegreeDiagram.assembly premise conclusion i c b (Row.witness c b i i q)(GroundDegreeCounter.r3 c b)
  (Nat.max Row.degree 31) ty no
  (GroundDegreeContext.relax _ _ _ _ (Nat.le_max_l _ _) (proj2(row_bound c b i i q fac le)))
  (GroundDegreeContext.relax _ _ _ _ (Nat.le_max_r _ _) (proj2 old)))as [typed paid].
 exists q;split;[exact le|]. split;[exact typed|]. split;[exact paid|]. split.
 - unfold output,GroundDegreeDiagram.assembled;cbn [nodes];rewrite !GroundDegreeTableSize.lift_size.
   pose proof(GroundProofArguments.feed_size (@var nat 1 fzero) i)as first.
   pose proof(GroundProofArguments.feed_size (GroundDegreeDiagram.feed (@var nat 1 fzero)i)c)as second.
   pose proof(GroundProofArguments.feed_size (GroundDegreeDiagram.feed(GroundDegreeDiagram.feed (@var nat 1 fzero)i)c)b)as third.
   pose proof(GroundDegreeCounter.r3_nodes c b)as cap.
   change (nodes(GroundDegreeCounter.r3 c b)<=observation c b) in cap.
   fold claim;unfold allowance,Codes.V0;cbn [nodes] in first;lia.
 - destruct(GroundDegreeMarks.mark_original _ _ _ ltac:(constructor) typed)as [m lab].
   exists m;split;[exact lab|eapply GroundDegreeMarks.label_bound;[exact lab|apply GroundDegreeMarks.inside_live;exact(proj2 paid)]].
Qed.
Print Assumptions counterexample.
