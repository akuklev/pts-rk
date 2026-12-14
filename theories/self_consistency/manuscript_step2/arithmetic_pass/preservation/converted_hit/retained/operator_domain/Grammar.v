(** A positive binary relation on old physical keys. The second argument is
    unchanged under every outer conversion. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction
 ArithmeticRelativeHornActions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticFiniteLeastRelation
 ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticPositiveActions ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticStructuralCallBounds ArithmeticClauseArguments
 ArithmeticHornInstanceSyntax ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticSourceModelWitnesses
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseAssignments.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation rn:=rename_term.
Inductive kind := binder | converted.
Definition kinds := [binder;converted].
Definition index k:=match k with binder=>0|converted=>1 end.
Definition tag k:=match k with binder=>CAbstraction|converted=>CConversion end.
Definition fields k (a:nat->term):=match k with
 |binder=>[a 0;a 1;a 2;a 3;a 4;a 5]
 |converted=>[a 0;a 1;a 2;a 3] end.
Definition key k a:=node(tag k)(fields k a).
Definition endpoint k (a:nat->term):=match k with binder=>a 5|converted=>a 4 end.
Definition children k (a:nat->term):list term:=match k with converted=>[invoke Tree[a 2;a 4]]|binder=>[] end.
Definition instruction k:=Rule (make Tree [key k Var;endpoint k Var] (children k Var)[]) (length(children k Var)).
Definition program:=map instruction kinds.
Definition limit M:=Succ(invoke Tree[M;M]).
Definition capacity M:=ArithmeticFiniteSetActions.capacity(limit M).
Definition model M H:=ArithmeticPositiveClosureSyntax.least
 (operator program(shift_term M)(shift_term Zero)(shift_term Zero))H(limit M).
Definition row M H c t:=fact H(limit M)Tree[c;t].
Lemma limit_ren M f:rn f(limit M)=limit(rn f M).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma limit_sub M f:subst_term f(limit M)=limit(subst_term f M).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma capacity_ren M f:rn f(capacity M)=capacity(rn f M).
Proof. unfold capacity,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite limit_ren;reflexivity. Qed.
Lemma capacity_sub M f:subst_term f(capacity M)=capacity(subst_term f M).
Proof. unfold capacity,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite limit_sub;reflexivity. Qed.
Lemma model_ren M H f:rename_formula f(model M H)=model(rn f M)(rn f H).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename,limit_ren;reflexivity. Qed.
Lemma model_sub M H f:subst_formula f(model M H)=model(subst_term f M)(subst_term f H).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,limit_sub;reflexivity. Qed.
Lemma row_ren M H c t f:rename_formula f(row M H c t)=row(rn f M)(rn f H)(rn f c)(rn f t).
Proof. unfold row;rewrite fact_rename,limit_ren;reflexivity. Qed.
Lemma row_sub M H c t f:subst_formula f(row M H c t)=row(subst_term f M)(subst_term f H)(subst_term f c)(subst_term f t).
Proof. unfold row;rewrite fact_subst,limit_sub;reflexivity. Qed.
Lemma allocate G M:derives G(BEx(capacity M)(model(shift_term M)(Var 0))).
Proof.
 pose proof(ArithmeticFiniteLeastRelation.construct_least G (operator program(shift_term M)(shift_term Zero)(shift_term Zero))(limit M)(operator_bounded _ _ _ _)) as p.
 unfold ArithmeticPositiveActions.insert in p;rewrite (ArithmeticRelativeHornActions.operator_rename program M Zero Zero S) in p.
 change (derives G(BEx(capacity M)(ArithmeticPositiveClosureSyntax.least
 (operator program(shift_term(shift_term M))(shift_term Zero)(shift_term Zero))(Var 0)(rename_term S(limit M))))) in p.
 rewrite limit_ren in p;exact p.
Qed.
Definition premise G M H k a:=match k with converted=>derives G(row M H(a 2)(a 4))|binder=>unit end.
Lemma install G M H k a (m:derives G(model M H))(size:derives G(Le(key k a)M))
 (tip:derives G(Le(endpoint k a)M))(rec:premise G M H k a):derives G(row M H(key k a)(endpoint k a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program(instruction k)(index k)M Zero Zero H(limit M)a);
 [destruct k;reflexivity|exact m| |destruct k;apply eq_reflexivity|destruct k;apply eq_reflexivity| |destruct k;apply eq_reflexivity|].
 - assert(used:forall i,i<length(fields k a)->derives G(Le(a i)M)).
   { intros i hi;assert(pos:nth i(fields k a)Zero=a i) by
      (destruct k;destruct i as [|[|[|[|[|[|i]]]]]];first [reflexivity|cbn in hi;lia]).
     rewrite <-pos;eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor,GradeInduction.child_code,hi|exact size]. }
   destruct k;intros i hi.
   + apply used;exact hi.
   + change(i<5)in hi;destruct (Nat.eq_dec i 4)as [->|ne];[exact tip|apply used;cbn;lia].
 - destruct k;try apply eq_reflexivity.
   apply and_intro;[|apply eq_reflexivity].
   rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticHornInstanceSyntax.predicate_inst;exact rec.
 - apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticStructuralCallBounds.pair_monotone;
   [apply ArithmeticOrderDeductions.reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact size|apply ArithmeticStructuralCallBounds.pair_monotone;[exact tip|apply ArithmeticOrderDeductions.reflexive]]].
Qed.
Lemma inspect G M H c t Z (m:derives G(model M H))(r:derives G(row M H c t))
 (use:forall k J f a,ArithmeticSourceModelWitnesses.extends G J f->
 derives J(Eq(key k a)(rn f c))->derives J(Eq(endpoint k a)(rn f t))->premise J(rn f M)(rn f H)k a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply run;[|eapply member_instance;[exact m|exact(and_left _ _ _ r)|exact(and_right _ _ _ r)]].
 assert(each:forall k,branch(instruction k)G M Zero Zero H(limit M)(invoke Tree[c;t])Z).
 { intro k;unfold branch;pose(r0:=instruction k);pose(n:=ArithmeticClauseFormula.local_count(body r0)).
   pose(D:=here (ArithmeticBoundedQuantifierBlocks.context n M G)
    (ArithmeticRelativeHornActions.matrix r0 Zero Zero H(limit M)(invoke Tree[c;t]))).
   apply(use k _ (fun i=>n+i) Var (ArithmeticSourceModelWitnesses.under_block n G M _)).
   - exact(ArithmeticRelativeHornArguments.argument _ r0 Zero Zero H(limit M) Tree [key k Var;endpoint k Var][c;t]0 eq_refl D).
   - exact(ArithmeticRelativeHornArguments.argument _ r0 Zero Zero H(limit M) Tree [key k Var;endpoint k Var][c;t]1 eq_refl D).
   - destruct k;try exact tt. unfold premise,row;rewrite <-limit_ren.
     exact(ArithmeticRelativeHornArguments.recursive_premise _ r0 Zero Zero H(limit M) _ 0 Tree[Var 2;Var 4] ltac:(cbv;lia) eq_refl D). }
 change(branches(map instruction kinds)G M Zero Zero H(limit M)(invoke Tree[c;t])Z).
 generalize kinds;induction l;[exact tt|split;[apply each|exact IHl]].
Qed.
Print Assumptions allocate.
Print Assumptions install.
Print Assumptions inspect.
