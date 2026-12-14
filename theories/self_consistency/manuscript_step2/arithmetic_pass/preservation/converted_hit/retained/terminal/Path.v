(** Sets are closed only under the literal body key of an abstraction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedPathClosure
 ArithmeticFusedSymbolicVectorClock ArithmeticBoundedDigits ArithmeticFiniteSetActions
 ArithmeticFiniteComprehension ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticCallBounds ArithmeticArgumentPruning
 ArithmeticTypedSourceApplicationRules ArithmeticCallCongruence ArithmeticEquality ArithmeticOrderDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation mem := ArithmeticFiniteComprehension.member.
Local Abbreviation rn := rename_term.
Local Abbreviation sb := subst_term.
Definition key (s:env) := node CAbstraction [s 1;s 2;s 3;s 4;s 5;s 6].
Definition rule := Imp (mem (Var 7) (key Var)) (mem (Var 7) (Var 6)).
Definition closed V X := ArithmeticFusedSymbolicVectorClock.row 6 V rule (fun _=>X) Zero.
Definition condition V := closed (shift_term V) (Var 0).
Definition path V c k := ArithmeticFusedPathClosure.path V (condition V) c k.
Lemma condition_ren V f : rename_formula (lift_rename f)(condition V)=condition(rn f V).
Proof. unfold condition,closed;rewrite ArithmeticFusedSymbolicVectorClock.row_ren,ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma condition_sub V f : subst_formula (lift_subst f)(condition V)=condition(sb f V).
Proof. unfold condition,closed;rewrite ArithmeticFusedSymbolicVectorClock.row_sub,ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma at_set V X : inst X(condition V)=closed V X.
Proof. unfold inst,condition,closed;rewrite ArithmeticFusedSymbolicVectorClock.row_sub,ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma path_sub V c k f : subst_formula f(path V c k)=path(sb f V)(sb f c)(sb f k).
Proof. unfold path;rewrite ArithmeticFusedPathClosure.path_sub,condition_sub;reflexivity. Qed.
Lemma path_ren V c k f : rename_formula f(path V c k)=path(rn f V)(rn f c)(rn f k).
Proof. unfold path;rewrite ArithmeticFusedPathClosure.path_ren,condition_ren;reflexivity. Qed.
Lemma small V c k : bounded(path V c k).
Proof. apply ArithmeticFusedPathClosure.path_bounded,ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_imp;apply ArithmeticBoundedDigits.digit_bounded. Qed.
Lemma exact_head s f:rn f(key s)=key(mapped(rn f)s).
Proof. unfold key,node;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma step G V s c (head:derives G(Eq(key s)c))(fit:derives G(Le c V)) :
 derives G(path V c(s 6)).
Proof.
 pose(full:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ head)fit).
 assert(fields:forall i,1<=i<=6->derives G(Le(s i)V)).
 { intros i range;pose(xs:=[s 1;s 2;s 3;s 4;s 5;s 6]).
   assert(slot:i-1<length xs)by(cbn;lia).
   pose(b:=ArithmeticCallBounds.forget_successor _ _ _(GradeInduction.child_code G CAbstraction xs (i-1) slot)).
   assert(loc:nth (i-1) xs Zero=s i)by(destruct i as [|[|[|[|[|[|[|i]]]]]]];try lia;reflexivity).
   pose proof(transitive G _ _ _ b full) as paid;rewrite loc in paid;exact paid. }
 eapply ArithmeticFusedPathClosure.edge;[exact fit|apply fields;lia|].
 intros J f m X _ closure inside;rewrite condition_ren,at_set in closure.
 pose (v:=fun i:nat=>match i with O=>Zero|S j=>rn f(s(S j))end).
 assert(ranges:forall i,i<7->derives J(Le(v i)(rn f V))).
 { intros [|i] hi;[apply zero|exact(m _ (fields (S i) ltac:(lia)))]. }
 pose proof(ArithmeticFusedSymbolicVectorClock.use J 6 _ rule (fun _=>X) Zero v closure (eq_reflexivity _ _) ranges)as edge.
 unfold ArithmeticFusedSymbolicVectorClock.value,rule in edge;cbn [subst_formula]in edge;
 rewrite !ArithmeticFiniteSetActions.member_subst in edge.
 change(derives J(Imp(mem X(key(mapped(rn f)s)))(mem X(rn f(s 6)))))in edge.
 apply(imp_elim _ _ _ edge).
 pose proof(m _ head)as same;cbn [rename_formula]in same;rewrite exact_head in same.
 exact(ArithmeticCallCongruence.member_equal _ _ _ _ (ArithmeticEquality.symmetry _ _ _ same)inside).
Qed.
Print Assumptions step.
