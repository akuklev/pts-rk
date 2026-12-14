(** Pointwise classifier agreement at the two actual original lookup rows.
    A query chooses its erasure sites independently on the two sides. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptUntaggedEquality Require Import Sites Family LogicalCases.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSourceCoherence Require Untagged.
From PTSrk.SelfConsistency Require Import ArithmeticLookupFunctionality ArithmeticNaturalFunctionality
 ArithmeticSourceModelWitnesses ArithmeticCallArguments ArithmeticClauseRenaming
 ArithmeticSelectedVariableClassifier ArithmeticLookupValues ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticBinaryConstructors ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Local Abbreviation rn := rename_term.
Local Abbreviation lk W R D i x := (fact R (Succ W) Lookup [D;i;x]).

Definition entry W R D D' (p:nat->term) :=
 And (lk W R D (p 0) (p 1)) (lk W R D' (p 0) (p 2)).

Definition clause e W R V H z n D D' p :=
 Imp (entry W R D D' p) (Family.family e V H z n (p 1) (p 2)).

Definition corresponding e W R V H z n D D' :=
 ArithmeticBoundedQuantifierBlocks.alls 3 W (clause (mapped (up 3) e) (up 3 W) (up 3 R) (up 3 V) (up 3 H)
                     (up 3 z) (up 3 n) (up 3 D) (up 3 D') Var).

Lemma small e W R V H z n D D' : bounded (corresponding e W R V H z n D D').
Proof. apply alls_bounded,bounded_imp;[apply bounded_and;apply fact_bounded|apply Family.small]. Qed.

Lemma family_tables e h V H z n x y (same:forall i,e i=h i) :
 Family.family e V H z n x y=Family.family h V H z n x y.
Proof. unfold Family.family,Family.branch,Family.pair,Sites.site,Family.mapped;rewrite !same;reflexivity. Qed.

Lemma moved e W R V H z n D D' f :
 rename_formula f (corresponding e W R V H z n D D') =
 corresponding (act f e) (rn f W) (rn f R) (rn f V) (rn f H) (rn f z) (rn f n) (rn f D) (rn f D').
Proof.
 unfold corresponding;rewrite ArithmeticBoundedClauseSyntax.all_block_rename.
 unfold clause,entry;cbn [rename_formula];rewrite !fact_rename,Family.family_ren.
 cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;f_equal;apply family_tables;intro i;apply ArithmeticBoundedClauseSyntax.up_rename.
Qed.

Theorem introduce G e W R V H z n D D'
 (use:forall J f i x y,mv G J f ->
   derives J (lk (rn f W) (rn f R) (rn f D) i x) ->
   derives J (lk (rn f W) (rn f R) (rn f D') i y) ->
   derives J (Family.family (act f e) (rn f V) (rn f H) (rn f z) (rn f n) x y)) :
 derives G (corresponding e W R V H z n D D').
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply (use _ (fun i=>3+i) (Var 0) (Var 1) (Var 2));
 [apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here].
Qed.

Theorem read G e W R V H z n D D' i x y
 (corr:derives G (corresponding e W R V H z n D D'))
 (left:derives G (lk W R D i x)) (right:derives G (lk W R D' i y)) :
 derives G (Family.family e V H z n x y).
Proof.
 pose (p:=fun j=>nth j [i;x;y] Zero).
 pose proof (ArithmeticUniversalBlocks.assigned 3 G W _ p ltac:(intros [|[|[|j]]] k;first
 [exact (Payment.within _ _ _ _ _ 1 left)|exact (Payment.within _ _ _ _ _ 2 left)|
  exact (Payment.within _ _ _ _ _ 2 right)|lia]) corr) as A.
 unfold clause,entry in A;cbn [subst_formula] in A;rewrite !fact_subst,Family.family_sub in A.
 cbn [map subst_term] in A;rewrite !ArithmeticLocalAssignments.assign_up in A.
 refine (eq_rect _ (derives G) (imp_elim _ _ _ A (and_intro _ _ _ left right)) _ _).
 apply family_tables;intro j;apply ArithmeticLocalAssignments.assign_up.
Qed.

Theorem decoded G e W R V H z n D D' code i j x y
 (raw:derives G (model W R (Succ W))) (corr:derives G (corresponding e W R V H z n D D'))
 (lindex:derives G (fact R (Succ W) Natural [code;i])) (rindex:derives G (fact R (Succ W) Natural [code;j]))
 (left:derives G (lk W R D i x)) (right:derives G (lk W R D' j y)) :
 derives G (Family.family e V H z n x y).
Proof.
 eapply read;[exact corr|exact left|].
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity| |apply eq_reflexivity|exact right].
 exact (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw rindex lindex).
Qed.

Theorem equal_outputs G e V H n x y
 (tables:derives G (Sites.tables e)) (new:derives G (TypingProgram.model V (e 3) (Succ(e 2)) H))
 (space:derives G (Le (Workspace.price (e 4)) V)) (equal:derives G (Eq x y)) :
 derives G (Family.family e V H (Workspace.price(e 4)) n x y).
Proof.
 apply Family.introduce;intros J f v a w b m L R;rewrite LogicalCases.fee_ren.
 pose proof (m _ tables) as F;rewrite Sites.tables_ren in F.
 pose proof (m _ new) as M;rewrite TypingViews.model_ren in M.
 pose proof (m _ space) as P;cbn [rename_formula] in P;rewrite LogicalCases.fee_ren in P.
 pose (refl:=LogicalCases.reflexive J (act f e) _ _ (rn f n) (rn f x) F M P).
 apply (Family.specialize J (act f e) _ _ _ (rn f n) (rn f x) (rn f x) v a w b refl L).
 apply and_intro;[|exact (and_right _ _ _ R)].
 unfold Untagged.row;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ R)].
 split;[exact (symmetry _ _ _ (m _ equal))|split;[apply eq_reflexivity|exact tt]].
Qed.

Theorem equal_contexts G e W R V H n D D'
 (raw:derives G (model W R (Succ W))) (tables:derives G (Sites.tables e))
 (new:derives G (TypingProgram.model V (e 3) (Succ(e 2)) H))
 (space:derives G (Le (Workspace.price(e 4)) V)) (contexts:derives G (Eq D D')) :
 derives G (corresponding e W R V H (Workspace.price(e 4)) n D D').
Proof.
 apply introduce;intros J f i x y m left right;rewrite LogicalCases.fee_ren.
 pose proof (m _ raw) as md;rewrite model_rename in md.
 eapply (equal_outputs J (act f e));[pose proof (m _ tables) as T;rewrite Sites.tables_ren in T;exact T|
  pose proof (m _ new) as T;rewrite TypingViews.model_ren in T;exact T|
  pose proof (m _ space) as T;cbn [rename_formula] in T;rewrite LogicalCases.fee_ren in T;exact T|].
 eapply ArithmeticLookupFunctionality.lookup_unique;[exact md|exact left|].
 eapply ArithmeticCallArguments.three_equal;[exact (symmetry _ _ _ (m _ contexts))|apply eq_reflexivity|apply eq_reflexivity|exact right].
Qed.

Theorem newest G e W R V H n D D' A x y
 (raw:derives G (model W R (Succ W))) (tables:derives G (Sites.tables e))
 (new:derives G (TypingProgram.model V (e 3) (Succ(e 2)) H)) (space:derives G (Le (Workspace.price(e 4)) V))
 (left:derives G (lk W R (binary GExtend D A) Zero x))
 (right:derives G (lk W R (binary GExtend D' A) Zero y)) :
 derives G (Family.family e V H (Workspace.price(e 4)) (Succ n) x y).
Proof.
 apply equal_outputs;try assumption.
 eapply ArithmeticLookupValues.zero_value;[exact raw| |exact left].
 exact (ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ raw right).
Qed.
Print Assumptions small.
Print Assumptions introduce.
Print Assumptions read.
Print Assumptions decoded.
Print Assumptions equal_contexts.
Print Assumptions newest.
