(** At grade zero in the fresh context, a head-normal subject's classifier
    is reachable from a universe by actual checked conversion edges. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticDomainDeductions ArithmeticPrefixRules ArithmeticDigitSubstitution ArithmeticSuccessorDeductions
 ArithmeticBoundedBlockMapping ArithmeticMaximumFunctionality ArithmeticCallCongruence ArithmeticFiniteSetActions ArithmeticBoundedDigits.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction StoppedHead ClassifierGraph ProbeLookup TerminalCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition row V H K c := ArithmeticBoundedQuantifierBlocks.alls 3 V
 (Imp (typed (up 3 V) (up 3 H) (Var 2) probe_types probe_grades (up 3 c) (Var 1) (Var 0) Zero)
 (Imp (stopped (up 3 V) (up 3 H) (Var 1)) (vertex (up 3 V) (up 3 K) (Var 0)))).
Definition property V H K:=row (sh V) (sh H) (sh K) (Var 0).
Definition prior V H K c:=ArithmeticInductionSyntax.before (property V H K) c.
Lemma row_sub V H K c f : subst_formula f (row V H K c)=row (subst_term f V) (subst_term f H) (subst_term f K) (subst_term f c).
Proof.
 unfold row,typed,vertex;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];
 rewrite fact_subst,stop_sub,ArithmeticFiniteSetActions.member_subst;cbn [map subst_term];
 rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma row_ren V H K c f : rename_formula f (row V H K c)=row (rn f V) (rn f H) (rn f K) (rn f c).
Proof.
 unfold row,typed,vertex;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];
 rewrite fact_rename,stop_ren,ArithmeticFiniteSetActions.member_rename;cbn [map rename_term];
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Lemma at_term V H K c : inst c (property V H K)=row V H K c.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H K f : rename_formula (lift_rename f) (property V H K)=property (rn f V) (rn f H) (rn f K).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H K c f : rename_formula f (prior V H K c)=prior (rn f V) (rn f H) (rn f K) (rn f c).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma small V H K c : bounded (row V H K c).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|].
 apply bounded_imp;[apply StoppedHead.small|apply bounded_and;[constructor|apply ArithmeticBoundedDigits.digit_bounded]]. Qed.
Lemma read G V H K n c t T (A:derives G(row V H K c))
 (P:derives G(typed V H n probe_types probe_grades c t T Zero)) (N:derives G(stopped V H t)) : derives G(vertex V K T).
Proof.
 pose (v:=fun i=>nth i [T;t;n] Zero).
 assert (B:forall i,i<3->derives G(Le (v i) V)).
 { intros [|[|[|i]]] l;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 5 P)|exact (field_bound _ _ _ _ _ 4 P)|exact (field_bound _ _ _ _ _ 0 P)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G _ _ v B A) as F.
 unfold typed,vertex in F;cbn [subst_formula] in F;rewrite fact_subst,stop_sub,ArithmeticFiniteSetActions.member_subst in F;
 cbn [map subst_term] in F;rewrite !ArithmeticLocalAssignments.assign_up in F;exact (imp_elim _ _ _ (imp_elim _ _ _ F P) N).
Qed.
Lemma vertex_change G V K T U (E:derives G(Eq T U)) (D:derives G(vertex V K T)):derives G(vertex V K U).
Proof.
 apply and_intro;[eapply ArithmeticOrderDeductions.left_equality;[apply ArithmeticEquality.successor;exact E|exact (and_left _ _ _ D)]|].
 eapply ArithmeticCallCongruence.member_equal;[exact E|exact (and_right _ _ _ D)].
Qed.
Lemma vertex_ren V K T f : rename_formula f (vertex V K T)=vertex (rn f V) (rn f K) (rn f T).
Proof. unfold vertex;cbn [rename_formula];rewrite ArithmeticFiniteSetActions.member_rename;reflexivity. Qed.
Lemma step G W V R H K n c t T (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (graph:derives G(ClassifierGraph.model V H K))
 (I:derives G (prior V H K c)) (P:derives G (typed V H n probe_types probe_grades c t T Zero))
 (N:derives G(stopped V H t)) : derives G (vertex V K T).
Proof.
 eapply (TerminalCases.inspect _ _ _ _ _ _ _ _ _ _ M Raw P N).
 - intros J f i mv E;rewrite vertex_ren.
   pose proof (mv _ graph) as gr;rewrite ClassifierGraph.lift_model in gr.
   pose proof (mv _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 5 P))) as room.
   eapply vertex_change;[exact E|eapply ClassifierGraph.start;[exact gr|]].
   eapply ArithmeticOrderDeductions.left_equality;[apply symmetry;exact E|exact room].
 - intros J f p e A B x y mv target root child left right eq;rewrite vertex_ren.
   pose proof (mv _ I) as past;rewrite prior_ren in past.
   pose proof (mv _ N) as ready;rewrite stop_ren in ready.
   pose proof (mv _ graph) as gr;rewrite ClassifierGraph.lift_model in gr.
   pose proof (ArithmeticOrderDeductions.right_equality _ _ _ _ root
     (child_code J CConversion [A;B;p;e] 2 ltac:(cbn;lia))) as lt.
   pose proof (ArithmeticPrefixRules.use_row _ _ _ _ past lt) as ih;rewrite at_term in ih.
   eapply vertex_change;[exact target|].
   eapply ClassifierGraph.cross;[exact gr|eapply read;[exact ih|exact child|exact ready]|exact left|exact right|exact eq].
Qed.
Lemma advance G W V R H K c (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (graph:derives G(ClassifierGraph.model V H K))
 (I:derives G(prior V H K c)) : derives G(row V H K c).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ M) as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite TypingViews.model_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ Raw) as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite ArithmeticCheckerFacts.model_rename in r.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ graph) as g;unfold ArithmeticQuantifierBlocks.raise in g;rewrite ClassifierGraph.lift_model in g.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ I) as d;unfold ArithmeticQuantifierBlocks.raise in d;rewrite prior_ren in d.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply step;[do 2 apply under;exact m|do 2 apply under;exact r|do 2 apply under;exact g|
   do 2 apply under;exact d|apply under,here|apply here].
Qed.
Theorem all_proofs G W V R H K (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (graph:derives G(ClassifierGraph.model V H K)) :
 derives G (All (property V H K)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply small|].
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite TypingViews.model_ren in m.
 pose proof (renaming _ _ Datatypes.S Raw) as r;rewrite ArithmeticCheckerFacts.model_rename in r.
 pose proof (renaming _ _ Datatypes.S graph) as g;rewrite ClassifierGraph.lift_model in g.
 apply all_intro,imp_intro;eapply advance;[apply under;exact m|apply under;exact r|apply under;exact g|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem terminal G W V R H K n c t T (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (graph:derives G(ClassifierGraph.model V H K))
 (P:derives G (typed V H n probe_types probe_grades c t T Zero)) (N:derives G(stopped V H t)) :
 derives G(vertex V K T).
Proof. pose proof (all_elim _ _ c (all_proofs _ _ _ _ _ _ M Raw graph)) as A;rewrite at_term in A;eapply read;eassumption. Qed.
Definition classification V H := BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (And (ClassifierGraph.model (sh V) (sh H) (Var 0)) (All (property (sh V) (sh H) (Var 0)))).
Theorem build G W V R H (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) : derives G (classification V H).
Proof.
 eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ClassifierGraph.build G V H)].
 apply and_intro;[apply here|].
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite TypingViews.model_ren in m.
 pose proof (renaming _ _ Datatypes.S Raw) as r;rewrite ArithmeticCheckerFacts.model_rename in r.
 eapply all_proofs;[do 2 apply under;exact m|do 2 apply under;exact r|apply here].
Qed.
Print Assumptions build.
Print Assumptions terminal.
