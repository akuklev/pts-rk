(** The original variable rule chooses its classifier from the measured
    telescope. It returns the actual tagger and six-rule certificate rows. *)
From Stdlib Require Import List.
From ManuscriptChosenClassifier Require BinderStep Representatives Choice.
From ManuscriptSourceTyping Require VariableLift FormationSites PhysicalWrites Faithful.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptComparisonNodes Require TaggedNode.
From ManuscriptArithmeticDecoration Require TagInductionRules SubjectTags Storage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptFormationHeight Require Depth.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation mapped := RoundLogic.mapped.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation kind := SubjectTags.variable_case.
Local Abbreviation node z wf := (SubjectTags.node kind (FormationSites.variable_source z wf)).
Local Abbreviation code z := (TypingProgram.node StructuralCodes.CVar [z 4]).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation linked Q tags z wf V H L K D E A g :=
 (FormationSites.linked Q tags kind (FormationSites.variable_source z wf) V H L K (z 2) D E (code z) A g).

Lemma node_ren z wf f : rn f (node z wf) = node (mapped (rn f) z) (rn f wf).
Proof.
 rewrite TagInductionRules.node_ren;unfold SubjectTags.node,FormationSites.variable_source.
 cbn [SubjectTags.fields SubjectTags.kids seq List.map nth].
 rewrite ArithmeticTypedSourceTreeViews.tj_rename;unfold TypingProgram.var;rewrite ArithmeticArgumentPruning.unary_rename;reflexivity.
Qed.

Theorem write G e z wf tags W P S J V H L K D E base Z
 (raw : derives G (model (e 0) (e 1) (Succ (e 0)))) (receiving : derives G (model W P (Succ W))) (incl : derives G (Le (e 0) W))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags)) (top : derives G (Le (node z wf) (e 0)))
 (src : derives G (TypingProgram.model S P (Succ W) J)) (six : derives G (TypingProgram.model V P (Succ W) H))
 (marks : derives G (CertificateLabels.model L K)) (vfit : derives G (Le (PhysicalWrites.width base) V))
 (lfit : derives G (Le (PhysicalWrites.width base) L)) (qroom : derives G (Le (e 0) base))
 (troom : derives G (Le (Storage.ceiling (e 0)) base)) (sroom : derives G (Le S base))
 (orig : derives G (FormationSites.premises (e 0) (e 1) ArithmeticCheckerRules.rule_variable z))
 (ctx : derives G (row S J Children [z 2;D;E]))
 (saved : derives G (Representatives.table (Representatives.registers e tags W P S J (z 0) (z 1) D E)))
 (use : forall I f, mv G I f -> forall p h a A l g,
  derives I (BinderStep.chosen (mapped (rn f) (Representatives.registers e tags W P S J (z 0) (z 1) D E))
   (rn f (z 6)) a p A l g h) ->
  derives I (linked (rn f (e 0)) (rn f tags) (mapped (rn f) z) (rn f wf) (rn f V) (rn f H)
   (rn f L) (rn f K) (rn f D) (rn f E) A g) -> derives I (rename_formula f Z)) : derives G Z.
Proof.
 pose (b := Representatives.registers e tags W P S J (z 0) (z 1) D E).
 pose (at_index := and_right _ _ _ (VariableLift.lookup_inputs _ _ _ _ orig)).
 eapply (RoundLogic.eliminate _ _ _ _ _ _ _ (Representatives.fetch G b _ _ saved at_index)).
 intros I f m x bound rows;cbn [map] in rows;rewrite Representatives.fields in rows.
 pose (formed := and_left _ _ _ rows). pose (tail := and_right _ _ _ rows).
 apply (use I f m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).
 - exact (and_intro _ _ _ formed (and_intro _ _ _ (and_left _ _ _ tail) (and_left _ _ _ (and_right _ _ _ tail)))).
 - pose proof (m _ raw) as old;pose proof (m _ receiving) as dest;rewrite model_rename in old,dest.
   pose proof (m _ tagger) as tagged;rewrite TagInductionRules.model_ren in tagged.
   pose proof (m _ top) as paid;cbn [rename_formula] in paid;rewrite node_ren in paid.
   pose proof (m _ src) as src0;pose proof (m _ six) as six0;rewrite TypingViews.model_ren in src0,six0.
   pose proof (m _ marks) as labels;rewrite (Supply.real_ren Supply.labels L Zero Zero K) in labels.
   pose proof (m _ vfit) as vw;pose proof (m _ lfit) as lw;unfold PhysicalWrites.width in vw,lw;
     cbn [rename_formula] in vw,lw;rewrite ArithmeticTermTowerBounds.iterate_rename in vw,lw.
   pose proof (m _ troom) as tw;cbn [rename_formula] in tw;rewrite TagPackets.ceiling_ren in tw.
   pose proof (m _ orig) as source;rewrite TaggedNode.guards_ren in source.
   pose proof (m _ ctx) as context_row;rewrite fact_rename in context_row.
   exact (VariableLift.at_lookup I (mapped (rn f) z) (rn f wf) (x 2) (x 0) (x 3) (x 4) (x 5) (rn f base)
     (rn f (e 0)) (rn f (e 1)) (rn f tags) (rn f W) (rn f P) (rn f S) (rn f J) (rn f V) (rn f H)
     (rn f L) (rn f K) (rn f D) (rn f E) old dest (m _ incl) tagged paid src0 six0 labels vw lw (m _ qroom) tw
     (m _ sroom) source context_row (and_right _ _ _ (and_right _ _ _ tail)) formed).
Qed.
Print Assumptions write.
