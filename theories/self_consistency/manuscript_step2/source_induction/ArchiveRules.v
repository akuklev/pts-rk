(** The archived tag-15 implementation supplies both tag-7 endpoint trees.
    The parent retains its input proof code even if a helper regenerated it. *)
From SourceInduction Require Export RuleAssembly.
From SignedPacket Require Graft Packet Conversion SourceRule.
From RetainedCut Require Seed.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation tree V R x j := (fact R (Succ V) Tree [x;j]).
Local Abbreviation U := (unary TSort).
Local Opaque Conversion.price Seed.pad.

Lemma read_root G cap c j Q R (P:derives G (completed cap c j)) (fit:derives G (Le cap Q))
 (M:derives G (model Q R (Succ Q))):derives G (tree Q R c j).
Proof. eapply (open_packet _ _ _ _ _ P); intros J f mv a bounds B; rewrite fact_rename.
 moved mv M MM. eapply ArithmeticModelCarrier.original_fact; [eapply transitive; [exact (bounds 9 ltac:(lia))|exact (mv _ fit)]|
  exact (and_left _ _ _ (and_right _ _ _ B))|exact MM|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ B)))].
Qed.

Definition codes4 x l r a (n:nat) : term := match n with 0=>x|1=>l|2=>r|_=>a end.
Definition signed V R d D t u A := ArithmeticBoundedQuantifierBlocks.exists_block 5 V
 (Packet.rows (up 5 R) (up 5 V) (Conversion.claims (up 5 d) (up 5 D) (up 5 t) (up 5 u) (up 5 A)
  (Var 4) (codes4 (Var 3) (Var 2) (Var 1) (Var 0)))).
Lemma typing_sub d D t A s : subst_term s (tj d D t A)=tj (subst_term s d) (subst_term s D) (subst_term s t) (subst_term s A).
Proof. reflexivity. Qed.
Lemma equality_sub d D t u A s : subst_term s (ej d D t u A)=ej (subst_term s d) (subst_term s D) (subst_term s t) (subst_term s u) (subst_term s A).
Proof. reflexivity. Qed.
Lemma signed_sub V R d D t u A s:subst_formula s (signed V R d D t u A) =
 signed (subst_term s V) (subst_term s R) (subst_term s d) (subst_term s D) (subst_term s t) (subst_term s u) (subst_term s A).
Proof. unfold signed; rewrite ArithmeticGroundHornSyntax.block_subst; cbn [Conversion.claims Packet.rows subst_formula];
 rewrite !fact_subst; cbn [map subst_term]; rewrite !typing_sub,!equality_sub,ArithmeticTypedVariable.unary_subst; rewrite !ArithmeticGroundHornSyntax.lifted_up; reflexivity. Qed.
Lemma signed_ren V R d D t u A f : rename_formula f (signed V R d D t u A)=
 signed (rn f V) (rn f R) (rn f d) (rn f D) (rn f t) (rn f u) (rn f A).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,signed_sub,!ArithmeticSubstitutionComposition.term_variables; reflexivity. Qed.
Lemma save_signed G V R d D t u A g reg x y c (raw:derives G (tree V R c (ej d D t u A)))
 (row:derives G (rows V R d D t u A g reg x y)):derives G (signed V R d D t u A).
Proof.
 pose proof (and_left _ _ _ row) as L. pose proof (and_left _ _ _ (and_right _ _ _ row)) as H.
 pose proof (and_right _ _ _ (and_right _ _ _ row)) as F.
 pose (s:=fun n:nat=>match n with 0=>reg|1=>y|2=>x|3=>c|_=>g end).
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ s).
 - intros [|[|[|[|i]]]] _; unfold s; first [exact (within _ _ _ _ _ 0 F)|exact (within _ _ _ _ _ 0 H)|
    exact (within _ _ _ _ _ 0 L)|exact (within _ _ _ _ _ 0 raw)|in_label F].
 - cbn [Conversion.claims Packet.rows subst_formula]; rewrite !fact_subst; cbn [map subst_term]; rewrite !typing_sub,!equality_sub,ArithmeticTypedVariable.unary_subst; rewrite !ArithmeticLocalAssignments.assign_up.
   repeat (apply and_intro; [assumption|]); apply eq_reflexivity.
Qed.
Lemma from_pick G q R d D t u A (M:derives G (model q R (Succ q))) (p:derives G (pick q (ej d D t u A))):
 derives G (signed q R d D t u A).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact p]. unfold ArithmeticQuantifierBlocks.raise; rewrite signed_ren.
 let H:=top_h in pose proof H as child.
 match goal with |- derives (?H::?C) _=> pose (m:=under_block 1 G q H) end.
 moved m M MM. pose proof (read_root _ _ _ _ _ _ child (reflexive _ _) MM) as raw.
 pose proof (read true _ _ _ (up 1 d) (up 1 D) (up 1 t) (up 1 u) (up 1 A) _ _ child (reflexive _ _) MM) as dec.
 eapply (with_rows _ _ _ _ _ _ _ _ _ dec); intros J f mv g reg x y row. rewrite signed_ren.
 eapply save_signed; [moved mv raw rr; exact rr|exact row].
Qed.
Lemma open_signed G V R d D t u A Z (s:derives G (signed V R d D t u A))
 (use:forall J f,extends G J f -> forall g p,derives J (Packet.rows (rn f R) (rn f V)
 (Conversion.claims (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) g p)) -> derives J (rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact s].
 apply (use _ _ (under_block 5 G V _) (Var 4) (codes4 (Var 3) (Var 2) (Var 1) (Var 0))); apply here. Qed.
Local Transparent Conversion.price.
Lemma widen_price G Q : derives G (Le Q (Conversion.price Q)).
Proof. unfold Conversion.price; eapply transitive; apply Graft.width. Qed.
Local Opaque Conversion.price.
Lemma rule15_rows G Q R S d D n t u A B g gv
 (sm:derives G (model Q R (Succ Q))) (dest:derives G (model (Conversion.price Q) S (Succ (Conversion.price Q))))
 (site:derives G (Conversion.guards R Q d D n t u A B g gv))
 (p:derives G (signed Q R d D t u A)) (q:derives G (signed Q R d D A B (U g))):
 derives G (decoded (Conversion.price Q) S d D t u B).
Proof.
 eapply (open_signed _ _ _ _ _ _ _ _ _ p); intros J f mv a x first; rewrite decoded_ren,SourceRule.price_ren.
 pose proof (mv _ q) as second; rewrite signed_ren in second.
 eapply (open_signed _ _ _ _ _ _ _ _ _ second); intros K h m b y last; rewrite decoded_ren,SourceRule.price_ren.
 moved mv sm sm1. moved m sm1 sm2. moved mv dest dst. 
 rewrite SourceRule.price_ren in dst. moved m dst big. rewrite SourceRule.price_ren in big.
 pose proof (mv _ site) as guards; rewrite SourceRule.guards_ren in guards. pose proof (m _ guards) as guard; rewrite SourceRule.guards_ren in guard.
 pose proof (m _ first) as one. rewrite Packet.rows_ren,SourceRule.claims_ren in one.
 pose proof (SourceRule.in_checker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sm2 big guard one last) as ready.
 pose proof (and_right _ _ _ ready) as extra_rows. eapply emit; [exact (and_left _ _ _ extra_rows)|
 exact (and_left _ _ _ (and_right _ _ _ extra_rows))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ extra_rows)))].
Qed.

Lemma close15 G Q R out c d D n t u A B g gv (budget:derives G (Le (it 34 Q) out))
 (sm:derives G (model Q R (Succ Q))) (raw:derives G (tree Q R c (ej d D t u B)))
 (site:derives G (Conversion.guards R Q d D n t u A B g gv))
 (p:derives G (signed Q R d D t u A)) (q:derives G (signed Q R d D A B (U g))):
 derives G (completed out c (ej d D t u B)).
Proof.
 pose proof (transitive _ _ _ _ (SourceRule.storage_price _ _) budget) as space.
 pose proof (transitive _ _ _ _ (SourceRule.checker_price G Q)
  (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 28 34 ltac:(lia) G Q) budget)) as big.
 eapply (at_model G (Conversion.price Q)); intros J f S mv bound dest.
 rewrite completed_ren. rewrite SourceRule.price_ren in dest,bound. moved mv sm SM. moved mv raw raw'.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (widen_price _ _) SM dest raw') as parent.
 pose proof (mv _ site) as site'; rewrite SourceRule.guards_ren in site'.
 pose proof (mv _ p) as pp; rewrite signed_ren in pp. pose proof (mv _ q) as qq; rewrite signed_ren in qq.
 pose proof (rule15_rows _ _ _ _ _ _ _ _ _ _ _ _ _ SM dest site' pp qq) as done.
 moved mv big cost. rewrite SourceRule.price_ren in cost. pose proof (mv _ space) as table.
 change (derives J (Le (capacity (rn f (Conversion.price Q))) (rn f out))) in table. rewrite SourceRule.price_ren in table.
 eapply (from_decoded true _ _ S); [exact cost|exact (transitive _ _ _ _ bound table)|exact table|exact dest|exact parent|exact done].
Qed.

Definition shape15 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts))))))))))))))).
Local Abbreviation v := Var.
Lemma guards_exact V R :
 ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ V)) (ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_equality_conversion) =
 Conversion.guards R V (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9).
Proof. unfold ArithmeticClauseInvariant.values; cbn [ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_equality_conversion ArithmeticCheckerProgram.make map];
 unfold Conversion.guards; cbn [ArithmeticClauseInvariant.formulas]; rewrite !ArithmeticHornInstanceSyntax.predicate_inst; reflexivity. Qed.
Ltac pull H := first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in pull K].
Theorem equality_conversion_builder k (step:34<=k) : builder k original _ shape15.
Proof.
 open_rule shape15. pick_at f fits kids shape15 0 p. pick_at f fits kids shape15 1 s.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ raw))))) as guards.
 change (derives G (rename_formula f (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ V)) (ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_equality_conversion)))) in guards.
 rewrite guards_exact,SourceRule.guards_ren in guards.
 eapply (at_model G q); intros J h S mv bound dest. rewrite completed_ren.
 moved mv M sm. moved mv root raw'. pose (copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (mv _ fits) sm dest).
 pose proof (mv _ guards) as gg; rewrite SourceRule.guards_ren in gg.
 pose (a:=fun i=>v (h (f i))). eapply (close15 _ _ S _ _ (a 0) (a 1) (a 2) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)); [eapply transitive; [apply ArithmeticTermTowerBounds.height_monotone;exact step|moved mv budget bgt;exact bgt]|
 exact dest|exact (copy _ _ raw')| | |].
 - unfold Conversion.guards; cbn [ArithmeticClauseInvariant.formulas]; repeat (apply and_intro; [apply copy;pull gg|]); apply eq_reflexivity.
 - eapply from_pick; [exact dest|pose proof (mv _ p) as moved'; rewrite pick_ren in moved'; exact moved'].
 - eapply from_pick; [exact dest|pose proof (mv _ s) as moved'; rewrite pick_ren in moved'; exact moved'].
Qed.
Print Assumptions equality_conversion_builder.
