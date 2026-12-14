(** Genuine dependent application. Invert the operator child's completed
    product formation and replay the checked physical source substitution. *)
From SourceInduction Require Export ArchiveRules.
From SourcePackets Require Application.
From BinderConstruction Require PhysicalCut Induction.
From TreePilot Require Complete Storage.
From RetainedCut Require Family Cut Seed.
From SelectedOriginal Require Forest.
From OriginalCutAllocation Require Price.
From LocalLookup Require AppGuards.
From CutTransform Require Projected.
From CutLocal Require CutProjection.
From OperandFrameWork Require Tables.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationLaws ArithmeticHornProofs ArithmeticExponentLaws.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation tree V R x j := (fact R (Succ V) Tree [x;j]).
Local Abbreviation U := (unary TSort).
Local Abbreviation pi := (binary TPi).
Local Abbreviation app := (binary TApp).

Lemma store_floor G V : derives G (Le V (capacity V)).
Proof.
 unfold capacity,ArithmeticFiniteSetActions.capacity. eapply transitive; [|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive; [apply ArithmeticCallBounds.forget_successor,reflexive|].
 eapply right_equality; [apply symmetry,ArithmeticMultiplicationLaws.successor_left|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma include_width G Q : derives G (Le Q (Complete.carrier (Family.price Q))).
Proof.
 eapply transitive; [|apply ArithmeticAdditionCancellation.extend_right].
 unfold Family.price,Cut.price,Price.destination,Price.budget. eapply transitive; [|apply ArithmeticTermTowerBounds.increasing].
 eapply transitive; [|apply ArithmeticTermTowerBounds.increasing]. eapply transitive; [|apply Forest.grow]. apply Graft.width.
Qed.
Local Opaque Family.price Complete.carrier.
Lemma witnessed G Q R V cap c d D t A g (m:derives G (model Q R (Succ Q)))
 (raw:derives G (tree Q R c (tj d D t A))) (fits:derives G (Le Q (Complete.carrier V)))
 (space:derives G (Le (capacity (Complete.carrier V)) cap))
 (wit:derives G (Complete.witness V (tj d D A (U g)))):
 derives G (completed cap c (tj d D t A)).
Proof.
 eapply ex_elim; [exact wit|]. unfold shift_formula; rewrite completed_ren.
 match goal with |-derives (?H::?C) _=>pose (mv:=under_binder G H); pose (input:=here C H) end.
 pose (M:=and_left _ _ _ (and_right _ _ _ input)).
 pose proof (and_left _ _ _ input) as table. pose proof (and_right _ _ _ (and_right _ _ _ input)) as has.
 moved mv m sm. moved mv raw rr.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ fits) sm M rr) as orig.
 pose proof (transitive _ _ _ _ (store_floor _ _) space) as Vbound.
 eapply (PhysicalCut.open_code _ _ _ _ _ _ _ has); intros J f reg h formed. rewrite completed_ren.
 moved h orig copied. moved h M large. moved h (mv _ Vbound) vc. moved h (mv _ space) tableFits.
 pose proof (h _ table) as table'. pose proof (transitive _ _ _ _ table' tableFits) as tb.
 eapply (write false _ _ _ _ _ _ _ _ Zero _ _ reg); [exact vc|exact tb|exact tableFits|exact large|exact copied|].
 apply and_intro; [exact copied|apply and_intro; [exact copied|exact formed]].
Qed.

Lemma applied G Q R out c d D n f x A B Y z reg arg
 (m:derives G (model Q R (Succ Q))) (raw:derives G (tree Q R c (tj d D (app f x) Y)))
 (site:derives G (AppGuards.packet Q R d D f x Y n A B))
 (family:derives G (tree Q R reg (tj d D (pi A B) (U z))))
 (argument:derives G (tree Q R arg (tj d D x A)))
 (budget:derives G (Le (it 377 Q) out)):derives G (completed out c (tj d D (app f x) Y)).
Proof.
 eapply (Tables.projected G Q R); intros J h T mv pm _. rewrite completed_ren.
 moved mv m sm. moved mv raw src. moved mv argument ar. moved mv family pr.
 pose proof (CutProjection.project _ _ _ _ _ _ sm pm ar) as arg0.
 pose proof (CutProjection.project _ _ _ _ _ _ sm pm pr) as pf.
 pose proof (mv _ site) as site0; rewrite AppGuards.packet_ren in site0.
 eapply (Application.source_rule _ _ _ _ _ _ _ _ _ _ _ _ _ _ sm pm site0 arg0 pf).
 intros K j g gv mw _ _ witness. rewrite completed_ren.
 moved mw sm sm'. moved mw src src'. moved mv budget bd. moved mw bd bd'.
 eapply (witnessed _ _ _ (Family.price (rn j (rn h Q)))); [exact sm'|exact src'|apply include_width|
 eapply transitive; [apply Application.write_cost|exact bd']|exact witness].
Qed.

Lemma from_children G Q R out c d D n f x A B Y
 (m:derives G (model Q R (Succ Q))) (raw:derives G (tree Q R c (tj d D (app f x) Y)))
 (site:derives G (AppGuards.packet Q R d D f x Y n A B))
 (op:derives G (decoded Q R d D f f (pi A B))) (arg:derives G (decoded Q R d D x x A))
 (budget:derives G (Le (it 377 Q) out)):derives G (completed out c (tj d D (app f x) Y)).
Proof.
 eapply (with_rows _ _ _ _ _ _ _ _ _ op); intros J h mv z reg l r forms; rewrite completed_ren.
 pose proof (mv _ arg) as ar; rewrite decoded_ren in ar. eapply (with_rows _ _ _ _ _ _ _ _ _ ar); intros K j mw a b x0 y0 rows0; rewrite completed_ren.
 moved mv m sm. moved mw sm sm'. moved mv raw src. moved mw src src'.
 moved mv budget cost. moved mw cost cost'. pose proof (mv _ site) as s. rewrite AppGuards.packet_ren in s.
 pose proof (mw _ s) as site'. rewrite AppGuards.packet_ren in site'.
 moved mw (and_right _ _ _ (and_right _ _ _ forms)) form.
 eapply applied; [exact sm'|exact src'|exact site'|exact form|exact (and_left _ _ _ rows0)|exact cost'].
Qed.

Definition shape6 := fst (snd (snd (snd (snd (snd (snd all_layouts)))))).
Lemma guards6 V R :
 ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ V)) (ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_application) =
 AppGuards.packet V R (Var 0) (Var 1) (Var 6) (Var 7) (Var 8) (Var 2) (Var 4) (Var 5).
Proof. unfold ArithmeticClauseInvariant.values; cbn [ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_application ArithmeticCheckerProgram.make map];
 unfold AppGuards.packet; cbn [ArithmeticClauseInvariant.formulas]; rewrite !ArithmeticHornInstanceSyntax.predicate_inst; reflexivity. Qed.
Theorem application_builder k (step:377<=k) : builder k original _ shape6.
Proof.
 open_rule shape6. pick_at f fits kids shape6 0 op. pick_at f fits kids shape6 1 arg.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ raw))))) as guards.
 change (derives G (rename_formula f (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ V)) (ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_application)))) in guards.
 rewrite guards6,AppGuards.packet_ren in guards.
 eapply (at_model G q); intros J h S mv bound dest. rewrite completed_ren.
 moved mv M sm. moved mv root raw'. pose (copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (mv _ fits) sm dest).
 pose proof (mv _ guards) as gg; rewrite AppGuards.packet_ren in gg.
 pose (a:=fun i=>Var (h (f i))). eapply (from_children _ _ S _ _ (a 0) (a 1) (a 2) (a 6) (a 7) (a 4) (a 5) (a 8)).
 - exact dest.
 - exact (copy _ _ raw').
 - unfold AppGuards.packet; cbn [ArithmeticClauseInvariant.formulas]; repeat (apply and_intro; [apply copy;pull gg|]); apply eq_reflexivity.
 - read_moved false mv op.
 - read_moved false mv arg.
 - eapply transitive; [apply ArithmeticTermTowerBounds.height_monotone; exact step|moved mv budget cost; exact cost].
Qed.
Print Assumptions witnessed.
Print Assumptions application_builder.
