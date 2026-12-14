(** The sort classifier of a source product or equality can be built from the
    literal context subtree. A single-premise graft suffices for rule 2. *)
From SourceInduction Require Export ApplicationRule.
From SignedPacket Require Graft Conversion SourceRule.
From CutTransform Require Import Expansion.
From CutReplay Require Import PriceValue.
From SubstitutionBinders Require Import Ops.
From RetainedCut Require Seed Cut.
From BinderConstruction Require Induction.
From OriginalContext Require Subtree Declaration Descent.
From ProjectedWF Require Labels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation tree V R x j := (fact R (Succ V) Tree [x;j]).
Local Abbreviation rr R V op xs := (fact R (Succ V) op xs).
Local Abbreviation U := (unary TSort).
Local Opaque Seed.pad fact.

Lemma unary_node G Q R S r j x h (M:derives G (model Q R (Succ Q)))
 (big:derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
 (rule:derives G (rr R Q Rule [r;j;codes [h]])) (kid:derives G (tree Q R x h)):
 derives G (tree (Seed.pad Q) S (Expansion.tree j r (codes [x])) j).
Proof.
 pose (a:=SubstRules.assign [r;j;x;h]).
 assert (caps:forall i,derives G (Le (a i) Q)).
 { intros [|[|[|[|i]]]]; unfold a,SubstRules.assign; cbn [nth];
   first [exact (Graft.field _ _ _ _ _ 0 rule)|exact (Graft.field _ _ _ _ _ 1 rule)|
    exact (Graft.field _ _ _ _ _ 0 kid)|exact (Graft.field _ _ _ _ _ 1 kid)|destruct i; apply zero]. }
 pose (copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (Graft.width G Q) M big).
 Ltac charge1 t a caps := exact (Seed.charge _ _ t a _ eq_refl ltac:(rewrite PriceValue.replay_value; vm_compute; lia) caps).
 assert (nilrow:derives G (rr S (Seed.pad Q) Children [codes [];codes []])).
 { apply Expansion.nil_row; [exact big|charge1 (invoke Children [codes [];codes []]) a caps]. }
 eapply Expansion.node_row; [exact big|apply copy,rule| |charge1 (invoke Tree [Expansion.tree (Var 1) (Var 0) (codes [Var 2]);Var 1]) a caps].
 eapply Expansion.cons_row; [exact big|exact (copy _ _ kid)|exact nilrow|charge1 (invoke Children [codes [Var 2];codes [Var 3]]) a caps].
Qed.

Lemma sort_clause G Q R T d D n g gv (M:derives G (model Q R (Succ Q)))
 (mid:derives G (model (Seed.pad Q) T (Succ (Seed.pad Q))))
 (dn:derives G (rr R Q Natural [d;n])) (ct:derives G (rr R Q Context [n;D])) (ng:derives G (rr R Q Natural [g;gv])):
 derives G (rr T (Seed.pad Q) Rule [pair_term (nc 2) (codes [d;D;g]);tj d D (U g) (U (nc 0));codes [cj d D]]).
Proof.
 eapply (Graft.rule_row G Q R T ArithmeticCheckerRules.rule_sort 67 (SubstRules.assign [d;D;n;Zero;g;gv]));
 [apply nth_error_In with 2;reflexivity|reflexivity|reflexivity|exact M|exact mid| |apply eq_reflexivity|].
 - intros [|[|[|[|[|[|i]]]]]]; unfold SubstRules.assign;cbn [nth]; first [apply zero|
   exact (Graft.field _ _ _ _ _ 0 dn)|exact (Graft.field _ _ _ _ _ 1 dn)|exact (Graft.field _ _ _ _ _ 1 ct)|
   exact (Graft.field _ _ _ _ _ 0 ng)|exact (Graft.field _ _ _ _ _ 1 ng)|destruct i;apply zero].
 - change (derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ Q))
   [invoke Natural [d;n];invoke Context [n;D];invoke Natural [g;gv]])).
   cbn [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map]; rewrite !ArithmeticHornInstanceSyntax.predicate_inst.
   repeat (apply and_intro; [assumption|]); apply eq_reflexivity.
Qed.
Lemma classify_sort G Q R T S k c d D n g gv (M:derives G (model Q R (Succ Q)))
 (mid:derives G (model (Seed.pad Q) T (Succ (Seed.pad Q))))
 (big:derives G (model (Seed.pad (Seed.pad Q)) S (Succ (Seed.pad (Seed.pad Q)))))
 (origin:derives G (tree Q R c (Labels.code k d D)))
 (dn:derives G (rr R Q Natural [d;n])) (ct:derives G (rr R Q Context [n;D])) (ng:derives G (rr R Q Natural [g;gv])):
 derives G (Induction.actual (Seed.pad (Seed.pad Q)) S (tj d D (U g) (U (nc 0)))).
Proof.
 pose proof (sort_clause _ _ _ _ _ _ _ _ _ M mid dn ct ng) as rule.
 eapply ex_elim; [exact (Subtree.from_tree _ _ _ _ _ _ _ M origin)|]. unfold shift_formula; rewrite Induction.actual_ren,!Seed.pad_ren.
 match goal with |-derives (?H::?J) _=>pose (mv:=under_binder G H);pose (wf:=and_right _ _ _ (here J H)) end.
 moved mv M sm. moved mv mid m1. rewrite Seed.pad_ren in m1. moved mv big m2. rewrite !Seed.pad_ren in m2.
 moved mv rule ru. rewrite Seed.pad_ren in ru.
 eapply Induction.enter,unary_node; [exact m1|exact m2|exact ru|].
 eapply ArithmeticModelCarrier.original_fact; [apply Graft.width|exact sm|exact m1|exact wf].
Qed.
(** Read predecessor legality as well as the last declaration's formation.
    Reapplying this operation follows strictly smaller original proof codes. *)
Lemma prefix G V R c k d n ds D A (m:derives G (model V R (Succ V)))
 (dn:derives G (rr R V Natural [d;n])) (sn:derives G (rr R V Natural [ds;Succ n]))
 (src:derives G (tree V R c (Labels.code k ds (binary GExtend D A)))):
 derives G (And (Declaration.found V R c d D A) (Subtree.has V R c d D)).
Proof.
 pose proof (Descent.from_tree _ _ _ _ _ _ _ _ _ _ m dn sn src) as field.
 apply and_intro; [exact field|]. eapply (Descent.open_found _ _ _ _ _ _ _ _ field); intros J f x g gv mv below tr num.
 rewrite Subtree.has_ren. moved mv m M. eapply Subtree.grow; [apply ArithmeticCallBounds.forget_successor;exact below|].
 eapply (Subtree.from_tree _ _ _ x (Labels.typing (pair_term (rn f A) (U g)))); [exact M|exact tr].
Qed.
Print Assumptions classify_sort.
Print Assumptions prefix.

Lemma chain G J K f h (a:extends G J f) (b:extends J K h):extends G K (fun i=>h (f i)).
Proof. intros F P. rewrite <-ArithmeticDomainSyntax.rename_formula_comp. exact (b _ (a _ P)). Qed.
Lemma pads G Q Z
 (use:forall J f T S, extends G J f ->
 derives J (model (Seed.pad (rn f Q)) T (Succ (Seed.pad (rn f Q)))) ->
 derives J (Le S (capacity (Seed.pad (Seed.pad (rn f Q))))) ->
 derives J (model (Seed.pad (Seed.pad (rn f Q))) S (Succ (Seed.pad (Seed.pad (rn f Q))))) ->
 derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (at_model G (Seed.pad Q)); intros J f T mf _ mid. rewrite Seed.pad_ren in mid.
 eapply (at_model J (Seed.pad (Seed.pad (rn f Q)))); intros K h S mh bound big.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. eapply (use _ _ _ _ (chain _ _ _ _ _ mf mh)).
 all: rewrite <-rename_term_comp; first [moved mh mid m1; rewrite Seed.pad_ren in m1;exact m1|
 rewrite !Seed.pad_ren in bound;exact bound|rewrite !Seed.pad_ren in big;exact big].
Qed.

Lemma actual_rows G Q R d D t u A g
 (left:derives G (Induction.actual Q R (tj d D t A))) (right:derives G (Induction.actual Q R (tj d D u A)))
 (reg:derives G (Induction.actual Q R (tj d D A (U g)))):derives G (PacketRows.decoded Q R d D t u A).
Proof.
 eapply ex_elim; [exact left|]. unfold shift_formula;rewrite PacketRows.decoded_ren.
 match goal with |-derives (?H::?J) _=>pose (mf:=under_binder G H);pose (lhs:=and_right _ _ _ (here J H)) end.
 pose proof (mf _ right) as rr0;rewrite Induction.actual_ren in rr0. eapply ex_elim; [exact rr0|].
 unfold shift_formula;rewrite PacketRows.decoded_ren.
 match goal with |-derives (?H::?J) _=>pose (rhs:=and_right _ _ _ (here J H)) end.
 match goal with |-derives (?H::map _ ?J) _=>pose (mh:=under_binder J H) end.
 pose proof (mf _ reg) as r;rewrite Induction.actual_ren in r. pose proof (mh _ r) as r';rewrite Induction.actual_ren in r'.
 eapply ex_elim; [exact r'|]. unfold shift_formula;rewrite PacketRows.decoded_ren.
 match goal with |-derives (?H::?J) _=>pose (formed:=and_right _ _ _ (here J H)) end.
 match goal with |-derives (?H::map _ ?J) _=>pose (mj:=under_binder J H) end.
 moved mh lhs l0. moved mj l0 l1. moved mj rhs r1. eapply emit;[exact l1|exact r1|exact formed].
Qed.
Lemma sorted G Q R out c d D n t g gv
 (m:derives G (model Q R (Succ Q))) (origin:derives G (tree Q R c (tj d D t (U g))))
 (dn:derives G (rr R Q Natural [d;n])) (ct:derives G (rr R Q Context [n;D])) (ng:derives G (rr R Q Natural [g;gv]))
 (room:derives G (Le (ArithmeticTermTowerBounds.iterate 34 Q) out)):
 derives G (completed out c (tj d D t (U g))).
Proof.
 eapply (pads G Q); intros J f T S mf m1 bound m2. rewrite completed_ren.
 moved mf m sm. moved mf origin src. moved mf dn ds. moved mf ct ctx. moved mf ng gr. moved mf room budget0.
 pose proof (classify_sort J (rn f Q) _ T S (Labels.typing (pair_term (rn f t) (U (rn f g)))) _ _ _ _ _ _ sm m1 m2 src ds ctx gr) as reg.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (widen_price _ _) sm m2 src) as parent.
 pose proof (transitive _ _ _ _ (SourceRule.storage_price J (rn f Q)) budget0) as storage.
 eapply (from_decoded false J _ S _ _ _ _ _ Zero); [eapply transitive; [apply store_floor|exact storage]|
 exact (transitive _ _ _ _ bound storage)|exact storage|exact m2|exact parent|].
 eapply (actual_rows _ _ _ _ _ _ _ _ (nc 0));[eapply Induction.enter;exact parent|eapply Induction.enter;exact parent|exact reg].
Qed.
Definition shape2 := fst (snd (snd all_layouts)).
Definition shape4 := fst (snd (snd (snd (snd all_layouts)))).
Lemma and_ren f A B : rename_formula f (And A B) = And (rename_formula f A) (rename_formula f B).
Proof. reflexivity. Qed.
Lemma original_inst R n op xs : inst (invoke op xs) (ArithmeticHornInstanceSyntax.predicate R n) = fact R n op xs.
Proof. apply ArithmeticHornInstanceSyntax.predicate_inst. Qed.
Ltac local_guards cl input0 f V R name :=
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input0))))) as name;
 lazymatch type of input0 with derives ?C _ => change (derives C (rename_formula f (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ V)) (ArithmeticHornProofs.premises cl)))) in name end;
 cbn [ArithmeticClauseInvariant.values ArithmeticHornProofs.premises cl ArithmeticCheckerProgram.make ArithmeticClauseInvariant.formulas map] in name;
 rewrite !original_inst in name; cbn [rename_formula] in name;
 rewrite !fact_rename in name; cbn [map rename_term] in name.
Theorem product_builder k (step:34<=k):builder k OriginalPackets.original _ shape4.
Proof.
 open_rule shape4. lazymatch goal with inp:derives _ (rename_formula _ (evidence _ _ _ _ _ _)) |- _ => local_guards ArithmeticCheckerRules.rule_product inp f V R gd end.
 eapply (sorted _ _ _ _ _ _ _ (Var (f 2)) _ _ (Var (f 10))); [exact M|exact root|pull gd|pull gd|pull gd|].
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact fits|].
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact step|exact budget].
Qed.
Theorem sort_builder k (step:48<=k):builder k OriginalPackets.original _ shape2.
Proof.
 open_rule shape2. lazymatch goal with inp:derives _ (rename_formula _ (evidence _ _ _ _ _ _)) |- _ => local_guards ArithmeticCheckerRules.rule_sort inp f V R gd end.
 eapply (at_model G (Seed.pad (rn f V))); intros J h T mh _ mid. rewrite completed_ren. rewrite Seed.pad_ren in mid.
 moved mh M sm. moved mh root src. pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (Graft.width _ _) sm mid).
 moved mh gd guards. eapply (sorted _ _ _ _ _ _ _ (Var (h (f 2))) _ _ Zero);
 [exact mid|exact (cp _ _ src)|apply cp;pull guards|apply cp;pull guards|apply Seed.zero_row,mid|].
 moved mh fits Vq. moved mh budget bgt.
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone,Seed.ceiling|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add. eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact Vq|].
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact step|exact bgt].
Qed.
Print Assumptions sort_builder.
Print Assumptions product_builder.
