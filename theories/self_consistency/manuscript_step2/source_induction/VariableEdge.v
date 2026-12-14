(** Weaken the actual formation tree along one original lookup extension.
    The zero lookup determines the weakened declaration without a choice
    of image or grade. *)
From SourceInduction Require Export SortRows.
From SubstitutionBinders Require Import Ops.
From OperandOffset Require Original Caller OffsetFacts.
From OperandFrameWork Require Funding Fixed External Internal Tables Resources.
From CompletedOffset Require Table.
From OriginalCutAllocation Require Price Root AtRoot.
From BinderConstruction Require Weakening ShiftOne Induction.
From OriginalContext Require Descent Declaration.
From ProjectedWF Require SameW.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticSelectedVariableClassifier ArithmeticContextSuccessorView
 ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionCarrier ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation rr Q R op xs := (fact R (Succ Q) op xs).
Local Abbreviation one := (Succ Zero).

Lemma in_world G e d ds D A t X g gv c b
 (w:derives G (World.ready e)) (aux:derives G (Tables.rows (e 6) (Tables.aux e)))
 (dn:derives G (old e Natural [d;e 18])) (sn:derives G (old e Natural [ds;Succ (e 18)]))
 (ctx:derives G (old e Context [Succ (e 18);ext D A])) (sc:derives G (old e Scope [e 18;t]))
 (grade:derives G (old e Natural [g;gv])) (image:derives G (old e Shift [Zero;t;X]))
 (before:derives G (source e c (tj d D t (U g)))) (after:derives G (source e b (cj ds (ext D A)))):
 derives G (Projected.member (e 4) (Succ (e 2)) (tj ds (ext D A) X (U g))).
Proof.
 pose (cfg:=and_left _ _ _ w). pose (sm:=ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e) cfg).
 pose (parent:=ArithmeticContextSuccessorView.children _ _ _ _ _ _ sm ctx).
 pose (ct:=and_left _ _ _ parent). pose (sa:=and_right _ _ _ parent).
 pose (db:=ltac:(slot 2 w):derives G (model (e 2) (e 3) (Succ (e 2)))).
 pose (dp:=ltac:(slot 3 w):derives G (Projected.model (e 2) (e 3) (e 4))).
 pose (wf:=SameW.typing_wf _ _ _ _ _ _ _ _ db dp (Weakening.project_tree _ _ _ _ w before)).
 pose (init:=External.initial _ _ _ _ w aux dn ct wf).
 pose (cap:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural _ 1 sn)).
 pose (oneFits:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone G Zero (e 18) (zero _ _)) cap).
 pose (prom:=fun op xs=>ArithmeticRawSubstitutionCarrier.original_fact G (LiveFrames.config e) op xs cfg).
 pose (block:=Weakening.snoc_scoped _ _ d D d D Zero ds (e 18) A w init
   (prom _ _ dn) (prom _ _ sn) (External.old_at _ _ _ _ w ctx) (Weakening.project_tree _ _ _ _ w after) oneFits sa).
 pose (s:=Caller.address d D ds (ext D A) one).
 pose (frame:=and_left _ _ _ block : derives G (fr Fixed.template s e)).
 assert (paid:forall i,i<6 -> derives G (Le (s i) (e 5))).
 { intros [|[|[|[|[|[|i]]]]]] h;try lia;
   first [exact (Internal.idx _ _ _ _ 0 w dn)|exact (Internal.idx _ _ _ _ 1 w ct)|
          exact (Internal.idx _ _ _ _ 0 w sn)|exact (Internal.idx _ _ _ _ 1 w ctx)|
          apply zero|exact (transitive _ _ _ _ oneFits (Resources.raw_small _ _ w))]. }
 pose (shift:=ShiftOne.named _ _ Zero (e 18) t X w oneFits (zero _ _) sc image).
 assert (ug:derives G (Le (U g) (e 0))) by (in_label before).
 pose (sort:=OffsetFacts.fixed_sort _ _ s (e 18) g gv w (Fixed.classification _ _ _ _ w frame dn) grade
   (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural _ 1 dn)) ug).
 exact (Original.operand _ Fixed.template e c s t (U g) X (U g) Fixed.small Fixed.destination
    Fixed.classification Table.fixed_rules w before frame paid shift sort).
Qed.

Lemma weaken G Q R d n ds D A t X g gv c b
 (m:derives G (model Q R (Succ Q))) (dn:derives G (rr Q R Natural [d;n]))
 (sn:derives G (rr Q R Natural [ds;Succ n])) (ctx:derives G (rr Q R Context [Succ n;ext D A]))
 (sc:derives G (rr Q R Scope [n;t])) (grade:derives G (rr Q R Natural [g;gv]))
 (image:derives G (rr Q R Shift [Zero;t;X]))
 (before:derives G (rr Q R Tree [c;tj d D t (U g)])) (after:derives G (rr Q R Tree [b;cj ds (ext D A)])):
 derives G (AtRoot.returned Q (tj ds (ext D A) X (U g))).
Proof.
 eapply (Root.allocate _ Q R n d D (U g) t _ m sc (within _ _ _ _ _ 1 before)).
 intros J f O F S0 C T W H P e mv world _. rewrite AtRoot.returned_ren.
 eapply (Funding.unpack J e);intros K j tabs mj funds. rewrite AtRoot.returned_ren.
 pose (ee:=Funding.place (acted j e) tabs).
 assert (w:derives K (World.ready ee)) by (pose proof (mj _ world) as z;rewrite World.ready_ren in z;exact z).
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename,
   !ArithmeticArgumentPruning.unary_rename.
 unfold AtRoot.returned. rewrite <-Price.dest_ren.
 eapply (Complete.regenerate K (ee 2) (ee 3) (ee 4));[slot 2 w|slot 3 w|].
 eapply (in_world _ ee (rn j (rn f d)) _ _ _ (rn j (rn f t)) _ _ (rn j (rn f gv)) (rn j (rn f c)) (rn j (rn f b)));
   [exact w|exact funds|..].
 all: first [moved mv dn a;moved mj a z;exact z|moved mv sn a;moved mj a z;exact z|
    moved mv ctx a;moved mj a z;exact z|moved mv sc a;moved mj a z;exact z|
    moved mv grade a;moved mj a z;exact z|moved mv image a;moved mj a z;exact z|
    moved mv before a;moved mj a z;exact z|moved mv after a;moved mj a z;exact z].
Qed.
Print Assumptions weaken.

Definition width Q := Complete.carrier (Price.destination Q).
Lemma width_ren Q f : rn f (width Q)=width (rn f Q).
Proof. unfold width;rewrite Complete.carrier_ren,Price.dest_ren;reflexivity. Qed.
Lemma read G Q W S j (found:derives G (AtRoot.returned Q j))
 (consumer:derives G (model W S (Succ W))) (fit:derives G (Le (width Q) W)):
 derives G (Induction.actual W S j).
Proof.
 eapply ex_elim;[exact found|]. unfold shift_formula;rewrite Induction.actual_ren.
 match goal with |-derives (?H::?C) _=>pose (mv:=under_binder G H);pose (p:=and_right _ _ _ (here C H)) end.
 pose (sm:=and_left _ _ _ p). eapply (PhysicalCut.open_code _ _ _ _ _ _ _ (and_right _ _ _ p)).
 intros K f c mf src. rewrite Induction.actual_ren. moved mf sm m. moved mv consumer d0. moved mf d0 dest.
 apply (Induction.enter _ _ _ c). exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mf _ (mv _ fit)) m dest src).
Qed.
Theorem newest G Q R W S d n ds D A X b Z
 (m:derives G (model Q R (Succ Q))) (consumer:derives G (model W S (Succ W))) (fit:derives G (Le (width Q) W))
 (dn:derives G (rr Q R Natural [d;n])) (sn:derives G (rr Q R Natural [ds;Succ n]))
 (ctx:derives G (rr Q R Context [Succ n;ext D A])) (lookup:derives G (rr Q R Lookup [ext D A;Zero;X]))
 (after:derives G (rr Q R Tree [b;cj ds (ext D A)]))
 (use:forall J f g,extends G J f->derives J (Induction.actual (rn f W) (rn f S)
   (tj (rn f ds) (ext (rn f D) (rn f A)) (rn f X) (U g)))->derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (shift:=ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ m lookup).
 pose (sc:=and_right _ _ _ (ArithmeticContextSuccessorView.children _ _ _ _ _ _ m ctx)).
 eapply (Descent.open_found _ _ _ _ _ _ _ _ (Declaration.from_wf _ _ _ _ _ _ _ _ _ m dn sn after)).
 intros J f c g gv mf _ src grade.
 eapply (use J f g mf),read;[|moved mf consumer dest;exact dest|pose proof (mf _ fit) as fit0;
   change (derives J (Le (rn f (width Q)) (rn f W))) in fit0;rewrite width_ren in fit0;exact fit0].
 eapply (weaken _ (rn f Q) (rn f R) (rn f d) (rn f n) _ _ _ (rn f A) _ _ gv c (rn f b)).
 all: first [moved mf m sm;exact sm|moved mf dn nn;exact nn|moved mf sn ss;exact ss|moved mf ctx cc;exact cc|
  moved mf sc scope;exact scope|exact grade|moved mf shift image;exact image|exact src|moved mf after wf;exact wf].
Qed.
Print Assumptions newest.
