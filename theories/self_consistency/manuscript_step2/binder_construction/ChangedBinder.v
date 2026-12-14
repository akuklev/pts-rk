(** Change a declaration in an arbitrary original typing or equality tree.
    Insert the new declaration underneath the old body's binder, then cut
    the converted newest variable into the reindexed body. *)
From SubstitutionBinders Require Import Ops.
From SignedPacket Require Graft Conversion.
From RetainedCut Require Seed.
From OperandOffset Require Caller OffsetFacts BetaNode.
From OperandFrameWork Require Fixed Internal External Tables Resources.
From ProjectedWF Require SameW.
From OriginalCutAllocation Require AtRoot.
From TreePilot Require Complete.
From BinderConstruction Require LocalRules Insertion Weakening PhysicalCut.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticRawSubstitutionCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation lab := CutConversion.Children.label.
Local Abbreviation dom := (binary GExtend).
Local Abbreviation U := (unary TSort).
Definition newest := unary TVar (nc 0).
Local Abbreviation one := (Succ Zero).
Local Abbreviation pr e := (Projected.member (e 4) (Succ (e 2))).
Local Opaque Seed.pad Complete.carrier.

Section Binder.
Variables (e:nat->term) (M:term) (q:bool) (d ds dd D A N a av g gv X Y t u B t1 u1 B1 r edge p:term).
Let n := e 18.
Let E := dom D N.
Let outer := Caller.address d D ds E one.
Let inner := Internal.family outer ds A X dd.
Definition cut_args := SubstRules.assign [ds;Succ n;dd;E;X;newest;t1;t;u1;u;B1;B].
Definition inputs := formulas [
 World.ready e; Tables.rows (e 6) (Tables.aux e); model (Seed.pad (e 6)) M (Succ (Seed.pad (e 6)));
 old e Natural [d;n];old e Natural [ds;Succ n];old e Context [n;D];old e Context [Succ n;dom D A];
 old e Scope [n;A];old e Scope [n;N];old e Natural [a;av];old e Natural [g;gv];
 OffsetFacts.hit e outer A X;OffsetFacts.hit e outer N Y;
 OffsetFacts.hit e inner t t1;OffsetFacts.hit e inner u u1;OffsetFacts.hit e inner B B1;
 raw e Natural [nc 0;Zero];raw e Lookup [E;Zero;Y];raw e Scope [Succ n;Y];
 raw e Scope [Succ n;U g];raw e Natural [dd;Succ (Add n one)];
 PhysicalCut.guards (e 7) (e 6) cut_args;
 source e r (tj d D N (U a));source e edge (ej d D A N (U g));source e p (lab q ds (dom D A) t u B)].

Definition answer := AtRoot.returned (Complete.carrier (e 2)) (lab q ds E t u B).

Theorem from_three G (inrows:derives G inputs) : derives G answer.
Proof.
 pose(w:=ltac:(slot 0 inrows):derives G (World.ready e)).
 pose(small:=ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e)(and_left _ _ _ w)).
 pose(rawM:=Ops.raw_model G e w).
 pose(big:=ltac:(slot 2 w):derives G (model(e 2)(e 3)(Succ(e 2)))).
 pose(pm:=ltac:(slot 3 w):derives G (Projected.model(e 2)(e 3)(e 4))).
 pose(mid:=ltac:(slot 2 inrows):derives G (model(Seed.pad(e 6)) M (Succ(Seed.pad(e 6))))).
 pose(prom:=fun op xs=>ArithmeticRawSubstitutionCarrier.original_fact G (LiveFrames.config e) op xs (and_left _ _ _ w)).
 pose(wide:=fun op xs=>External.widen G e op xs w).
 assert (room : derives G (Le (Seed.pad(e 6)) (e 2))).
 { eapply transitive;[apply Seed.ceiling|]. eapply transitive;[apply monotone;slot 8 w|].
   eapply transitive;[apply (height_monotone 14 135);lia|slot 7 w]. }
 pose(rule:=fun xs=>ArithmeticModelCarrier.original_fact G _ _ M (e 3) Rule xs room mid big).
 pose(dn:=ltac:(slot 3 inrows):derives G (old e Natural[d;n])).
 pose(sn:=ltac:(slot 4 inrows):derives G (old e Natural[ds;Succ n])).
 pose(ctx:=ltac:(slot 5 inrows):derives G (old e Context[n;D])).
 pose(sN:=ltac:(slot 8 inrows):derives G (old e Scope[n;N])).
 pose(ng:=ltac:(slot 10 inrows):derives G (old e Natural[g;gv])).
 pose(cutguards:=ltac:(slot 21 inrows):derives G (PhysicalCut.guards (e 7)(e 6) cut_args)).
 pose(rtree:=ltac:(slot 22 inrows):derives G (source e r (tj d D N (U a)))).
 pose(etree:=ltac:(slot 23 inrows):derives G (source e edge (ej d D A N (U g)))).
 pose(body:=ltac:(slot 24 inrows):derives G (source e p (lab q ds (dom D A)t u B))).
 pose(formed:=Weakening.project_tree _ _ _ _ w rtree).
 pose(prefix:=SameW.typing_wf G (e 2)(e 3)(e 4)d D N (U a) big pm formed).
 pose(ext_rule:=LocalRules.extension G _ _ _ rawM mid d D n ds N a av
   (prom _ _ dn)(prom _ _ ctx)(prom _ _ sN)(prom _ _ ltac:(slot 9 inrows))(prom _ _ sn)).
 pose(wf:=Projected.fire1 G (e 2)(e 3)(e 4) _ _ _ pm (rule _ ext_rule) formed).
 pose(init:=External.initial G e d D w ltac:(slot 1 inrows) dn ctx prefix).
 pose(ct:=ltac:(slot 2 cutguards):derives G (raw e Context[Succ n;E])).
 pose(n1:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural _ 1 sn)).
 pose(le1:=ArithmeticSuccessorDeductions.successor_monotone G Zero n (zero _ _)).
 pose(oneFits:=transitive _ _ _ _ le1 n1).
 pose(block:=Weakening.snoc_scoped G e d D d D Zero ds n N w init
   (prom _ _ dn)(prom _ _ sn)(wide _ _ ct) wf oneFits sN).
 pose(ff:=and_left _ _ _ block : derives G(fr Fixed.template outer e)).
 assert (pay : forall i,i<6 -> derives G(Le(outer i)(e 5))).
 { intros i h;do 6 (destruct i as [|i];[first [exact(Internal.idx _ _ _ _ 0 w dn)|
     exact(Internal.idx _ _ _ _ 1 w ctx)|exact(Internal.idx _ _ _ _ 0 w sn)|
     exact(CutConversion.Children.raw_field _ _ _ _ 1 w ct)|apply zero|
     exact(transitive _ _ _ _ oneFits (Resources.raw_small _ _ w))]|]);lia. }
 pose(image:=ltac:(slot 11 inrows):derives G(OffsetFacts.hit e outer A X)).
 pose(cl:=Fixed.classification G e outer n w ff dn).
 pose(sortSize:=transitive _ _ _ _ (CutConversion.Children.last_field G d D A N (U g))
      (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Tree _ 1 etree))).
 pose(sortImage:=OffsetFacts.fixed_sort G e outer n g gv w cl ng
   (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural _ 1 dn)) sortSize).
 pose(signed:=Weakening.signed G e outer edge A N (U g) X Y (U g) w etree ff pay image
   ltac:(slot 12 inrows) sortImage).
 pose(sx:=ltac:(slot 4 cutguards):derives G(raw e Scope[Succ n;X])).
 pose(sv:=ltac:(slot 5 cutguards):derives G(raw e Scope[Succ n;newest])).
 pose(sy:=ltac:(slot 18 inrows):derives G(raw e Scope[Succ n;Y])).
 pose(rev:=LocalRules.reverse G _ _ _ rawM mid ds E (Succ n) X Y (U g)
   (prom _ _ sn) ct sx sy ltac:(slot 19 inrows)).
 pose(back:=Projected.fire1 _ _ _ _ _ _ _ pm (rule _ rev) signed).
 pose(vrule:=LocalRules.variable G _ _ _ rawM mid ds E (Succ n) (nc 0) Zero Y
   (prom _ _ sn) ct ltac:(slot 16 inrows) ltac:(slot 17 inrows) le1).
 pose(variable:=Projected.fire1 _ _ _ _ _ _ _ pm (rule _ vrule) wf).
 assert (site:derives G (Conversion.guards (e 7)(e 6) ds E (Succ n) newest newest Y X g gv)).
 { unfold Conversion.guards;cbn [formulas];repeat first[exact (prom _ _ sn)|exact ct|exact sv|exact sy|exact sx|
   exact (prom _ _ ng)|apply eq_reflexivity|apply and_intro]. }
 pose(cast:=Conversion.clause_row false G (e 6)(e 7) M ds E (Succ n) newest newest Y X g gv rawM mid site).
 pose(arg:=Projected.fire2 _ _ _ _ _ _ _ _ pm (rule _ cast) variable back).
 pose(nn:=ltac:(slot 20 inrows):derives G (raw e Natural[dd;Succ(Add n one)])).
 pose(lifted:=Insertion.lift_from_body G e outer q p ds n A X dd t u B w ff pay dn sn ctx
   ltac:(slot 6 inrows) ltac:(slot 7 inrows) image (wide _ _ nn)
   (CutConversion.Children.raw_field _ _ _ _ 0 w nn) body).
 pose(shifted:=Insertion.renamed_body G e inner q p t u B t1 u1 B1 w (and_left _ _ _ lifted)
   (BetaNode.prices _ _ _ (and_right _ _ _ lifted)) body
   ltac:(slot 13 inrows) ltac:(slot 14 inrows) ltac:(slot 15 inrows)).
 exact (PhysicalCut.from_members G (e 2)(e 3)(e 4) q cut_args big pm
   (PhysicalCut.copy_guards G _ _ _ _ cut_args rawM big (FrameOps.raw_room _ _ w) cutguards) arg shifted).
Qed.

Theorem deduction : derives [] (Imp inputs answer).
Proof. apply imp_intro,from_three,here. Qed.
End Binder.
Print Assumptions from_three.
Print Assumptions deduction.
