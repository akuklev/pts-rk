(** A signed original tree crosses an ordinary context insertion, including
    insertions of a whole dependent suffix.  The frame supplies raw lookup
    geometry.  The signed destination judgment is constructed by induction. *)
From SubstitutionBinders Require Import Ops.
From OperandOffset Require Original Requests OffsetFacts Caller.
From OperandFrameWork Require Fixed External Tables Resources SuffixPrice.
From CompletedOffset Require Table.
From CutTransform Require CallConversion.
From CutLocal Require CutProjection.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticModelCarrier
  ArithmeticRawSubstitutionCarrier ArithmeticOffsetPrefixLookup ArithmeticNaturalFunctionality
  ArithmeticSerializationStructural ArithmeticSerializationCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticEquality.ArithmeticEquality ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation out e := (Projected.member (e 4) (Succ (e 2))).

Definition project_tree G e c j (w : derives G (World.ready e))
  (tree : derives G (source e c j)) : derives G (out e j).
Proof.
  eapply (CutProjection.project _ (e 2) (e 3) (e 4) c j);
    [slot 2 w|slot 3 w|exact (External.old_at _ _ _ _ w tree)].
Qed.

Theorem signed G e s c x y A X Y B (w : derives G (World.ready e))
  (tree : derives G (source e c (ej (s 0) (s 1) x y A)))
  (frame : derives G (fr Fixed.template s e))
  (bounds : forall i, i<6 -> derives G (Le (s i) (e 5)))
  (left : derives G (OffsetFacts.hit e s x X)) (right : derives G (OffsetFacts.hit e s y Y))
  (classifier : derives G (OffsetFacts.hit e s A B)) :
  derives G (out e (ej (s 2) (s 3) X Y B)).
Proof.
  pose (bank := Original.from_tree G Fixed.template e c _ Fixed.small Fixed.destination
    Fixed.classification Table.fixed_rules w tree).
  pose (a := CallConversion.slots s x X A B y Y).
  assert (paid : forall i, i<12 -> derives G (Le (a i) (e 5))).
  { intros i hi. do 6 (destruct i as [|i]; [apply bounds;lia|]).
    do 6 (destruct i as [|i]; [first [exact (OffsetFacts.offset_field _ _ _ _ _ 2 w left)|
      exact (OffsetFacts.offset_field _ _ _ _ _ 3 w left)|exact (OffsetFacts.offset_field _ _ _ _ _ 2 w right)|
      exact (OffsetFacts.offset_field _ _ _ _ _ 3 w right)|exact (OffsetFacts.offset_field _ _ _ _ _ 2 w classifier)|
      exact (OffsetFacts.offset_field _ _ _ _ _ 3 w classifier)]|]); lia. }
  pose (call := Requests.use_call _ _ _ _ a bank paid).
  assert (ff : derives G (fr Fixed.template a e)) by (unfold a; rewrite CallConversion.same_frame;exact frame).
  pose (branch := and_right _ _ _ (and_right _ _ _ (imp_elim _ _ _ call ff))).
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ branch
    (eq_reflexivity _ _)) left) classifier) right).
Qed.

(** Append a scoped ordinary declaration to the destination block.  The caller
    supplies its scope, so no substitution producing that declaration is required. *)
Import External.
Theorem snoc_scoped G e d C nd E k ns n A (w:derives G(World.ready e))(parent:derives G(block e d C nd E k))
 (len:derives G(raw e Natural[nd;n]))(up:derives G(raw e Natural[ns;Succ n]))
 (ct:derives G(dst e Context[Succ n;binary GExtend E A]))(wf:derives G(Projected.member(e 4)(Succ(e 2))(cj ns(binary GExtend E A))))
 (hk:derives G(Le(Succ k)(e 0)))(decl:derives G(old e Scope[n;A])):
 derives G(block e d C ns(binary GExtend E A)(Succ k)).
Proof.
 pose(a:=Caller.address d C nd E k);pose(c:=and_left _ _ _ parent);rewrite Fixed.at_frame in c.
 pose(m:=ltac:(slot 2 w):derives G(model(e 2)(e 3)(Succ(e 2)))).
 pose(p:=ltac:(slot 8 c):derives G(Tables.rows(e 6)(Tables.aux e))).
 pose(nb:=Add(e 18)Zero).
 assert(origin:derives G(old e Context[nb;C])) by(slot 1 c).
 assert(cur:derives G(dst e Natural[nd;Add nb k])) by(slot 3 c).
 pose(same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ m (widen _ _ _ _ w len)cur).
 pose(next:=ArithmeticEquality.transitivity _ _ _ _ (successor _ _ _ same)(symmetry _ _ _ (arithmetic _ _(addition_successor nb k)))).
 pose(ba:=External.field _ e _ _ 1 w (ArithmeticRawSubstitutionCarrier.original_fact _ (LiveFrames.config e) _ _ (and_left _ _ _ w) decl));pose(b5:=transitive _ _ _ _ ba ltac:(slot 8 w)).
 pose(fit:=SuffixPrice.step _ _ _ _ _ (and_right _ _ _ parent)ba).
 pose(fit2:=SuffixPrice.rebase _ _ _ C _ w hk fit).
 pose(size:=ContextPrice.uniform _ _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 origin))fit2).
 pose(bound:=transitive _ _ _ _ size ltac:(slot 5 w)).
 pose(ce:=ArithmeticScopeSerialization.serialize _ _ _ (e 2)(e 3) n A (ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e)(and_left _ _ _ w)) m (Resources.serial_at _ _ _ w (Resources.raw_small _ _ w)) decl).
 pose(cfg:=Tables.lookup_ready _ _ w p). pose(bd:=cost _ e a w c).
 apply and_intro;[rewrite Fixed.at_frame|exact fit];unfold Fixed.point,Fixed.before_depth,Fixed.after_depth;cbn [Caller.address formulas].
 apply and_intro;[slot 0 c|apply and_intro;[exact origin|apply and_intro;[exact hk|]]].
 apply and_intro;[exact(second _ _ _ _ _ _ _ next(widen _ _ _ _ w up))|apply and_intro;[exact(first _ _ _ _ _ _ _ next ct)|apply and_intro;[exact wf|apply and_intro;[exact fit2|]]]].
 apply and_intro;[eapply ArithmeticSerializationStructural.binary_certificate;[exact m|exact(Resources.serial_at _ _ _ w bound)|slot 7 c|exact ce]|].
 apply and_intro;[exact p|apply and_intro;[|apply eq_reflexivity]].
 apply(ArithmeticOffsetPrefixLookup.extension G (Tables.P e)(e 0)(e 1)(e 2)(e 3)nb C E k A cfg).
 - eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|exact(Resources.serial _ _ _ w ltac:(slot 8 w))].
 - eapply transitive;[exact hk|exact(ArithmeticRawSubstitutionCarrier.source_to_target _ (LiveFrames.config e)(and_left _ _ _ w))].
 - exact origin.
 - slot 9 c.
 - exact(ArithmeticSerializationStructural.certificate_code _ _ _ _ m(Resources.serial_at _ _ _ w b5)ce).
 - exact(Resources.lookup_head _ _ _ _ w bd b5).
Qed.
Print Assumptions signed.
Print Assumptions snoc_scoped.
