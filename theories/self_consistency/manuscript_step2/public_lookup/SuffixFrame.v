(** Recover the offset frame from a four-field common-suffix chart.
    Only its final destination context needs a formation judgment. *)
From Stdlib Require Import Lists.List Lia.
From SubstitutionBinders Require Import Ops.
From CutTransform Require Import Calls LiveFrames Projected.
From CutLocal Require World.
From CutConversion Require Import FrameOps.
From OperandOffset Require Caller OffsetFacts.
From OperandFrameWork Require Fixed External Resources Tables SuffixPrice.
From ContextRelabel Require Chart.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticContextSuccessorView ArithmeticRawSubstitutionSetup
 ArithmeticRawSubstitutionCarrier ArithmeticSerializationCarrier ArithmeticContextSerialization ArithmeticScopeSerialization
 ArithmeticOffsetPrefixLookup ArithmeticOffsetLookupSyntax ArithmeticSourcePremiseInduction ArithmeticDiscreteOrder
 ArithmeticParallelPassObservation ArithmeticFactTransport ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation cx:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Definition mapping (e:nat->term) D E k:=
  ArithmeticOffsetLookupSyntax.mapped (Tables.P e) (e 0) (e 1) (e 2) (e 3) D E Zero k.
Definition old_model G e (w:derives G(World.ready e)):derives G(model(e 0)(e 1)(Succ(e 0))):=
  ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e) (and_left _ _ _ w).
Definition bound_field G e op xs j (r:derives G(old e op xs)):
  derives G(Le(nth j xs Zero)(e 0)):=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ j r).
Definition initial G e D (w:derives G(World.ready e))(tables:derives G(Tables.rows(e 6)(Tables.aux e))):
  derives G(mapping e D D Zero).
Proof.
  apply ArithmeticOffsetPrefixLookup.identity;[apply Tables.lookup_ready;assumption|].
  eapply transitive;[exact(ArithmeticRawSubstitutionCarrier.source_to_target _ (LiveFrames.config e)(and_left _ _ _ w))|apply FrameOps.raw_room,w].
Qed.
Definition snoc G e D E A n k (w:derives G(World.ready e))(tables:derives G(Tables.rows(e 6)(Tables.aux e)))
 (base_ctx:derives G(old e Context[e 18;D])) (within:derives G(Le(Succ k)(e 0)))
 (ctx:derives G(old e Context[Succ n;cx E A])) (prev:derives G(mapping e D E k)):
 derives G(mapping e D (cx E A) (Succ k)).
Proof.
 pose (sm:=old_model G e w). pose (rows:=ArithmeticContextSuccessorView.children _ _ _ _ _ _ sm ctx).
 pose (parent:=and_left _ _ _ rows). pose (scope:=and_right _ _ _ rows).
 pose (low:=Resources.raw_small _ _ w).
 eapply ArithmeticOffsetPrefixLookup.extension; [exact(Tables.lookup_ready _ _ w tables)| | |exact base_ctx|exact prev| |].
 - eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|apply Resources.serial;[exact w|slot 8 w]].
 - eapply transitive;[exact within|exact(ArithmeticRawSubstitutionCarrier.source_to_target _ (LiveFrames.config e)(and_left _ _ _ w))].
 - eapply ArithmeticScopeSerialization.scope_code;[exact sm|slot 2 w|apply Resources.serial_at;assumption|exact scope].
 - apply Resources.lookup_head;[exact w|exact(transitive _ _ _ _ (bound_field _ e _ _ 1 parent)low)|
                                        exact(transitive _ _ _ _ (bound_field _ e _ _ 1 scope)low)].
Qed.

(* p 7,12..15 are the ordinary chart bound, table, two anchors and index.
   p 16 is the common prefix. The remaining coordinates hold the offset environment. *)
Definition env (p:nat->term) j:=p (17+j).
Definition point p h E:=Imp (Le(Succ h)(env p 0))
 (Imp (old (env p) Context[Add(Succ(env p 18))h;E]) (mapping (env p)(p 16) E (Succ h))).
Definition template:=point (fun j=>Var(4+j)) (Var 0) (Var 2).
Lemma value p h L E j:Chart.claim template p h L E j=point p h E.
Proof.
 unfold Chart.claim,Chart.VC.value,template,point,mapping.
 cbn [subst_formula]. rewrite fact_subst,ArithmeticOffsetLookupSyntax.mapped_subst,Fixed.p_sub. reflexivity.
Qed.
Lemma small:bounded template.
Proof. unfold template,point,mapping. apply bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply ArithmeticOffsetLookupSyntax.mapped_bounded]]. Qed.
Definition context_depth G e x y E (eq:derives G(Eq x y))(ctx:derives G(old e Context[x;E])):
  derives G(old e Context[y;E]).
Proof. eapply ArithmeticFactTransport.transport;[|exact ctx]. split;[exact eq|split;[apply eq_reflexivity|exact tt]]. Qed.

Lemma tables_ren (e:nat->term) f:rename_formula f (Tables.rows(e 6)(Tables.aux e))=
  Tables.rows(acted f e 6)(Tables.aux(acted f e)).
Proof.
  change (rename_formula f (Tables.rows(subst_term e (Var 6))(fun i=>subst_term e (Tables.aux Var i)))=Tables.rows(acted f e 6)(Tables.aux(acted f e))).
  rewrite <-Tables.rows_sub,ArithmeticFormulaActions.rename_subst_formula,Tables.rows_sub. reflexivity.
Qed.

Theorem observed G p h L E j A
 (w:derives G(World.ready(env p)))(tables:derives G(Tables.rows(env p 6)(Tables.aux(env p))))
 (base_ctx:derives G(old(env p)Context[env p 18;p 16]))
 (anchor:p 14=cx(p 16)A)(geo:derives G(Chart.valid p))
 (fit:Chart.fits G p h L E j)(cell:derives G(Chart.cell(p 12)h L E j)):
 derives G(point p h E).
Proof.
 rewrite <-(value p h L E j).
 eapply Chart.observed;[exact small|exact geo| | |exact fit|exact cell].
 - intros J f mv. rewrite value,anchor,ArithmeticBinaryConstructors.binary_rename.
   pose proof(mv _ w)as ww. rewrite World.ready_ren in ww.
   pose proof(mv _ tables)as tt0. rewrite tables_ren in tt0.
   pose proof(mv _ base_ctx)as bb. rewrite fact_rename in bb.
   unfold point. apply imp_intro,imp_intro.
   eapply snoc;[apply under,under,ww|apply under,under,tt0|apply under,under,bb|
       apply under,here| |apply initial;[apply under,under,ww|apply under,under,tt0]].
   eapply context_depth;[apply arithmetic,addition_zero|apply here].
 - intros J f m k D F j0 C ih. rewrite value in ih|-*.
   pose proof(m _ w)as ww. rewrite World.ready_ren in ww.
   pose proof(m _ tables)as tt0. rewrite tables_ren in tt0.
   pose proof(m _ base_ctx)as bb. rewrite fact_rename in bb.
   unfold point in ih|-*. apply imp_intro,imp_intro.
   match goal with |- derives (?H::?I::?K) _ =>
     pose (ctx:=context_depth (H::I::K) (env (ArithmeticParallelPassObservation.ren f p)) _ _ _
          (arithmetic _ _ (addition_successor _ k)) (here (I::K) H));
     pose (wd:=under _ H _ (under _ I _ ww))
   end.
   eapply snoc;[exact wd|apply under,under,tt0|apply under,under,bb|apply under,here|exact ctx|].
   eapply imp_elim;[eapply imp_elim;[apply under,under,ih|apply ArithmeticCallBounds.forget_successor,under,here]|].
   exact(and_left _ _ _ (ArithmeticContextSuccessorView.children _ _ _ _ _ _ (old_model _ _ wd)ctx)).
Qed.

Definition total n h:=Add (Succ n) h.
Lemma amount_bound G e n h dn (depth:derives G(old e Natural[dn;total n h])):
 derives G(Le(Succ h)(e 0)).
Proof.
 eapply transitive;[|exact(bound_field _ e _ _ 1 depth)]. unfold total.
 eapply right_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left.
Qed.
Lemma finish G e d D h dn E (w:derives G(World.ready e))(tables:derives G(Tables.rows(e 6)(Tables.aux e)))
 (depth:derives G(old e Natural[d;e 18])) (prefix:derives G(old e Context[e 18;D]))
 (new_depth:derives G(old e Natural[dn;total(e 18)h]))
 (new_ctx:derives G(old e Context[total(e 18)h;E]))
 (wf:derives G(Projected.member(e 4)(Succ(e 2))(cj dn E)))
 (mapped:derives G(mapping e D E (Succ h))):
 derives G(External.block e d D dn E (Succ h)).
Proof.
 pose (shift0:=symmetry _ _ _ (arithmetic G _ (addition_zero(e 18)))).
 assert (sum:derives G(Eq(total(e 18)h)(Add(Add(e 18)Zero)(Succ h)))).
 { unfold total. eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|].
   eapply ArithmeticEquality.transitivity;[apply symmetry,arithmetic,addition_successor|].
   apply addition_left,shift0. }
 pose (hk:=amount_bound _ e _ _ _ new_depth).
 pose (fit:=SuffixPrice.field G (e 6)(Succ h) E (transitive _ _ _ _ (bound_field _ e _ _ 1 new_ctx)
    (ArithmeticRawSubstitutionCarrier.source_to_target _ (LiveFrames.config e)(and_left _ _ _ w)))).
 apply and_intro;[rewrite Fixed.at_frame|exact fit].
 unfold Fixed.point,Fixed.before_depth,Fixed.after_depth;cbn [Caller.address ArithmeticClauseInvariant.formulas].
 let rec cut n:=lazymatch n with O=>idtac|S ?k=>apply and_intro;[|cut k] end in cut 10.
 - exact(External.second _ _ _ _ _ _ _ shift0 depth).
 - exact(External.first _ _ _ _ _ _ _ shift0 prefix).
 - exact hk.
 - exact(External.second _ _ _ _ _ _ _ sum (External.old_at _ _ _ _ w new_depth)).
 - exact(External.first _ _ _ _ _ _ _ sum (External.old_at _ _ _ _ w new_ctx)).
 - exact wf.
 - apply SuffixPrice.rebase with (k:=Succ h);assumption.
 - exact(ArithmeticContextSerialization.serialize _ _ _ (e 2)(e 3)_ _ (old_model _ _ w)
         ltac:(slot 2 w) (Resources.serial_at _ _ _ w (Resources.raw_small _ _ w)) new_ctx).
 - exact tables.
 - exact mapped.
 - apply eq_reflexivity.
Qed.
Print Assumptions observed.
Print Assumptions finish.
