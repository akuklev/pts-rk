(** A lambda with the two children of the selected product separates its
    grades. Its body retains the original codomain sort. Its classifier has
    a literal sort as second child, hence its grade determines the domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticGreedyClassifierGrades ArithmeticRankedLookupInterfaces ArithmeticFusedMarkedCallee ArithmeticFusedMarkedCalleeHistory
 ArithmeticFusedSelectedResultCaptured ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedLambdaBody
 ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping ArithmeticMaximumFunctionality ArithmeticTypedSourceTransfer
 ArithmeticFusedZeroHead ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticFusedCompactVariableOrigin
 ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticTypedSourcePackets ArithmeticNeutralClassifierReadback
 ArithmeticCapturedBinderRead ArithmeticReadbackConstructors ArithmeticSubstitutionConstructors ArithmeticScopeConstructors
 ArithmeticNormalConstructors ArithmeticNormalizedFacts ArithmeticAuxiliaryTypingConstructors ArithmeticTypingLocalConstructors
 ArithmeticLambdaEndpointTyping ArithmeticSourceTypedEndpoint ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticTypedSourceProductGrade
 ArithmeticNumericConstructors ArithmeticParallelPassBounds ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticTypingContext ArithmeticSortEndpointTyping ArithmeticFusedSpineSortResult ArithmeticNumericEnvelopes
 ArithmeticNaturalTotality ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticShiftOutputScope ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticModelCarrier ArithmeticCallSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFusedMarkedCallerReturn ArithmeticTypedModelSyntax
 ArithmeticRankStampVariableGrade ArithmeticCapturedDependentApplication ArithmeticSourceBinderOffsets ArithmeticQuantifierBlocks ArithmeticFusedOuterComparison
 ArithmeticFusedHigherSweepWorker ArithmeticFusedSelectedResultComponents.
Module ArithmeticFusedSelectedProductWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectGet EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation tn:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation rc P op xs:=(fact (syntax_table P)(Succ(syntax_bound P))op xs).
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation one:=(Succ Zero). Local Abbreviation read:=ArithmeticTypedSourcePackets.read.

Lemma codomain G P Q n D L H l x h y b j (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (out:derives G(grades P n D L H l x h y))(number:derives G(rc Q Natural [b;j]))
 (normal:derives G(nf Q n (lam L H)))(typed:derives G(ty Q n D (lam L H)(pi L (srt b)))):
 derives G(Eq y j).
Proof.
 pose (dom:=and_left _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.LamNode n L H mq normal)).
 pose (body:=ArithmeticTypedLambdaBody.body G (normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)
    n D L H L (srt b) (normal_model _ _ mq) dom typed).
 eapply ArithmeticGreedyClassifierGrades.agree;[exact mp|exact mq|apply eq_reflexivity|exact (and_right _ _ _ out)|].
 apply and_intro;[exact (and_right _ _ _ body)|exact number].
Qed.

Lemma domain G P Q n D L b l x c i (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (src:derives G(sorted P n D L l x))(cv:derives G(rc Q Natural [c;Succ i]))
 (formed:derives G(tn Q n D (pi L (srt b))(srt c))):derives G(Eq x i).
Proof.
 eapply (ArithmeticBetaProductTyping.at_sort G Q n D L (srt b)(srt c)c (Succ i) _ mq (and_right _ _ _ formed)
   (and_left _ _ _ formed)(eq_reflexivity _ _)cv).
 intros J f a av h hv m all0. pose (Q1:=rename_parameters f Q). pose (P1:=rename_parameters f P).
 pose (mq1:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 assert (left:derives J(sorted Q1 (rn f n)(rn f D)(rn f L)a av)) by (apply and_intro;get all0).
 assert (right:derives J(sorted Q1 (Succ(rn f n))(xt(rn f D)(rn f L))(srt(rn f b))h hv)).
 { pose proof all0 as z;rewrite ArithmeticArgumentPruning.unary_rename in z;apply and_intro;get z. }
 pose (dom:=ArithmeticGreedyClassifierGrades.agree J P1 Q1 _ _ _ _ _ _ _ _ ltac:(lift m mp conditions_rename)
   mq1 (eq_reflexivity _ _ )ltac:(lift m src ArithmeticWorkerBodyLabelledLambda.sorted_rename) left).
 pose (last:=ArithmeticFusedSelectedResultCaptured.sort_grade J Q1 (Succ(rn f n))(xt(rn f D)(rn f L))(srt(rn f b))
   (rn f b)h hv (ArithmeticTypedSourceTransfer.joint _ _ mq1) right (eq_reflexivity _ _)).
 pose (max0:=ArithmeticMaximumFunctionality.maximum_view J (syntax_bound Q1)(syntax_table Q1)(Succ(syntax_bound Q1))
   (Succ av) hv (Succ(rn f i))(original_model _ _ mq1) ltac:(get all0)).
 pose (price:=ArithmeticFusedSelectedResultCaptured.zero_tail J av hv (Succ(rn f i)) max0 last).
 eapply transitivity;[exact dom|apply symmetry;eapply imp_elim;[apply arithmetic,successor_injective|exact price]].
Qed.

Theorem compare G P Q n D L H l x h y b j c i
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(out:derives G(grades P n D L H l x h y))
 (body:derives G(tn Q n D (lam L H)(pi L (srt b))))(formed:derives G(tn Q n D (pi L (srt b))(srt c)))
 (bv:derives G(rc Q Natural [b;j]))(cv:derives G(rc Q Natural [c;Succ i])):derives G(And(Eq x i)(Eq y j)).
Proof.
 apply and_intro;[exact (domain _ _ _ _ _ _ _ _ _ _ _ mp mq (and_left _ _ _ out) cv formed)|
 exact (codomain _ _ _ _ _ _ _ _ _ _ _ _ _ mp mq out bv (and_right _ _ _ body)(and_left _ _ _ body))].
Qed.

Theorem rank_one G P n D A a ca k U V L H b j c i l x h y bodyraw bodyread classraw classread
 (s:=slots n D a A (pi U (srt b))(lam L H)(pi L (srt b)) ca k c (Succ i))
 (mp:derives G(conditions P))(low:derives G(Le k one))(out:derives G(grades P n D L H l x h y))
 (bv:derives G(rc P Natural [b;j]))
 (inputs:derives G(ArithmeticFusedMarkedCallee.inputs P s (lam U V) bodyraw bodyread classraw classread)):
 derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply (ArithmeticFusedMarkedCallee.rank_one _ _ _ _ _ _ _ _ _ mp inputs low).
 intros J f M m mm inc call type0. pose (P1:=rename_parameters f P).
 cbn [rename_formula]. unfold row in call. unfold s,slots,ArithmeticParallelPassBounds.acted in call,type0;cbn [nth] in call,type0.
 rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in call,type0.
 eapply (compare J P1 M (rn f n)(rn f D)(rn f L)(rn f H)(rn f l)(rn f x)(rn f h)(rn f y)
  (rn f b)(rn f j)(rn f c)(rn f i));[lift m mp conditions_rename|exact mm|lift m out ArithmeticRankedLookupInterfaces.grades_ren|
  apply and_intro;[exact type0|get call]|get call|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|lift m bv fact_rename]|get call].
Qed.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ss:=ArithmeticCapturedBinderRead.script.
Local Abbreviation query:=ArithmeticNormalizedProgram.query.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation position:=ArithmeticFusedZeroSelection.position.
Local Abbreviation size:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation scope0:=ArithmeticNormalizedProgram.Wf.
Local Abbreviation basecode:=(nc 0).
Local Abbreviation sortscr:=(unary CVar (atom TSort)).
Local Abbreviation rep P k x t u:=(rc P Substitute [k;x;t;u]).
Local Abbreviation args:=ArithmeticSourceBinderOffsets.input.
Local Ltac pay h:=apply h;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].

Definition with_numeral G n Z (go:forall J f c,mv G J f->wit J Natural [c;rn f n]->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose (W:=ArithmeticNumericEnvelopes.head_limit n).
 eapply (ArithmeticProjectedRawInput.fresh G W);intros J f R m mm.
 assert (lim:derives J (Le (ArithmeticNumericEnvelopes.head_limit (rn f n)) (rn f W)))
   by (unfold W;rewrite ArithmeticNumericEnvelopes.head_limit_rename;apply reflexive).
 eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total J (rn f W) R (rn f n) mm lim)|].
 match goal with |-derives (?F::?K) _=>pose (more:=ArithmeticSourceModelWitnesses.under_binder J F);pose (K0:=F::K);pose (cert:=and_right _ _ _ (and_right _ _ _ (here K F))) end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go _ _ (Var 0) (join _ _ _ _ _ m more));exists (rn S (rn f W)),(rn S R);split;[lift more mm model_rename|].
 assert (cert1:derives K0 (fact (rn S R)(Succ(rn S (rn f W))) Natural [Var 0;rn S(rn f n)])) by exact cert.
 rewrite (rename_term_comp n S f) in cert1;exact cert1.
Qed.

Lemma lifted_code G n a raised Z (sa:sc G n a)(sh:wit G Shift [Zero;a;raised])
 (go:forall J f,mv G J f->wit J Code [rn f raised]->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct sa as [B [V [ms sca]]];destruct sh as [C [T [mc step]]].
 pose (W:=Add (ArithmeticShiftEnvelopes.limit B) C).
 eapply (ArithmeticProjectedRawInput.fresh G W);intros J f R m mr.
 pose (W1:=rn f W). pose (B1:=rn f B). pose (V1:=rn f V).
 assert (capacity:derives J (Le (ArithmeticShiftEnvelopes.limit B1) W1)).
 { unfold W1,W,B1;cbn [rename_term];rewrite ArithmeticShiftEnvelopes.limit_rename;apply ArithmeticAdditionCancellation.extend_right. }
 pose (replay:=ArithmeticModelCarrier.original_fact J (rn f C) W1 (rn f T) R Shift [Zero;rn f a;rn f raised]
    (m _ (ArithmeticDigitBounds.extend_left G (ArithmeticShiftEnvelopes.limit B) C))
    ltac:(lift m mc model_rename) mr ltac:(lift m step fact_rename)).
 eapply (ArithmeticProjectedRawInput.fresh J (ArithmeticSerializationBounds.limit W1));intros K g S0 more m0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose (all0:=join _ _ _ _ _ m more).
 eapply (go K _ all0). exists (rn g (ArithmeticSerializationBounds.limit W1)),S0;split;[exact m0|].
 rewrite <- (rename_term_comp raised g f).
 eapply (ArithmeticShiftOutputScope.output_code K (rn g B1)(rn g V1)(rn g W1)(rn g R)
   (rn g (ArithmeticSerializationBounds.limit W1))S0 (rn g(rn f n)) Zero (rn g(rn f a))(rn g(rn f raised))).
 - pose proof (m _ ms) as b0;rewrite model_rename in b0;lift more b0 model_rename.
 - lift more mr model_rename.
 - exact m0.
 - pose proof (more _ capacity) as v;cbn [rename_formula] in v;rewrite ArithmeticShiftEnvelopes.limit_rename in v;exact v.
 - rewrite ArithmeticSerializationBounds.limit_rename;apply reflexive.
 - apply zero.
 - pose proof (m _ sca) as h;rewrite fact_rename in h;lift more h fact_rename.
 - lift more replay fact_rename.
Qed.

Definition read_heads n a raised U V b left right L H dl dr:=
 [invoke Substitute [Zero;a;lam U V;lam left right];
  invoke Substitute [Succ Zero;raised;srt b;srt b];
  invoke Substitute [Zero;a;pi U (srt b);pi left (srt b)];
  invoke Scope [Succ n;srt b];
  query ArithmeticNormalizedProgram.ReadA [Succ n;srt b;atom TSort;srt b];
  query ArithmeticNormalizedProgram.ReadN [Succ n;srt b;sortscr;srt b];
  query ArithmeticNormalizedProgram.ReadN [n;lam left right;ss true dl dr;lam L H];
  query ArithmeticNormalizedProgram.ReadA [n;pi left (srt b);pi dl sortscr;pi L (srt b)];
  query ArithmeticNormalizedProgram.ReadN [n;pi left (srt b);ss false dl sortscr;pi L (srt b)]].

Theorem reads G P n a raised U V b j left right L H dl dr
 (heads:=read_heads n a raised U V b left right L H dl dr)
 (mp:derives G(conditions P))(sb:forall h,position h heads->derives G(Le h (syntax_bound P)))
 (nb:forall h,position h heads->derives G(Le h (normal_bound P)))
 (sh:derives G(rc P Shift [Zero;a;raised]))(valid:derives G(rc P Code [raised]))(num:derives G(rc P Natural [b;j]))
 (su:derives G(rep P Zero a U left))(sv:derives G(rep P (Succ Zero) raised V right))
 (ru:derives G(read P n left dl L))(rv:derives G(read P (Succ n) right dr H)):
 derives G(And (pair P n a (lam U V)(lam L H)(lam left right)(ss true dl dr))
               (pair P n a (pi U (srt b))(pi L (srt b))(pi left (srt b))(ss false dl sortscr))).
Proof.
 pose (ms:=original_model _ _ mp). pose (mn:=normal_model _ _ mp).
 assert (fixed:derives G(rep P (Succ Zero) raised (srt b)(srt b))).
 { eapply (ArithmeticSubstitutionConstructors.copy G false);[exact ms|exact valid|exact num|apply eq_reflexivity|pay sb]. }
 assert (scope:derives G(rc P Scope [Succ n;srt b])).
 { eapply (ArithmeticScopeConstructors.leaf G false);[exact ms|exact num|apply eq_reflexivity|pay sb]. }
 assert (sort0:derives G(read P (Succ n)(srt b)sortscr(srt b))).
 { eapply ArithmeticReadbackConstructors.atomic;[exact mn|eapply (ArithmeticReadbackConstructors.leaf G false);[exact mn|exact scope|pay nb]|pay nb]. }
 apply and_intro;apply and_intro.
 - eapply (ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.LamNode);[exact ms|exact sh|exact su|exact sv|pay sb].
 - eapply (ArithmeticReadbackConstructors.node G ArithmeticBinaryConstructors.LamNode);[exact mn|exact ru|exact rv|pay nb].
 - eapply (ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.PiNode);[exact ms|exact sh|exact su|exact fixed|pay sb].
 - eapply ArithmeticReadbackConstructors.atomic;[exact mn|eapply (ArithmeticReadbackConstructors.node G ArithmeticBinaryConstructors.PiNode);[exact mn|exact ru|exact sort0|pay nb]|pay nb].
Qed.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation max0:=ArithmeticTypedSourceProductGrade.maximum.
Definition binder_size n D U V b c:=sum [n;D;lam U V;pi U (srt b);c;Succ n;xt D U;b].
Lemma binder_size_ren n D U V b c f:rn f (binder_size n D U V b c)=
 binder_size (rn f n)(rn f D)(rn f U)(rn f V)(rn f b)(rn f c).
Proof. unfold binder_size,sum;cbn [fold_right rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Theorem binder G P n D U V a i b j c (k:=binder_size n D U V b c)
 (mp:derives G(conditions P))(bs:derives G(Le (size 256 k)(syntax_bound P)))(bn:derives G(Le (size 256 k)(normal_bound P)))
 (hc:derives G(Le (invoke Natural [basecode;Zero])(syntax_bound P)))
 (hm:derives G(Le (invoke Maximum [Succ i;Zero;Succ i])(syntax_bound P)))
 (dom:derives G(tn P n D U (srt a)))(cod:derives G(tn P (Succ n)(xt D U)V (srt b)))
 (av:derives G(rc P Natural [a;i]))(bv:derives G(rc P Natural [b;j]))(cv:derives G(rc P Natural [c;Succ i])):
 derives G(endpt P n D (lam U V)(pi U (srt b))c).
Proof.
 assert (small:forall v,position v [n;D;lam U V;pi U (srt b);c;Succ n;xt D U;b]->derives G(Le v k))
   by (intros v p;exact (ArithmeticFusedZeroSelection.component _ _ _ p)).
 pose (sv:=ArithmeticSortEndpointTyping.funding G P P k (Succ n)(xt D U)b mp mp bs bn ltac:(pay small) ltac:(pay small) ltac:(pay small)).
 pose (wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)(and_left _ _ _ cod)).
 pose (sr:=ArithmeticFusedSpineSortResult.at_index G P P (Succ n)(xt D U)b j sv wf bv).
 pose (number:=ArithmeticNumericConstructors.zero _ _ _ (original_model _ _ mp) hc).
 pose (mx:=max0 G false (syntax_bound P)(syntax_table P)(Succ i)Zero (original_model _ _ mp)(zero _ _)hm).
 exact (ArithmeticLambdaEndpointTyping.lambda G P k n D U V (srt b) a i basecode Zero c (Succ i)
   mp bs bn ltac:(pay small) ltac:(pay small) ltac:(pay small) ltac:(pay small) ltac:(pay small) dom sr cod av number cv mx).
Qed.

Definition source P n D A a ca k U V da i b j:=
 And (args P n D a A ca k) (And (tn P (Succ n)(xt D A)U (srt da))
 (And (tn P (Succ(Succ n))(xt(xt D A)U)V (srt b))
 (And (rc P Natural [da;i])(rc P Natural [b;j])))).
Lemma source_ren P n D A a ca k U V da i b j f:rename_formula f (source P n D A a ca k U V da i b j)=
 source (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)(rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j).
Proof. unfold source;cbn [rename_formula];rewrite ArithmeticSourceBinderOffsets.input_ren,!ArithmeticFusedCompactVariableOrigin.typed_ren,
 !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,!fact_rename;reflexivity. Qed.
Lemma source_copy G P Q n D A a ca k U V da i b j (inc:derives G(ArithmeticTypedSourceTransfer.includes P Q))
 (src:derives G(source P n D A a ca k U V da i b j)):derives G(source Q n D A a ca k U V da i b j).
Proof.
 pose (p:=and_left _ _ _ src).
 apply and_intro;[apply and_intro;[|apply and_intro]|apply and_intro;[|apply and_intro;[|apply and_intro]]];
 first [eapply ArithmeticCapturedDependentApplication.typed_up;[exact inc|first [get p|get src]]|
        eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|first [get p|get src]]].
Qed.

Theorem check G P n D A a ca k U V da i b j c raised left right L H dl dr l x h y
 (heads:=read_heads n a raised U V b left right L H dl dr)(v:=binder_size (Succ n)(xt D A)U V b c)
 (mp:derives G(conditions P))(low:derives G(Le k one))(src:derives G(source P n D A a ca k U V da i b j))
 (cv:derives G(rc P Natural [c;Succ i]))(out:derives G(grades P n D L H l x h y))
 (bs:derives G(Le (size 256 v)(syntax_bound P)))(bn:derives G(Le (size 256 v)(normal_bound P)))
 (hc:derives G(Le (invoke Natural [basecode;Zero])(syntax_bound P)))(hm:derives G(Le (invoke Maximum [Succ i;Zero;Succ i])(syntax_bound P)))
 (sb:forall h0,position h0 heads->derives G(Le h0 (syntax_bound P)))(nb:forall h0,position h0 heads->derives G(Le h0 (normal_bound P)))
 (sh:derives G(rc P Shift [Zero;a;raised]))(valid:derives G(rc P Code [raised]))
 (su:derives G(rep P Zero a U left))(sv:derives G(rep P (Succ Zero)raised V right))
 (ru:derives G(read P n left dl L))(rv:derives G(read P (Succ n)right dr H)):
 derives G(And(Eq x i)(Eq y j)).
Proof.
 pose (formed:=binder G P (Succ n)(xt D A)U V da i b j c mp bs bn hc hm
   ltac:(get src) ltac:(get src) ltac:(get src) ltac:(get src) cv).
 pose (two:=reads G P n a raised U V b j left right L H dl dr mp sb nb sh valid ltac:(get src) su sv ru rv).
 eapply (rank_one G P n D A a ca k U V L H b j c i l x h y (lam left right)(ss true dl dr)(pi left (srt b))(ss false dl sortscr)
   mp low out ltac:(get src)).
 unfold ArithmeticFusedMarkedCallee.inputs,slots;cbn [nth].
 apply and_intro;[get src|apply and_intro;[apply and_intro;get formed|apply and_intro;[apply and_intro;get formed|apply and_intro;[exact cv|exact two]]]].
Qed.
Record diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y:=Diagram {
 source_model:derives G(conditions S); read_model:derives G(conditions K);
 formation:derives G(source S n D A a ca k U V da i b j);
 observed:derives G(grades K n D L H l x h y);
 lift_arg:wit G Shift [Zero;a;raised];
 subst_dom:wit G Substitute [Zero;a;U;left];
 subst_cod:wit G Substitute [Succ Zero;raised;V;right];
 read_dom:derives G(read K n left dl L); read_cod:derives G(read K (Succ n)right dr H)
}.

Definition diagram_up G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y
 J f (m:mv G J f)(p:diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y):
 diagram J (rename_parameters f S)(rename_parameters f K)(rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)
 (rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j)(rn f raised)(rn f left)(rn f right)(rn f L)(rn f H)
 (rn f dl)(rn f dr)(rn f l)(rn f x)(rn f h)(rn f y).
Proof.
 destruct p as [ms mk form prices sh su sv ru rv];constructor;[lift m ms conditions_rename|lift m mk conditions_rename|
 lift m form source_ren|lift m prices ArithmeticRankedLookupInterfaces.grades_ren|
 exact (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m sh)|
 exact (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m su)|
 exact (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m sv)|
 lift m ru ArithmeticTypedSourcePackets.read_rename|lift m rv ArithmeticTypedSourcePackets.read_rename].
Defined.

Lemma head_sum_ren n a raised U V b left right L H dl dr f:
 rn f (sum (read_heads n a raised U V b left right L H dl dr))=
 sum (read_heads (rn f n)(rn f a)(rn f raised)(rn f U)(rn f V)(rn f b)(rn f left)(rn f right)(rn f L)(rn f H)(rn f dl)(rn f dr)).
Proof.
 unfold read_heads,sum,query,ss,ArithmeticCapturedBinderRead.inner;cbn [fold_right rename_term].
 repeat rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term].
 repeat rewrite ArithmeticBinaryConstructors.binary_rename;repeat rewrite ArithmeticArgumentPruning.unary_rename;
 repeat rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.

Local Abbreviation footprint:=ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation witness_up:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Theorem collect G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y c
 (p:diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y)
 (low:derives G(Le k one))(num:wit G Natural [c;Succ i])(valid:wit G Code [raised]):
 derives G(And(Eq x i)(Eq y j)).
Proof.
 destruct p as [ms mk src prices [W1 [R1 [m1 sh]]] [W2 [R2 [m2 su]]] [W3 [R3 [m3 sv]]] ru rv].
 destruct num as [W4 [R4 [m4 cv]]];destruct valid as [W5 [R5 [m5 cr]]].
 pose (v:=binder_size (Succ n)(xt D A)U V b c). pose (heads:=read_heads n a raised U V b left right L H dl dr).
 pose (fields:=[footprint S;footprint K;W1;W2;W3;W4;W5;size 256 v;sum heads;
   invoke Natural [basecode;Zero];invoke Maximum [Succ i;Zero;Succ i]]).
 pose (limit:=sum fields).
 eapply (ArithmeticSourceModelWitnesses.with_model G limit);intros J f R N T E m _ _ _ _ cfg.
 pose (M:=ArithmeticTypedModelSyntax.instance (rn f limit)R N T E).
 assert (bound:forall h0,position h0 fields->derives J(Le (rn f h0)(rn f limit)))
   by (intros h0 found;exact (m _ (ArithmeticFusedZeroSelection.component G fields h0 found))).
 assert (syn:forall h0,position h0 fields->derives J(Le (rn f h0)(syntax_bound M)))
   by (intros;eapply transitive;[eapply bound;eassumption|apply ArithmeticTypedModelSyntax.syntax_cover]).
 assert (norm:forall h0,position h0 fields->derives J(Le (rn f h0)(normal_bound M)))
   by (intros;eapply transitive;[eapply bound;eassumption|apply ArithmeticTypedModelSyntax.normal_cover]).
 pose (S1:=rename_parameters f S). pose (K1:=rename_parameters f K).
 pose (is0:=ArithmeticGreedyClassifierGrades.inclusion J S1 _ R N T E ltac:(lift m ms conditions_rename) cfg
   ltac:(change (derives J (Le (rn f (footprint S))(rn f limit)));pay bound)).
 pose (ik:=ArithmeticGreedyClassifierGrades.inclusion J K1 _ R N T E ltac:(lift m mk conditions_rename) cfg
   ltac:(change (derives J (Le (rn f (footprint K))(rn f limit)));pay bound)).
 assert (transfer:forall W R0 op xs,position W fields->derives G(model W R0 (Succ W))->derives G(fact R0(Succ W)op xs)->
   derives J(rc M op (map (rn f) xs))).
 { intros W R0 op xs pos mat accepted;eapply ArithmeticModelCarrier.original_fact;[exact (syn W pos)|
   lift m mat model_rename|exact (original_model _ _ cfg)|lift m accepted fact_rename]. }
 assert (ss0:derives J(Le (rn f (size 256 v))(syntax_bound M))) by (pay syn).
 assert (nn0:derives J(Le (rn f (size 256 v))(normal_bound M))) by (pay norm).
 unfold v in ss0,nn0;rewrite ArithmeticTermTowerBounds.iterate_rename,binder_size_ren,ArithmeticBinaryConstructors.binary_rename in ss0,nn0.
 assert (shead:derives J(Le (rn f (sum heads))(syntax_bound M))) by (pay syn).
 assert (nhead:derives J(Le (rn f (sum heads))(normal_bound M))) by (pay norm).
 unfold heads in shead,nhead;rewrite head_sum_ren in shead,nhead.
 eapply (check J M (rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)(rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j)(rn f c)
   (rn f raised)(rn f left)(rn f right)(rn f L)(rn f H)(rn f dl)(rn f dr)(rn f l)(rn f x)(rn f h)(rn f y) cfg (m _ low)).
 - exact (source_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ is0 ltac:(lift m src source_ren)).
 - exact (transfer W4 R4 _ _ ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]) m4 cv).
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact ik|lift m prices ArithmeticRankedLookupInterfaces.grades_ren].
 - exact ss0.
 - exact nn0.
 - exact (syn (invoke Natural [basecode;Zero]) ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further])).
 - pose proof (syn (invoke Maximum [Succ i;Zero;Succ i]) ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further])) as b0;
   rewrite ArithmeticCallSyntax.invoke_rename in b0;exact b0.
 - intros z pos;eapply transitive;[exact (ArithmeticFusedZeroSelection.component J _ z pos)|exact shead].
 - intros z pos;eapply transitive;[exact (ArithmeticFusedZeroSelection.component J _ z pos)|exact nhead].
 - exact (transfer W1 R1 _ _ ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]) m1 sh).
 - exact (transfer W5 R5 _ _ ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]) m5 cr).
 - exact (transfer W2 R2 _ _ ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]) m2 su).
 - exact (transfer W3 R3 _ _ ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]) m3 sv).
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ik|lift m ru ArithmeticTypedSourcePackets.read_rename].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ik|lift m rv ArithmeticTypedSourcePackets.read_rename].
Qed.
Lemma at_code G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y (p:diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y)
 (low:derives G(Le k one))(valid:wit G Code [raised]):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply (with_numeral G (Succ i));intros J f c m num.
 exact (collect J (rename_parameters f S)(rename_parameters f K)(rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)(rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j)(rn f raised)(rn f left)(rn f right)(rn f L)(rn f H)(rn f dl)(rn f dr)(rn f l)(rn f x)(rn f h)(rn f y) c (diagram_up G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y J f m p) (m _ low) num (witness_up _ _ _ _ _ m valid)).
Qed.

Lemma at_scope G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y (p:diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y)
 (low:derives G(Le k one))(sa:sc G n a):derives G(And(Eq x i)(Eq y j)).
Proof.
 pose (sh:=lift_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p).
 eapply (lifted_code G n a raised _ sa sh);intros J f m valid.
 exact (at_code J (rename_parameters f S)(rename_parameters f K)(rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)(rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j)(rn f raised)(rn f left)(rn f right)(rn f L)(rn f H)(rn f dl)(rn f dr)(rn f l)(rn f x)(rn f h)(rn f y) (diagram_up G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y J f m p) (m _ low) valid).
Qed.

Theorem at_diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y (p:diagram G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y)
 (low:derives G(Le k one)):derives G(And(Eq x i)(Eq y j)).
Proof.
 destruct p as [ms mk src old sh su sv ru rv].
 pose (p:=Diagram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ms mk src old sh su sv ru rv).
 assert (na:derives G(nf S n a)) by (get (and_left _ _ _ (and_left _ _ _ src))).
 eapply (ArithmeticFusedHigherSweepWorker.scoped G S n a _ ms na);intros J f m sa.
 exact (at_scope J (rename_parameters f S)(rename_parameters f K)(rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)(rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j)(rn f raised)(rn f left)(rn f right)(rn f L)(rn f H)(rn f dl)(rn f dr)(rn f l)(rn f x)(rn f h)(rn f y) (diagram_up G S K n D A a ca k U V da i b j raised left right L H dl dr l x h y J f m p) (m _ low) sa).
Qed.
Theorem at_read G P Q n D A a ca k U V da i b j L H l x h y raw script
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(src:derives G(source P n D A a ca k U V da i b j))
 (low:derives G(Le k one))(prices:derives G(grades Q n D L H l x h y))
 (sub:wit G Substitute [Zero;a;pi U V;raw])(rd:derives G(read Q n raw script (pi L H))):
 derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply (ArithmeticFusedSelectedResultComponents.read_components G Q n a U V raw script L H _ mq sub rd).
 intros J f raised left right dl dr m sh su sv ru rv.
 eapply (at_diagram J (rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f a)(rn f ca)(rn f k)
   (rn f U)(rn f V)(rn f da)(rn f i)(rn f b)(rn f j)raised left right(rn f L)(rn f H)dl dr(rn f l)(rn f x)(rn f h)(rn f y));[|exact (m _ low)].
 constructor;[lift m mp conditions_rename|lift m mq conditions_rename|lift m src source_ren|
   lift m prices ArithmeticRankedLookupInterfaces.grades_ren|exact sh|exact su|exact sv|exact ru|exact rv].
Qed.
End ArithmeticFusedSelectedProductWitness.
Print Assumptions ArithmeticFusedSelectedProductWitness.compare.
Print Assumptions ArithmeticFusedSelectedProductWitness.rank_one.
Print Assumptions ArithmeticFusedSelectedProductWitness.reads.
Print Assumptions ArithmeticFusedSelectedProductWitness.check.
Print Assumptions ArithmeticFusedSelectedProductWitness.at_diagram.
Print Assumptions ArithmeticFusedSelectedProductWitness.at_read.
