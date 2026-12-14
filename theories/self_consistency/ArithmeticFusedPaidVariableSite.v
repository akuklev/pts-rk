(** Bounded return at a signed, zero-headed original call whose argument
    is a variable. Both indices are observed in the original typing. The
    child's typing and the two callee sort codes are reconstructed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPaidObservedReturn ArithmeticFusedPaidCopyBounds ArithmeticFusedPaidLowerRow ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedMarkedZeroGrades ArithmeticFusedCopiedVariableOperand ArithmeticFusedCompactVariableOrigin ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors
 ArithmeticCapturedIntermediate ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedProductFrame
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticNormalizedApplicationOrigin ArithmeticFreshProductGrades ArithmeticCapturedLiteralEntry
 ArithmeticCapturedLowerEntry ArithmeticNeutralLiteralEndpoint ArithmeticSourceTypedEndpoint ArithmeticProjectedRawInput ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticTypedEnvironmentSyntax ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelContractum ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticNeutralTraceReadback ArithmeticRankedLookupInterfaces
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallCongruence
 ArithmeticScopeCarrier ArithmeticAuxiliaryScope ArithmeticSuperdevelopmentSubstitutionHeight.
Module ArithmeticFusedPaidVariableSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation form:=ArithmeticFusedPaidLowerRow.formation.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows. Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface.
Local Opaque iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma scope_at_digit G M r n first last len L index y v
 (mm:derives G(conditions M))(space:derives G(Le(iterate 3413 v)(syntax_bound M)))
 (nn:derives G(Le n v))(size:derives G(Le(r 0)(iterate 650 v)))
 (where0:derives G(pos r n first last len L index y))(normal:derives G(nf M n y)):sc G n y.
Proof.
 exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
 eapply(ArithmeticAuxiliaryScope.normal_scope G true _ _ _ _ _ _ n y (reflexive _ _)
   (original_model _ _ mm)(original_model _ _ mm)(normal_model _ _ mm)normal).
 eapply (ArithmeticScopeCarrier.head_bound G(iterate 652 v)).
 - eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|].
   rewrite <-iterate_add;exact(transitive _ _ _ _ (height_monotone (54+652) 3413 ltac:(lia)G v)space).
 - eapply transitive;[exact nn|apply increasing].
 - exact(and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ size where0)).
Defined.

Definition source_fields O M n D y A B t F a b c i d j ca av cb bv :=
 And(ty O n D(lam A t)(pi A B))
 (And(ArithmeticFusedMarkedCalleeHistory.declaration O (slots n D y A B F(pi a b)c i d j)t)
 (And(target M n D F(pi a b)d)(ArithmeticRankedLookupInterfaces.grades M n D a b ca av cb bv))).

Lemma source_fields_ren O M n D y A B t F a b c i d j ca av cb bv g:
 rename_formula g(source_fields O M n D y A B t F a b c i d j ca av cb bv)=
 source_fields (rename_parameters g O)(rename_parameters g M)(rename_term g n)(rename_term g D)(rename_term g y)
 (rename_term g A)(rename_term g B)(rename_term g t)(rename_term g F)(rename_term g a)(rename_term g b)
 (rename_term g c)(rename_term g i)(rename_term g d)(rename_term g j)(rename_term g ca)(rename_term g av)(rename_term g cb)(rename_term g bv).
Proof.
 unfold source_fields;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticFusedMarkedCalleeHistory.declaration_ren,ArithmeticSourceTypedEndpoint.typed_ren,
 ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.

Theorem from_source G X K P M Z root v p t table fn operand fn_type os mark al bl height name x U V s arg T F Vn a b z ca av cb bv tr hs ds
 y dom cod count L
 (O:=obs X)(n:=p 0)(D:=p 1)(A:=p 2)(B:=p 3)(sp:=slots n D y A B F(pi a b)(p 6)(p 7)(p 8)(p 9))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(mx:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (outer:derives G(src X n D fn operand fn_type os))
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table n D operand(os 0)(os 12)(os 3) A t B(p 6)(p 7)(p 8)(p 9) mark al bl height))
 (inner:derives G(src X(Succ n)(ctx p)(var name) x(pi U V)s))
 (mp:derives G(conditions P))(store:ArithmeticCapturedIntermediate.room G P M Z v)
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (parent:derives G(ArithmeticNormalizedApplicationOrigin.parts P(Succ n)(ctx p)(app(var name) x)arg T U V ca av cb bv tr hs ds))
 (kids:derives G(ArithmeticNeutralLiteralEndpoint.smaller M n D F Vn a b z ca cb))
 (prices:derives G(fee root count v))
 (ref0:caller G root n D dom cod(pi a b)count L a b av bv):
 derives G(source_fields O M n D y A B t F a b(p 6)(p 7)(p 8)(p 9)ca av cb bv).
Proof.
 pose(mo:=and_left _ _ _ ready). pose(mm:=ArithmeticCapturedIntermediate.model _ _ _ _ _ store).
 pose(bs:=ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ store). pose(bn:=ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ store).
 pose(inP:=ArithmeticCapturedIntermediate.from_children _ _ _ _ _ store).
 pose(cap:=height_monotone 1264 3413 ltac:(lia)G v).
 pose(space:=ArithmeticFusedPaidLowerRow.scope_cost G O M v cs cn (transitive _ _ _ _ cap bs)(transitive _ _ _ _ cap bn)).
 pose(inO:=ArithmeticFusedMarkedCallerReturn.include_source G O M mo mm space).
 pose(head:=and_left _ _ _ outer). pose(origarg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ head)))).
 pose(original_grades:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ head)))).
 pose(match0:=ArithmeticFusedMarkedZeroGrades.at_mark G X table K n D operand(os 0)(os 12)(os 2)(os 3)A t B(p 6)(p 7)(p 8)(p 9)
   mark al bl height name x U V s mo mx idx signed origarg (and_left _ _ _ original_grades)inner).
 assert(callee:derives G(ty O n D(lam A t)(pi A B))).
 { eapply ArithmeticFactTransport.transport;[|exact origarg];repeat first[split|apply eq_reflexivity|exact tt|field signed]. }
 assert(src0:derives G(ArithmeticFusedMarkedCalleeHistory.declaration O sp t))by(apply and_intro;[field signed|apply and_intro;field signed]).
 pose(walk:=ArithmeticGreedyBetaInterfaces.product_path _ _ _ _ _ _ _ _ _ _ _ _ _ ref0).
 pose(tp:=ArithmeticFusedPaidCopyBounds.digit G(root 0)L Zero(pi a b)v (and_left _ _ _ prices)(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk)).
 pose(coord:=fun k=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[n;D;lam A t;pi A B]k callee)cn).
 pose(sized:=height_monotone (256+652)3413 ltac:(lia)G v).
 pose(fixed:=ArithmeticFusedPaidCopyBounds.from_children G X P M(iterate 652 v)(Succ n)(ctx p)n D(var name) x arg U V T F Vn a b z ca av cb bv tr hs ds s
   mo mp mm inO inP ltac:(rewrite <-iterate_add;exact(transitive _ _ _ _ sized bs))ltac:(rewrite <-iterate_add;exact(transitive _ _ _ _ sized bn))
   (transitive _ _ _ _ (coord 0)(increasing 652 G v))(transitive _ _ _ _ (coord 1)(increasing 652 G v))tp
   (transitive _ _ _ _ cs(increasing 652 G v))inner parent kids).
 pose(got:=and_left _ _ _ fixed).
 assert(returns:derives G(target M n D F(pi a b)(p 8))).
 { apply and_intro;[field got|apply and_intro;[field got|apply and_intro;[|field got]]].
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ got)))].
   repeat first[split|apply eq_reflexivity|exact tt|unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(and_right _ _ _ match0)]]. }
 apply and_intro;[exact callee|apply and_intro;[exact src0|apply and_intro;[exact returns|exact(and_left _ _ _ (and_right _ _ _ fixed))]]].
Qed.

Theorem at_typed_histories G X K P M Z q r root v p t table fn operand fn_type os mark al bl height name x U V s arg T F Vn a b z ca av cb bv tr hs ds
 paid_x y word pred digits len old new terminal dom cod sh count L
 (O:=obs X)(n:=p 0)(D:=p 1)(A:=p 2)(B:=p 3)(sp:=slots n D y A B F(pi a b)(p 6)(p 7)(p 8)(p 9))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(mx:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (outer:derives G(src X n D fn operand fn_type os))
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table n D operand(os 0)(os 12)(os 3) A t B(p 6)(p 7)(p 8)(p 9) mark al bl height))
 (inner:derives G(src X(Succ n)(ctx p)(var name) x(pi U V)s))
 (mp:derives G(conditions P))(store:ArithmeticCapturedIntermediate.room G P M Z v)
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (parent:derives G(ArithmeticNormalizedApplicationOrigin.parts P(Succ n)(ctx p)(app(var name) x)arg T U V ca av cb bv tr hs ds))
 (kids:derives G(ArithmeticNeutralLiteralEndpoint.smaller M n D F Vn a b z ca cb))
 (fq:derives G(fr q))(fr0:derives G(fr r))
 (budget:derives G(fee q len v))(small:derives G(Le(r 0)(iterate 650 v)))(prices:derives G(fee root count v))
 (child:derives G(typed M n D y A))
 (body:derives G(next q n t paid_x word pred F))(loc:derives G(pos r n paid_x y pred digits Zero y))
 (sx:sc G n paid_x)
 (ad:adv G n B paid_x old new)(route:path G n(lam A t)(s 6)U V(s 7)old terminal dom cod sh)
 (ref0:caller G root n D dom cod(pi a b)count L a b av bv):
 derives G(And(rows M v sp t)(form M n D F a b (p 8)(p 9)ca av cb bv)).
Proof.
 pose(data:=from_source G X K P M Z root v p t table fn operand fn_type os mark al bl height name x U V s arg T F Vn a b z ca av cb bv tr hs ds
   y dom cod count L ready mx idx outer signed inner mp store cs cn parent kids prices ref0).
 pose(callee:=and_left _ _ _ data). pose(src0:=and_left _ _ _ (and_right _ _ _ data)).
 pose(formed:=and_right _ _ _ (and_right _ _ _ data)). pose(returns:=and_left _ _ _ formed).
 pose(mo:=and_left _ _ _ ready). pose(mm:=ArithmeticCapturedIntermediate.model _ _ _ _ _ store).
 pose(bs:=ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ store). pose(bn:=ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ store).
 pose(cap:=height_monotone 1264 3413 ltac:(lia)G v).
 pose(space:=ArithmeticFusedPaidLowerRow.scope_cost G O M v cs cn (transitive _ _ _ _ cap bs)(transitive _ _ _ _ cap bn)).
 pose(before:=and_left _ _ _ src0). pose(bsort:=and_left _ _ _ (and_right _ _ _ before)).
 pose(bodyty:=and_left _ _ _ (and_right _ _ _ src0)).
 pose(coord:=fun k=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[n;D;lam A t;pi A B]k callee)cn).
 pose(sy:=scope_at_digit G M r n paid_x y pred digits Zero y v mm bs (coord 0)small loc(and_right _ _ _ child)).
 pose(scoped:=ArithmeticFusedMarkedCallerReturn.source_scope G O M).
 eapply (ArithmeticFusedPaidObservedReturn.at_histories G O P M Z q r root v n D y A t B F a b (p 6)(p 7)(p 8)(p 9)
   paid_x y pred digits Zero word pred (lam A t)(s 6)U V (s 7) old new terminal dom cod sh count L ca av cb bv len mo store fq fr0 cs cn sx sy
   (scoped _ _ _ _ mo mm space bodyty)(scoped _ _ _ _ mo mm space bsort)(scoped _ _ _ _ mo mm space callee)budget small prices
   callee src0 child returns (and_right _ _ _ formed)body loc).
 - field(and_left _ _ _ (and_right _ _ _ inner)).
 - exact ad.
 - exact route.
 - exact ref0.
Qed.

Theorem at_histories G X K P M Z q r qtype root v p t table fn operand fn_type os mark al bl height name d U V s arg T F Vn a b z ca av cb bv tr hs ds
 paid_x y word pred digits initword len dword dlen actual old new terminal dom cod sh count L
 (O:=obs X)(n:=p 0)(D:=p 1)(A:=p 2)(B:=p 3)(sp:=slots n D y A B F(pi a b)(p 6)(p 7)(p 8)(p 9))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(mx:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (outer:derives G(src X n D fn operand fn_type os))
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table n D operand(os 0)(os 12)(os 3) A t B(p 6)(p 7)(p 8)(p 9) mark al bl height))
 (inner:derives G(src X(Succ n)(ctx p)(var name)(var d)(pi U V)s))
 (mp:derives G(conditions P))(store:ArithmeticCapturedIntermediate.room G P M Z v)
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (parent:derives G(ArithmeticNormalizedApplicationOrigin.parts P(Succ n)(ctx p)(app(var name)(var d))arg T U V ca av cb bv tr hs ds))
 (kids:derives G(ArithmeticNeutralLiteralEndpoint.smaller M n D F Vn a b z ca cb))
 (fq:derives G(fr q))(fr0:derives G(fr r))(fc:derives G(fr qtype))
 (budget:derives G(fee q len v))(small:derives G(Le(r 0)(iterate 650 v)))(prices:derives G(fee root count v))
 (arg_run:derives G(next r n(var d)(lam A t)initword len y))(dom_run:derives G(next qtype n(s 0)(lam A t)dword dlen actual))
 (body:derives G(next q n t paid_x word pred F))(loc:derives G(pos r n paid_x y pred digits Zero y))
 (sx:sc G n paid_x)
 (ad:adv G n B paid_x old new)(route:path G n(lam A t)(s 6)U V(s 7)old terminal dom cod sh)
 (ref0:caller G root n D dom cod(pi a b)count L a b av bv):
 derives G(And(rows M v sp t)(form M n D F a b (p 8)(p 9)ca av cb bv)).
Proof.
 pose(mo:=and_left _ _ _ ready). pose(mm:=ArithmeticCapturedIntermediate.model _ _ _ _ _ store).
 pose(bs:=ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ store). pose(bn:=ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ store).
 pose(cap:=height_monotone 1264 3413 ltac:(lia)G v).
 pose(space:=ArithmeticFusedPaidLowerRow.scope_cost G O M v cs cn (transitive _ _ _ _ cap bs)(transitive _ _ _ _ cap bn)).
 pose(inO:=ArithmeticFusedMarkedCallerReturn.include_source G O M mo mm space).
 assert(src0:derives G(ArithmeticFusedMarkedCalleeHistory.declaration O sp t))by(apply and_intro;[field signed|apply and_intro;field signed]).
 pose(dsort:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src0))).
 pose(vcap:=height_monotone 384 3413 ltac:(lia)G v).
 pose(child:=ArithmeticFusedCopiedVariableOperand.at_copy G X K M qtype r n D A B name d U V s(lam A t)initword len y dword dlen actual v(p 6)
   mo mm inO mx idx fc fr0 cn (transitive _ _ _ _ vcap bs)(transitive _ _ _ _ vcap bn)dsort inner arg_run dom_run).
 exact(at_typed_histories G X K P M Z q r root v p t table fn operand fn_type os mark al bl height name(var d)U V s arg T F Vn a b z ca av cb bv tr hs ds
   paid_x y word pred digits len old new terminal dom cod sh count L ready mx idx outer signed inner mp store cs cn parent kids
   fq fr0 budget small prices child body loc sx ad route ref0).
Qed.
End ArithmeticFusedPaidVariableSite.
Print Assumptions ArithmeticFusedPaidVariableSite.at_histories.
Print Assumptions ArithmeticFusedPaidVariableSite.at_typed_histories.
