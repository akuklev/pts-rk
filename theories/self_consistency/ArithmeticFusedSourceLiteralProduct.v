(** A product of two universe terms can be retyped in the parent context,
    at the original classifier, for any operand and any number of sweeps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticFusedCompactVariableOrigin
 ArithmeticTypingLeafValues ArithmeticTypingLocalConstructors ArithmeticNormalizedProgram ArithmeticFusedZeroSelection
 ArithmeticSourceBetaSort ArithmeticSortEndpointTyping ArithmeticProductEndpointTyping ArithmeticTypedSourceProductTyping
 ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer ArithmeticBetaProductTyping ArithmeticTypingContext
 ArithmeticAuxiliaryTypingConstructors ArithmeticSourceModelWitnesses ArithmeticFusedSelectedResultProduct
 ArithmeticFusedPathDeclarationSquareRows ArithmeticOperationLeaves ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticSelectedSubstitutionLeaves ArithmeticSourceTypedEndpoint
 ArithmeticTypedSourceParallelContractum ArithmeticSelectedCodomainLeaves ArithmeticTypedModelSyntax ArithmeticDomainSyntax
 ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceBinderOffsets
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticSourceApplicationObservations
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticSourceApplicationSelection ArithmeticTypedSourceParallelEntries ArithmeticFusedOuterSourceRules ArithmeticFusedOuterSourceSelect.
Module ArithmeticFusedSourceLiteralProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi).
Local Abbreviation prod0 a b:=(pi (srt a) (srt b)). Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw P op xs:=(fact (syntax_table P) (Succ (syntax_bound P)) op xs).
Local Abbreviation components:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Opaque iterate.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Local Ltac moved m h law := ea_transport m h law.
Local Ltac shapes:=repeat first [rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename].
Definition cost n D a b:=sum [Succ n;xt D (srt a);prod0 a b;
  ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [Succ n;xt D (srt a)]].
Lemma cost_sub n D a b f:subst_term f (cost n D a b)=cost (subst_term f n)(subst_term f D)(subst_term f a)(subst_term f b).
Proof. unfold cost,sum,ArithmeticNormalizedProgram.query;cbn [fold_right subst_term];
 rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma height_cost:height (cost (Var 0)(Var 1)(Var 2)(Var 3))<=128. Proof. vm_compute;lia. Qed.
Lemma cost_bound G v n D a b (nn:derives G (Le n v)) (dd:derives G (Le D v))
 (aa:derives G (Le a v)) (bb:derives G (Le b v)): derives G (Le (cost n D a b) (iterate 128 v)).
Proof.
 assert (en:forall i,derives G (Le (nth i [n;D;a;b] Zero) v)) by (intros [|[|[|[|i]]]];cbn [nth];try assumption;destruct i;apply zero).
 pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)(Var 3)) G _ v en) as k;rewrite cost_sub in k.
 eapply transitive;[exact k|apply height_monotone;exact height_cost].
Qed.

Definition resources P Q v n D:=And (conditions P) (And (conditions Q) (And (inc P Q)
 (And (Le (normal_bound P) v) (And (Le (iterate 384 v) (syntax_bound Q)) (And (Le (iterate 384 v) (normal_bound Q))
 (And (Le n v) (Le D v))))))).
Lemma resources_ren P Q v n D f:rename_formula f (resources P Q v n D)=
 resources (rename_parameters f P)(rename_parameters f Q)(rn f v)(rn f n)(rn f D).
Proof. unfold resources;cbn [rename_formula];rewrite !conditions_rename,ArithmeticTypedSourceTransfer.includes_rename,!iterate_rename;reflexivity. Qed.

Lemma sort_in G P Q n D n0 D0 a c v (mp:derives G (conditions P)) (mq:derives G (conditions Q))
 (bs:derives G (Le (iterate 256 v) (syntax_bound Q))) (bn:derives G (Le (iterate 256 v) (normal_bound Q)))
 (nn:derives G (Le n v)) (dd:derives G (Le D v)) (aa:derives G (Le a v)) (ctx:derives G (wf Q n D))
 (old:derives G (ty P n0 D0 (srt a) (srt c))):derives G (typed Q n D (srt a) (srt c)).
Proof.
 pose (cl:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mp) old).
 pose (room:=ArithmeticSortEndpointTyping.funding _ _ _ _ _ _ _ mq mp bs bn nn dd aa).
 pose (ret:=ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ room ctx old).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ ret)];eqs|exact (and_right _ _ _ ret)].
Qed.

Lemma formed G P Q v n D m E a b ca i cb j c cv
 (rs:derives G (resources P Q v n D)) (ctx:derives G (wf Q n D))
 (old:derives G (components P m E (srt a)(srt b) cv ca i cb j))
 (num:derives G (raw P Natural [c;cv])) (cc:derives G (Le c (normal_bound P))):
 derives G (typed Q n D (prod0 a b)(srt c)).
Proof.
 pose (mp:=and_left _ _ _ rs). pose (mq:=and_left _ _ _ (and_right _ _ _ rs)).
 assert (iq:derives G (inc P Q)) by field rs.
 assert (rw:derives G (Le (normal_bound P) v)) by field rs.
 assert (l:derives G (ty P m E (srt a)(srt ca))) by field old.
 assert (r:derives G (ty P (Succ m)(xt E (srt a))(srt b)(srt cb))) by field old.
 pose (aa:=transitive _ _ _ _ (ArithmeticSourceBetaSort.code _ _ _ _ _ _ l) rw).
 pose (bb:=transitive _ _ _ _ (ArithmeticSourceBetaSort.code _ _ _ _ _ _ r) rw).
 pose (w:=iterate 128 v). pose (paid:=cost_bound G v n D a b ltac:(field rs) ltac:(field rs) aa bb).
 assert (bs:derives G (Le (iterate 256 w) (syntax_bound Q))) by (unfold w;rewrite <-iterate_add;field rs).
 assert (bn:derives G (Le (iterate 256 w) (normal_bound Q))) by (unfold w;rewrite <-iterate_add;field rs).
 assert (wide:forall x,derives G (Le x v)->derives G (Le x w)) by (intros;eapply transitive;[eassumption|apply increasing]).
 assert (in_cost:forall x,ArithmeticFusedZeroSelection.position x [Succ n;xt D (srt a);prod0 a b;ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [Succ n;xt D (srt a)]]->
          derives G (Le x w)) by (intros x found;eapply transitive;[exact (ArithmeticFusedZeroSelection.component _ _ _ found)|exact paid]).
 pose (dom:=sort_in G P Q n D m E a ca w mp mq bs bn (wide n ltac:(field rs)) (wide D ltac:(field rs)) (wide a aa) ctx l).
 assert (extctx:derives G (wf Q (Succ n)(xt D (srt a)))).
 { eapply ArithmeticTypingLocalConstructors.wf_extension;[exact (normal_model _ _ mq)|exact (original_model _ _ mq)|
   exact (and_left _ _ _ dom)|exact (and_right _ _ _ dom)|eapply ArithmeticTypedSourceTransfer.numeric;[exact iq|field old]|
   eapply transitive;[apply in_cost;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|eapply transitive;[apply increasing|exact bn]]]. }
 pose (cod:=sort_in G P Q (Succ n)(xt D (srt a)) (Succ m)(xt E (srt a)) b cb w mp mq bs bn
   (in_cost (Succ n) ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]))
   (in_cost (xt D (srt a)) ltac:(repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further])) (wide b bb) extctx r).
 eapply (ArithmeticProductEndpointTyping.product G Q w n D (srt a)(srt b) ca i cb j c cv mq bs bn);
 solve [apply wide;field rs|apply in_cost;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|exact (wide c (transitive _ _ _ _ cc rw))|
   exact dom|exact cod|eapply ArithmeticTypedSourceTransfer.numeric;[exact iq|first [field old|exact num]]].
Qed.

Lemma under_sort G P Q v n D m E a b T c cv (rs:derives G (resources P Q v n D))
 (ctx:derives G (wf Q n D)) (nt:derives G (nf P m (prod0 a b))) (judgment:derives G (ty P m E (prod0 a b) T))
 (eq:derives G (Eq T (srt c))) (num:derives G (raw P Natural [c;cv])):derives G (typed Q n D (prod0 a b) T).
Proof.
 assert (tc:derives G (ty P m E (prod0 a b)(srt c))) by (eapply ArithmeticFactTransport.transport;[|exact judgment];eqs).
 pose (price:=ArithmeticTypingLocalConstructors.type_sort_code G (normal_bound P)(normal_table P) m E (prod0 a b) c tc).
 eapply (ArithmeticBetaProductTyping.at_sort G P m E (srt a)(srt b) T c cv _ (and_left _ _ _ rs) nt judgment eq num).
 intros J f ca i cb j move old. rewrite ArithmeticFusedCompactVariableOrigin.typed_ren;shapes.
 rewrite !ArithmeticArgumentPruning.unary_rename in old.
 pose (out:=formed J (rename_parameters f P)(rename_parameters f Q)(rn f v)(rn f n)(rn f D)(rn f m)(rn f E)(rn f a)(rn f b)
   ca i cb j (rn f c)(rn f cv) ltac:(moved move rs resources_ren) ltac:(unfold wf in *;moved move ctx ArithmeticNormalizedFacts.fact_rename)
   old ltac:(moved move num fact_rename) (move _ price)).
 pose proof (move _ eq) as same;cbn [rename_formula] in same;rewrite ArithmeticArgumentPruning.unary_rename in same.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ out)];repeat first [split|apply eq_reflexivity|apply symmetry;exact same|exact tt]|
 exact (and_right _ _ _ out)].
Qed.

Theorem retype G P Q v n D m E a b T (rs:derives G (resources P Q v n D)) (ctx:derives G (wf Q n D))
 (nt:derives G (nf P m (prod0 a b))) (judgment:derives G (ty P m E (prod0 a b) T)):derives G (typed Q n D (prod0 a b) T).
Proof.
 eapply (ArithmeticBetaProductTyping.sort G P m E (srt a)(srt b) T _ (and_left _ _ _ rs) judgment).
 intros J f c cv move eq num. rewrite ArithmeticFusedCompactVariableOrigin.typed_ren;shapes.
 eapply (under_sort J (rename_parameters f P)(rename_parameters f Q)(rn f v)(rn f n)(rn f D)(rn f m)(rn f E)(rn f a)(rn f b)(rn f T)c cv).
 - moved move rs resources_ren.
 - unfold wf in *;moved move ctx ArithmeticNormalizedFacts.fact_rename.
 - pose proof (move _ nt) as x;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in x;repeat rewrite ArithmeticBinaryConstructors.binary_rename in x; repeat rewrite ArithmeticArgumentPruning.unary_rename in x;exact x.
 - pose proof (move _ judgment) as x;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in x;repeat rewrite ArithmeticBinaryConstructors.binary_rename in x; repeat rewrite ArithmeticArgumentPruning.unary_rename in x;exact x.
 - exact eq.
 - exact num.
Qed.

Lemma substitute G k x a b z (copy:wit G Substitute [k;x;prod0 a b;z]):derives G (Eq z (prod0 a b)).
Proof.
 eapply (ArithmeticFusedSelectedResultProduct.product G k x (srt a)(srt b) z _ copy).
 intros J f y l h move shape shift [W [R [mr sl]]] [V [S0 [ms sr]]].
 cbn [rename_formula];shapes. rewrite ArithmeticArgumentPruning.unary_rename in sl,sr.
 eapply transitivity;[exact shape|apply ArithmeticBinaryConstructors.binary_equal];
 eapply ArithmeticOperationLeaves.substitution_sort_value;[exact mr|exact sl|exact ms|exact sr].
Qed.

Theorem endpoint G P Q q v n D A x t T a b L r u
 (rs:derives G (resources P Q v n D)) (frame:derives G (fr q)) (ctx:derives G (wf Q n D))
 (nt:derives G (nf P (Succ n) t)) (judgment:derives G (ty P (Succ n)(xt D A)t T))
 (shape:derives G (Eq t (prod0 a b))) (history:derives G (next q n t x L r u)):
 derives G (typed Q n D u T).
Proof.
 assert (ty0:derives G (ty P (Succ n)(xt D A)(prod0 a b) T)) by (eapply ArithmeticFactTransport.transport;[|exact judgment];eqs).
 assert (nf0:derives G (nf P (Succ n)(prod0 a b))) by (eapply ArithmeticFactTransport.transport;[|exact nt];eqs).
 pose (out:=retype _ _ _ _ _ _ _ _ _ _ _ rs ctx nf0 ty0).
 assert (value:derives G (Eq u (prod0 a b))).
 { eapply ArithmeticSelectedSubstitutionLeaves.pinned;[exact (and_left _ _ _ (and_right _ _ _ rs))|exact frame|exact (and_right _ _ _ out)|exact history|].
   intros J f z move act. shapes.
   pose proof (move _ shape) as tag;cbn [rename_formula] in tag;repeat rewrite ArithmeticBinaryConstructors.binary_rename in tag; repeat rewrite ArithmeticArgumentPruning.unary_rename in tag.
   pose proof (move _ frame) as fr0;rewrite ArithmeticParallelPassObservation.frame_rename in fr0.
   apply (substitute J Zero (rn f x)(rn f a)(rn f b) z).
   exists (rn f (q 2)),(rn f (q 1));split;[exact (and_left _ _ _ fr0)|eapply ArithmeticFactTransport.transport;[|exact act];eqs]. }
 pose (back:=symmetry _ _ _ value).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ out)| |exact (and_right _ _ _ out)];eqs.
Qed.

Lemma context G P Q v n D x A (rs:derives G (resources P Q v n D)) (tx:derives G (ty P n D x A)):
 derives G (wf Q n D).
Proof.
 eapply (ArithmeticTypedSourceTransfer.auxiliary G P Q ArithmeticNormalizedProgram.Wf);[field rs|].
 eapply ArithmeticTypingContext.typing_context;[exact (normal_model _ _ (and_left _ _ _ rs))|exact tx].
Qed.

Theorem reenter G P Q q v n D A x t C c a b L K r u z
 (rs:derives G (resources P Q v n D)) (frame:derives G (fr q)) (tx:derives G (ty P n D x A))
 (nt:derives G (nf P (Succ n) t)) (ht:derives G (ty P (Succ n)(xt D A)t C))
 (hc:derives G (ty P (Succ n)(xt D A)C (srt c))) (shape:derives G (Eq t (prod0 a b)))
 (body:derives G (next q n t x L r u)) (cod:derives G (next q n C x K r z)):
 derives G (ArithmeticSourceTypedEndpoint.typed Q n D u z c).
Proof.
 pose (ret:=endpoint G P Q q v n D A x t C a b L r u rs frame (context _ _ _ _ _ _ _ _ rs tx) nt ht shape body).
 assert (pr:derives G (ty P (Succ n)(xt D A)(prod0 a b) C)) by (eapply ArithmeticFactTransport.transport;[|exact ht];eqs).
 eapply (ArithmeticBetaProductTyping.sort G P (Succ n)(xt D A)(srt a)(srt b) C _ (and_left _ _ _ rs) pr).
 intros J f sc sv move eq num;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof (move _ rs) as rr;rewrite resources_ren in rr.
 pose proof (move _ hc) as hc0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in hc0.
 pose (P1:=rename_parameters f P);pose (Q1:=rename_parameters f Q).
 pose (seal:=ArithmeticSelectedCodomainLeaves.sort_value J P1 Q1 (ArithmeticParallelPassObservation.ren f q)(rn f v)
   (rn f n)(rn f D)(rn f A)(rn f C)(rn f x)(rn f c)sc(rn f K)(rn f r)(rn f z)
   (and_left _ _ _ rr) ltac:(field rr) ltac:(field rr) ltac:(moved move frame ArithmeticParallelPassObservation.frame_rename)
   ltac:(field rr) ltac:(eapply transitive;[apply (height_monotone 256 384);lia|field rr])
   ltac:(eapply transitive;[apply (height_monotone 256 384);lia|field rr]) hc0
   ltac:(moved move tx ArithmeticTypedEnvironmentSyntax.typing_rename) eq ltac:(moved move cod ArithmeticTypedSourceParallelContractum.next_rename)).
 pose (same:=transitivity _ _ _ _ eq (symmetry _ _ _ (and_left _ _ _ seal))).
 pose proof (move _ ret) as formed0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in formed0.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ formed0)];eqs|
 apply and_intro;[exact (and_right _ _ _ formed0)|exact (and_right _ _ _ seal)]].
Qed.

Local Abbreviation at0:=ArithmeticSourceLocations.at_model. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target. Local Abbreviation subject:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation beta_obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation app_obs:=ArithmeticSourceApplicationObservations.observations.

Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z l h0
 (o:beta_obs G e a b c r d i k w p wa wc wt wx v q j h u z) (shape:derives G (Eq (wt 7) (prod0 l h0))):
 derives G (ArithmeticSourceTypedEndpoint.typed (at0 b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o) as [mp mq iq sw nw bs bn nn dd].
 pose (arg:=ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 destruct o as [[tr oo bg rr da dc dt dx] guard dig fr0 su co].
 pose (class0:=ArithmeticTypedSourceBetaFrame.at_sort G (at0 w)(Succ (p 2))(xt (p 3)(wa 7))(p 7)(p 13) wc mp dc).
 pose (body0:=ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mp dt class0).
 eapply (reenter G (at0 w)(at0 b)(shared v q) v (p 2)(p 3)(wa 7)(wx 7)(wt 7)(wc 7)(p 13) l h0 j h (p 12) u z).
 - unfold resources;repeat first [assumption|apply and_intro|solve [eapply transitive;[apply (height_monotone 384 1100);lia|assumption]]].
 - exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr0).
 - exact (and_left _ _ _ (and_left _ _ _ arg)).
 - eapply ArithmeticTypedSourceImages.normal_value;exact body0.
 - eapply ArithmeticTypedSourceImages.typed;exact body0.
 - eapply ArithmeticTypedSourceImages.typed;exact class0.
 - exact shape.
 - exact (and_right _ _ _ su).
 - exact (and_right _ _ _ co).
Qed.

Theorem application G b e mid stop r d h C p w s mode v q j k u z l h0
 (o:app_obs G b e mid stop r d h C p w s mode v q j k u z) (shape:derives G (Eq (subject mode w)(prod0 l h0))):
 derives G (target mode (at0 stop) p w u z).
Proof.
 pose (paid:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 pose (arg:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 pose (rows:=ArithmeticFusedOuterSourceRules.application_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 pose (tx:=and_left _ _ _ (and_left _ _ _ arg)).
 assert (bound:derives G (Le (normal_bound (at0 mid)) v)) by field paid.
 assert (rs:derives G (resources (at0 mid)(at0 stop) v (p 0)(p 1))).
 { unfold resources;repeat first [field paid|apply and_intro].
   all:eapply transitive;[|exact bound].
   - exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [p 0;p 1;w 2;w 10] 0 tx).
   - exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [p 0;p 1;w 2;w 10] 1 tx). }
 destruct o as [src data digit fr0 su co]. pose (mf:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr0).
 destruct mode as [kind|].
 - eapply (endpoint G (at0 mid)(at0 stop)(shared v q) v (p 0)(p 1)(w 10)(w 2)(w 11)(srt (w 16)) l h0 k (w 15) z);
   [exact rs|exact mf|exact (context _ _ _ _ _ _ _ _ rs tx)|field (and_left _ _ _ rows)|field (and_left _ _ _ rows)|exact shape|exact (and_right _ _ _ co)].
 - eapply (reenter G (at0 mid)(at0 stop)(shared v q) v (p 0)(p 1)(w 10)(w 2)(w 1)(w 11)(w 16) l h0 j k (w 15) u z);
   [exact rs|exact mf|exact tx|field rows|field rows|field (and_left _ _ _ rows)|exact shape|exact (and_right _ _ _ su)|exact (and_right _ _ _ co)].
Qed.
Definition literal t:=ArithmeticBoundedQuantifierBlocks.exists_block 2 t (Eq (ArithmeticClauseFormula.up 2 t)(prod0 (Var 1)(Var 0))).
Lemma literal_intro G t a b (shape:derives G (Eq t (prod0 a b))):derives G (literal t).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 2 t _ (fun i=>match i with 0=>b|_=>a end)).
 - intros [|[|i]] hi;try lia. all:eapply right_equality;[apply symmetry;exact shape|].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
     apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
     apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - cbn [subst_formula];rewrite ArithmeticLocalAssignments.assign_up;exact shape.
Qed.

Lemma when_literal G t Z
 (use:forall J f a b,ArithmeticSourceModelWitnesses.extends G J f->derives J (Eq (rn f t)(prod0 a b))->derives J (rename_formula f Z)):
 derives G (Imp (literal t) Z).
Proof.
 apply imp_intro;eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 t);[|apply here].
 match goal with |-derives (?x::?l) _=>eapply (use (x::l) (fun i=>2+i) (Var 1)(Var 0));[|apply here] end.
 intros Y hyp;apply (ArithmeticSourceModelWitnesses.under_block 2 (literal t::G) t);apply under;exact hyp.
Qed.

Theorem beta_when G e a b c r d i k w p wa wc wt wx v q j h u z
 (o:beta_obs G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G (Imp (literal (wt 7)) (ArithmeticSourceTypedEndpoint.typed (at0 b)(p 2)(p 3) u z (p 13))).
Proof.
 apply when_literal;intros J f l h0 move shape;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticSourceLocations.at_model_rename.
 exact (beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l h0
   (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ move o) shape).
Qed.

Theorem application_when G b e mid stop r d h C p w s mode v q j k u z
 (o:app_obs G b e mid stop r d h C p w s mode v q j k u z):
 derives G (Imp (literal (subject mode w)) (target mode (at0 stop) p w u z)).
Proof.
 apply when_literal;intros J f l h0 move shape;rewrite ArithmeticSourceApplicationObservations.target_ren,ArithmeticSourceLocations.at_model_rename.
 rewrite ArithmeticSourceApplicationSelection.sub_ren in shape.
 eapply application;[exact (ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ move o)|exact shape].
Qed.
End ArithmeticFusedSourceLiteralProduct.
Print Assumptions ArithmeticFusedSourceLiteralProduct.retype.
Print Assumptions ArithmeticFusedSourceLiteralProduct.endpoint.
Print Assumptions ArithmeticFusedSourceLiteralProduct.beta.
Print Assumptions ArithmeticFusedSourceLiteralProduct.application.
