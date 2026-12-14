(** Compare the components of the product exposed at the physical return.
    Each side supplies its own ordinary ReadN script. The residual read
    retains the old normal term and the codomain context follows its domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping ArithmeticRankedLookupInterfaces
 ArithmeticWorkerBodyLabelledLambda ArithmeticGreedyClassifierGrades ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder
 ArithmeticDevelopedReadbackSupply ArithmeticDevelopedReadbackAgreement ArithmeticBinaryConstructors ArithmeticFusedHigherCalleeHistory
 ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticGuardedHeadStorePath ArithmeticCapturedLowerEntry
 ArithmeticCallCongruence ArithmeticNaturalInjectivity ArithmeticArgumentPruning ArithmeticTypedSourceTransfer ArithmeticMaximumFunctionality
 ArithmeticFusedMarkedCalleeHistory ArithmeticFusedSymbolicFiringProduct ArithmeticFusedHigherFiringInterface ArithmeticParallelPassBounds.
Module ArithmeticFusedMarkedCalleeGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation opt:=ArithmeticSuperdevelopmentBinder.observed. Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation left:=ArithmeticFusedSymbolicResidualProduct.left. Local Abbreviation right:=ArithmeticFusedSymbolicResidualProduct.right.
Local Abbreviation cost:=ArithmeticFusedSymbolicResidualProduct.actual_count. Local Abbreviation parts:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q) (Succ (syntax_bound Q)) op xs).

Theorem optional G P Q W R V H n x y d e a b (mp:derives G (conditions P)) (mq:derives G (conditions Q))
 (mr:derives G (model W R (Succ W))) (ms:derives G (graph V R (Succ W) H)) (edge:derives G (opt V H n x y))
 (src:derives G (read P n x d a)) (dst:derives G (read Q n y e b)): derives G (Eq a b).
Proof.
 eapply (ArithmeticDevelopedReadbackSupply.forward G P true n x d a y V W R H _ mp src mr ms edge).
 intros J f M c m mm incl size residual.
 exact (ArithmeticDevelopedReadbackAgreement.agree J M (rename_parameters f Q) true (rn f n) (rn f y) c (rn f e)
    (rn f a) (rn f b) mm ltac:(lift m mq conditions_rename) residual ltac:(lift m dst ArithmeticTypedSourcePackets.read_rename)).
Qed.

Definition reference P n D left0 right0 dl dr a b ca i cb j :=
 And (read P n left0 dl a) (And (read P (Succ n) right0 dr b) (grades P n D a b ca i cb j)).
Lemma reference_ren P n D x y dl dr a b ca i cb j f : rename_formula f (reference P n D x y dl dr a b ca i cb j) =
 reference (rename_parameters f P) (rn f n) (rn f D) (rn f x) (rn f y) (rn f dl) (rn f dr)
  (rn f a) (rn f b) (rn f ca) (rn f i) (rn f cb) (rn f j).
Proof. unfold reference;cbn [rename_formula];rewrite !ArithmeticTypedSourcePackets.read_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.

Theorem components G P Q W R V H n D x y u v dl dr a b ca i cb j el er c e sa k sb l total
 (mp:derives G (conditions P)) (mq:derives G (conditions Q)) (mr:derives G (model W R (Succ W)))
 (ms:derives G (graph V R (Succ W) H)) (ea:derives G (opt V H n x u)) (eb:derives G (opt V H (Succ n) y v))
 (src:derives G (reference P n D x y dl dr a b ca i cb j))
 (dst:derives G (parts Q n D total u v c e el er sa k sb l)):
 derives G (And (Eq a c) (And (Eq b e) (And (Eq i k) (Eq j l)))).
Proof.
 pose (ax:=optional G P Q W R V H n x u dl el a c mp mq mr ms ea (and_left _ _ _ src) (and_left _ _ _ dst)).
 pose (by0:=optional G P Q W R V H (Succ n) y v dr er b e mp mq mr ms eb
    (and_left _ _ _ (and_right _ _ _ src)) (and_left _ _ _ (and_right _ _ _ dst))).
 pose (old:=and_right _ _ _ (and_right _ _ _ src)). pose (after:=and_right _ _ _ (and_right _ _ _ dst)).
 assert (dom:derives G (sorted Q n D c sa k)) by (apply and_intro;field after).
 assert (cod:derives G (sorted Q (Succ n) (xt D a) e sb l)).
 { apply and_intro;[|field after].
   pose (ctx:=ArithmeticBinaryConstructors.binary_equal G GExtend D c D a (eq_reflexivity G D) (symmetry _ _ _ ax)).
   eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _
      (and_right _ _ _ (and_right _ _ _ after))))))];repeat first [split|exact ctx|apply eq_reflexivity|exact tt]. }
 apply and_intro;[exact ax|apply and_intro;[exact by0|apply and_intro]].
 - exact (ArithmeticGreedyClassifierGrades.agree _ _ _ _ _ _ _ _ _ _ _ mp mq ax (and_left _ _ _ old) dom).
 - exact (ArithmeticGreedyClassifierGrades.agree _ _ _ _ _ _ _ _ _ _ _ mp mq by0 (and_right _ _ _ old) cod).
Qed.

Theorem at_row G P Q s t x h y j old new A B depth dl dr a b ca i cb k Z
 (mp:derives G (conditions P)) (mq:derives G (conditions Q)) (call:derives G (row Q s t x h y j))
 (ad:advanced G (s 0) (s 4) (s 2) old new) (site:exposed G (s 0) old new A B depth)
 (src:derives G (reference P (s 0) (s 1) (left _ _ _ _ _ _ _ site) (right _ _ _ _ _ _ _ site) dl dr a b ca i cb k))
 (go:forall J f M price el er c e sa u sb v,mv G J f -> derives J (conditions M) ->
   derives J (Le (Add (rn f (cost _ _ _ _ _ _ _ site)) price) (rn f j)) ->
   derives J (Eq (rn f (s 6)) (pi c e)) ->
   derives J (And (Eq (rn f a) c) (And (Eq (rn f b) e) (And (Eq (rn f i) u) (Eq (rn f k) v)))) ->
   derives J (parts M (rn f (s 0)) (rn f (s 1)) (rn f (s 10))
     (rn f (ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))
     (rn f (ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site)) c e el er sa u sb v) ->
   derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct site as [W0 N0 C S0 R0 T0 H0 E0 chain left0 right0 i0 j0 length fee head ds cs l' r' count path budget ea eb].
 destruct path as [W R V H N T C1 E mr ms mn mh bound step residual].
 eapply (ArithmeticFusedHigherCalleeHistory.at_row G Q s t x h y j old new A B depth _ mq call ad
   (ArithmeticFusedSymbolicResidualProduct.Exposed _ _ _ _ _ _ _ W0 N0 C S0 R0 T0 H0 E0 chain
    left0 right0 i0 j0 length fee head ds cs l' r' count
    (ArithmeticGuardedHeadStorePath.Path _ _ _ _ _ _ _ W R V H N T C1 E mr ms mn mh bound step residual)
    budget ea eb)).
 intros J f M price el er c e sa u sb v m mm pay script shape dst.
 eapply (go J f M price el er c e sa u sb v m mm pay shape);[|exact dst].
 eapply (components J (rename_parameters f P) M (rn f W) (rn f R) (rn f V) (rn f H)
  (rn f (s 0)) (rn f (s 1)) (rn f left0) (rn f right0) (rn f l') (rn f r') (rn f dl) (rn f dr)
  (rn f a) (rn f b) (rn f ca) (rn f i) (rn f cb) (rn f k) el er c e sa u sb v (rn f (s 10)));
  [lift m mp conditions_rename|exact mm|lift m mr model_rename|lift m ms ArithmeticSuperdevelopment.model_rename|
  lift m ea ArithmeticSuperdevelopmentBinder.observed_rename|lift m eb ArithmeticSuperdevelopmentBinder.observed_rename|
  lift m src reference_ren|exact dst].
Qed.
Lemma code G P Q a i b j (mp:derives G (conditions P)) (mq:derives G (conditions Q))
 (one:derives G (raw P Natural [a;i])) (two:derives G (raw Q Natural [b;j])) (equal:derives G (Eq i j)):
 derives G (Eq a b).
Proof.
 eapply (ArithmeticDevelopedReadbackAgreement.together G P Q Zero _ mp mq).
 intros J f M m mm ip iq _.
 pose (x:=ArithmeticTypedSourceTransfer.numeric J _ M Natural [rn f a;rn f i] ip ltac:(lift m one fact_rename)).
 pose (y:=ArithmeticTypedSourceTransfer.numeric J _ M Natural [rn f b;rn f j] iq ltac:(lift m two fact_rename)).
 eapply (ArithmeticNaturalInjectivity.natural_injective J _ _ (rn f a) (rn f i) (rn f b) (original_model _ _ mm) x).
 eapply ArithmeticFactTransport.transport;[|exact y];repeat first [split|apply eq_reflexivity|apply symmetry;exact (m _ equal)|exact tt].
Qed.

Lemma identify_sort G P Q n D n' D' a c ca i sa k (mp:derives G (conditions P)) (mq:derives G (conditions Q))
 (old:derives G (sorted P n D a ca i)) (new:derives G (sorted Q n' D' c sa k)) (price:derives G (Eq i k)):
 derives G (sorted Q n' D' c ca i).
Proof.
 pose (eq0:=code G P Q ca i sa k mp mq (and_right _ _ _ old) (and_right _ _ _ new) price).
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ new)];repeat first [split|apply eq_reflexivity|exact tt|
   unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry;exact eq0]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ new)];repeat first [split|apply eq_reflexivity|exact tt|
   apply symmetry;exact eq0|apply symmetry;exact price].
Qed.

(** The returned names have both original literal sort codes in the
    checker's own extended context. *)
Theorem formation G P Q s t x h y j old new A B depth dl dr a b ca i cb k Z
 (mp:derives G (conditions P)) (mq:derives G (conditions Q)) (call:derives G (row Q s t x h y j))
 (ad:advanced G (s 0) (s 4) (s 2) old new) (site:exposed G (s 0) old new A B depth)
 (src:derives G (reference P (s 0) (s 1) (left _ _ _ _ _ _ _ site) (right _ _ _ _ _ _ _ site) dl dr a b ca i cb k))
 (go:forall J f M c e, mv G J f -> derives J (conditions M) ->
   derives J (Eq (rn f (s 6)) (pi c e)) ->
   derives J (grades M (rn f (s 0)) (rn f (s 1)) c e (rn f ca) (rn f i) (rn f cb) (rn f k)) ->
   derives J (raw M Maximum [Succ (rn f i);rn f k;rn f (s 10)]) ->
   derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (at_row G P Q s t x h y j old new A B depth dl dr a b ca i cb k Z mp mq call ad site src).
 intros J f M price el er c e sa u sb v m mm pay shape matches observed.
 pose proof (m _ src) as reference0; rewrite reference_ren in reference0.
 pose (formed:=and_right _ _ _ (and_right _ _ _ reference0)).
 pose (after:=and_right _ _ _ (and_right _ _ _ observed)).
 pose (range:=and_right _ _ _ (and_right _ _ _ matches)).
 pose (P1:=rename_parameters f P). pose (mp1:=ltac:(lift m mp conditions_rename):derives J (conditions P1)).
 eapply (go J f M c e m mm shape).
 - apply and_intro.
   + eapply (identify_sort J P1 M _ _ _ _ _ c _ _ sa u mp1 mm (and_left _ _ _ formed));
       [apply and_intro;field after|exact (and_left _ _ _ range)].
   + eapply (identify_sort J P1 M _ _ _ _ _ e _ _ sb v mp1 mm (and_right _ _ _ formed));
       [apply and_intro;field after|exact (and_right _ _ _ range)].
 - eapply (ArithmeticFactTransport.transport J _ _ Maximum [Succ u;v;rn f (s 10)]);
   [|field after];repeat first [split|apply eq_reflexivity|exact tt|apply successor,symmetry;exact (and_left _ _ _ range)|
       apply symmetry;exact (and_right _ _ _ range)].
Qed.
Local Abbreviation move_site:=ArithmeticFusedHigherFiringInterface.exposed_up.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.

Definition return_to G (s:nat->term) ca i cb k Z := forall J f M c e, mv G J f -> derives J (conditions M) ->
 derives J (Eq (rn f (s 6)) (pi c e)) ->
 derives J (grades M (rn f (s 0)) (rn f (s 1)) c e (rn f ca) (rn f i) (rn f cb) (rn f k)) ->
 derives J (raw M Maximum [Succ (rn f i);rn f k;rn f (s 10)]) -> derives J (rename_formula f Z).

Lemma reference_up G P n D old new A B depth dl dr a b ca i cb k
 (site:exposed G n old new A B depth) J f (m:mv G J f)
 (src:derives G (reference P n D (left _ _ _ _ _ _ _ site) (right _ _ _ _ _ _ _ site) dl dr a b ca i cb k)):
 let site1:=move_site G n old new A B depth J f m site in
 derives J (reference (rename_parameters f P) (rn f n) (rn f D)
   (left _ _ _ _ _ _ _ site1) (right _ _ _ _ _ _ _ site1) (rn f dl) (rn f dr)
   (rn f a) (rn f b) (rn f ca) (rn f i) (rn f cb) (rn f k)).
Proof.
 destruct site as [W N H S R T O E ch l r u v w paid head sd sc l1 r1 cnt path room ea eb].
 destruct path. lift m src reference_ren.
Qed.

Theorem from_history G P s t old new A B depth dl dr a b ca i cb k Z
 (mp:derives G (conditions P)) (ad:advanced G (s 0) (s 4) (s 2) old new) (site:exposed G (s 0) old new A B depth)
 (src:derives G (reference P (s 0) (s 1) (left _ _ _ _ _ _ _ site) (right _ _ _ _ _ _ _ site) dl dr a b ca i cb k))
 (go:return_to G s ca i cb k Z):ArithmeticFusedMarkedCalleeHistory.answer G s t Z.
Proof.
 intros J f Q x h y j m mq call typed0.
 pose (ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad).
 pose (site1:=move_site _ _ _ _ _ _ _ _ _ m site).
 eapply (formation J (rename_parameters f P) Q (act f s) (rn f t) x h y j (rn f old) (rn f new) (rn f A)
   (rn f B) (rn f depth) (rn f dl) (rn f dr) (rn f a) (rn f b) (rn f ca) (rn f i) (rn f cb) (rn f k)
   _ ltac:(lift m mp conditions_rename) mq call ad1 site1).
 - exact (reference_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ _ m src).
 - intros K g M c e more mm shape classified bound; rewrite ArithmeticDomainSyntax.rename_formula_comp.
   unfold act in shape,classified,bound; repeat rewrite rename_term_comp in shape;
     repeat rewrite rename_term_comp in classified; repeat rewrite rename_term_comp in bound.
   exact (go K _ M c e (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more) mm shape classified bound).
Qed.
End ArithmeticFusedMarkedCalleeGrades.
Print Assumptions ArithmeticFusedMarkedCalleeGrades.components.
Print Assumptions ArithmeticFusedMarkedCalleeGrades.at_row.
Print Assumptions ArithmeticFusedMarkedCalleeGrades.formation.
Print Assumptions ArithmeticFusedMarkedCalleeGrades.from_history.
