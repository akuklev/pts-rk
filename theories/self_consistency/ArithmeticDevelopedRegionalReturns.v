(** Construct a price region from the physical history of a single marked
    occurrence. The only comparisons are at lambda outputs of observed
    passes. A neutral output and every binder shift extend the same path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedSelectedOrigins ArithmeticOccurrenceCopyDescent ArithmeticUniformContractumSupply
 ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticRelativeArgumentPruning ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticFactTransport ArithmeticOffsetShiftProgram ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver
 ArithmeticDevelopedNormalHistory ArithmeticSelectedLambdaComparison ArithmeticDevelopedFiringOrigin ArithmeticLiftedPassRows ArithmeticDevelopedOffsetContractum ArithmeticRankedRedexCases ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedLambdaFlow ArithmeticFusedOccurrenceCopyRigid ArithmeticDevelopedRigidReturn
 ArithmeticTreeCodes ArithmeticWorkerBodyParallelProgram ArithmeticRankedRedexProgram ArithmeticLiftedPassCases ArithmeticLiftedPassProgram ArithmeticLiftedPassStorage EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticRankedOccurrenceInduction
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopySpineImage ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedPathClosure
 ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant ArithmeticDevelopedPriceRegion
 ArithmeticLiftedPassInvariant ArithmeticDevelopedObservedNode
 ArithmeticDevelopedRegionalFiring ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedFilteredDeadline
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRegionalReturns.
Import ListNotations StructuralCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true). Local Abbreviation edge:=ArithmeticDevelopedQueryPath.pass.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Abbreviation limits:=ArithmeticDevelopedPathInvariant.bounds.
Local Definition lambda_plan:ArithmeticRelativeArgumentPruning.plan Shift 3 TLam ArithmeticOffsetShiftProgram.program [ArithmeticOffsetShiftProgram.node_rule LamNode].
Proof. do 4(eapply ArithmeticRelativeArgumentPruning.discard;[reflexivity|reflexivity|cbn;lia|]);apply ArithmeticRelativeArgumentPruning.keep;eapply ArithmeticRelativeArgumentPruning.discard;[reflexivity|reflexivity|cbn;lia|apply ArithmeticRelativeArgumentPruning.done]. Defined.
Local Lemma lambda_input G W R U k d t A B (M:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)U(Succ W)))
 (H:derives G(ArithmeticOffsetShiftProgram.fact U(Succ W)k d t(binary TLam A B))):derives G(head t).
Proof.
 pose(rule:=ArithmeticOffsetShiftProgram.node_rule LamNode). pose(args:=[k;d;t;binary TLam A B]).
 assert(view:derives G(ArithmeticRelativeHornActions.program_at [rule] W R(Succ W)U(Succ W)(invoke Shift args))).
 {eapply ArithmeticRelativeArgumentPruning.prune;[apply lambda_plan|reflexivity|eapply ArithmeticRelativeHornCases.member_instance;[exact M|exact(and_left _ _ _ H)|exact(and_right _ _ _ H)]]. }
 eapply ArithmeticRelativeHornCases.run;[|exact view];split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry.
 exact(ArithmeticRelativeHornArguments.argument _ rule R(Succ W)U(Succ W)Shift[Var 0;Var 1;binary TLam (Var 2)(Var 3);binary TLam (Var 4)(Var 5)]args 2 eq_refl(here _ _)).
Qed.
Local Lemma offset_lambda G p k d t u (op:derives G(ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k d t u))(h:derives G(head u)):derives G(head t).
Proof.
 eapply(ArithmeticDevelopedLambdaFlow.open_head G u _ h);intros J f A B m eq;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply(ArithmeticDevelopedNormalSupply.fresh J(ren f p));intros K j R Z Y U T v b;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(m _ op)as old;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in old.
 pose(got:=ArithmeticFusedOccurrenceCopyOffsetEdge.read K(ren j(ren f p)) _ _ _ _ Y U
 (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ b)
 (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)
 ltac:(lift v old ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren)).
 pose proof(v _ eq)as out;cbn[rename_formula]in out;rewrite ArithmeticBinaryConstructors.binary_rename in out.
 eapply(lambda_input _ _ Y U (rn j(rn f k))(rn j(rn f d)) _ (rn j A)(rn j B)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)).
 eapply ArithmeticFactTransport.transport;[|exact got];repeat first[split|exact tt|apply eq_reflexivity|exact out].
Qed.
(** Restricting the unpaid set to non-lambdas discharges a price at its
    first lambda output. The unrestricted instance retains the public
    constructor for arbitrary starting terms. *)
Local Definition pending (first:bool)t:=if first then Not(head t) else Eq Zero Zero.
Local Lemma pending_ren first t f:rename_formula f(pending first t)=pending first(rn f t).
Proof. destruct first;cbn[pending Not rename_formula];[rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren|];reflexivity. Qed.
Local Lemma pending_sub first t f:subst_formula f(pending first t)=pending first(subst_term f t).
Proof. destruct first;cbn[pending Not subst_formula];[rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub|];reflexivity. Qed.
Local Definition reachable first:=ArithmeticRankedOccurrenceInduction.Motive
 (fun p _ n t l start _=>And(path p start(code n t l))(pending first t))
 (fun p _ n t l x _=>ltac:(apply bounded_and;[apply ArithmeticDevelopedQueryPath.path_bounded|
    destruct first;cbn[pending Not];repeat first[apply bounded_imp|apply bounded_bot|apply bounded_eq|apply ArithmeticBoundedQuantifierBlocks.exists_bounded]]))
 (fun p q _ n t l x _ eq=>ltac:(cbv beta;rewrite(ArithmeticDevelopedQueryPath.path_ext p q _ _ eq);reflexivity))
 (fun p d n t l x y f=>ltac:(cbn[rename_formula];rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren,pending_ren;reflexivity))
 (fun p d n t l x y f=>ltac:(cbn[subst_formula];rewrite ArithmeticDevelopedQueryPath.path_sub,ArithmeticFusedOccurrenceCopyTree.key_sub,pending_sub;reflexivity)).

Definition comparisons G p x i j:=forall J f s, mv G J f->room J(ren f p)s->
 derives J(path(ren f p)(rn f x)(code(s 0)(s 1)(s 2)))->derives J(edge(ren f p)s)->
 derives J(Imp(head(s 4))(rd(pars(ren f p))(s 0)(s 4)(s 5)(rn f i)(rn f j))).

Local Definition at_pending first G p x i j:=forall J f s,mv G J f->room J(ren f p)s->
 derives J(path(ren f p)(rn f x)(code(s 0)(s 1)(s 2)))->derives J(edge(ren f p)s)->
 derives J(pending first(s 1))->derives J(Imp(head(s 4))(rd(pars(ren f p))(s 0)(s 4)(s 5)(rn f i)(rn f j))).

Local Lemma later first G J f p x i j (move0:mv G J f)(read:at_pending first G p x i j):
 at_pending first J(ren f p)(rn f x)(rn f i)(rn f j).
Proof.
 intros K g s move1 rs path0 step0 wait;pose(h:=fun a=>g(f a)).
 assert(eq:forall k,ren g(ren f p)k=ren h p k)by(intro k;apply rename_term_comp).
 assert(rk:rank(ren g(ren f p))=rank(ren h p))by(unfold rank;repeat rewrite eq;reflexivity).
 rewrite rename_term_comp,(ArithmeticDevelopedQueryPath.path_ext _ _ _ _ eq)in path0.
 unfold edge in step0;rewrite(ArithmeticLiftedPassInvariant.graph_ext _ _ _ _ _ _ _ eq),
   (ArithmeticDevelopedObservedNode.now_ext _ _ _ _ _ eq)in step0.
 rewrite !rename_term_comp,(ArithmeticFusedOccurrenceCopyInterface.reading_ext _ (pars(ren h p))).
 - exact(read K h s(ArithmeticSourceStageSelection.compose _ _ _ _ _ move0 move1)
     ltac:(intros k b;rewrite <-rk;exact(rs k b))path0 step0 wait).
 - intros [|[|[|k]]];unfold pars;first[exact rk|apply eq|f_equal;apply eq].
Qed.

Local Lemma reachable_laws first G Q p x T i j (read:at_pending first G p x i j)
 (table:derives G(ArithmeticFusedOccurrenceCopySpineImage.book (reachable first) p x Zero T)):
 derives G(ArithmeticDevelopedPriceRegion.laws Q p T i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose(f:=fun k=>7+k);pose(P:=ren f p).
 match goal with |-derives (?inside::?prior) _=>pose(J:=inside::prior);
   assert(m:mv G J f)by(intros A a;apply under,ArithmeticBoundedQuantifierBlocks.push;exact a);
   pose(incoming:=here prior inside)end.
 pose proof(m _ table)as book;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in book.
 assert(rs:room J P Var)by(intros k b;unfold P;rewrite <-ArithmeticUniformStampObservers.rank_ren;
   apply under,ArithmeticClauseAssignments.variable_bound;exact b).
 pose(initial:=ArithmeticFusedOccurrenceCopySpineImage.read J (reachable first) P(rn f x)Zero(rn f T)
   (Var 0)(Var 1)(Var 2)book(rs 0 ltac:(lia))(rs 1 ltac:(lia))(rs 2 ltac:(lia))incoming).
 pose(start:=and_left _ _ _ initial);pose(wait:=and_right _ _ _ initial).
 apply and_intro;apply imp_intro.
 - eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (reachable first) P(rn f x)Zero(rn f T));
   [apply under;exact book|apply under;apply rs;lia|apply under;apply rs;lia|apply under;apply rs;lia|].
   apply and_intro.
   + eapply ArithmeticFusedPathClosure.compose;[apply under;exact start|].
     exact(ArithmeticDevelopedQueryPath.one _ P Var true ltac:(intros k b;apply under;exact(rs k b))(here _ _)).
   + destruct first;[|apply eq_reflexivity]. apply imp_intro;eapply imp_elim;[do 2 apply under;exact wait|].
     eapply offset_lambda;[apply under;eapply and_left;do 2 eapply and_right;apply here|apply here].
 - match goal with |-derives (?edge0::?K) _=>pose(H:=edge0::K);
   assert(m1:mv G H f)by(intros A a;apply under;exact(m A a));
   assert(fit:room H P Var)by(intros k b;apply under;exact(rs k b));
   pose(view:=read H f Var m1 fit(under _ edge0 _ start)(here _ edge0)(under _ edge0 _ wait))end.
   eapply or_elim;[apply classical with(A:=head(Var 4))| |].
   + apply or_left,ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda.
     eapply imp_elim;[apply under;exact view|apply here].
   + apply or_right,and_intro;[apply here|].
     eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (reachable first) P(rn f x)Zero(rn f T));
      [do 2 apply under;exact book|do 2 apply under;apply rs;lia|do 2 apply under;apply rs;lia|
       do 2 apply under;apply rs;lia|].
     apply and_intro;[|destruct first;[apply here|apply eq_reflexivity]].
     eapply ArithmeticFusedPathClosure.compose;[do 2 apply under;exact start|].
     eapply(ArithmeticDevelopedQueryPath.one _ P Var false);[intros k b;do 2 apply under;exact(rs k b)|apply under,here].
Qed.

Local Lemma construct first G Q p n t l i j (fit:limits G p n t l)(wait:derives G(pending first t))(read:at_pending first G p(code n t l)i j):
 derives G(ArithmeticDevelopedPriceRegion.safe Q p(code n t l)i j).
Proof.
 destruct fit as [[bn bt] bl].
 eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G (reachable first) p(code n t l)Zero);
   intros J f T move0 bound table;rewrite ArithmeticDevelopedPriceRegion.safe_ren.
 eapply ArithmeticDevelopedPriceRegion.pack;[exact bound|exact(reachable_laws first _ Q _ _ _ _ _ (later first _ _ _ _ _ _ _ move0 read)table)|].
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in table.
 eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (reachable first));[exact table|
   rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move0 _ bn)|
   rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move0 _ bt)|
   rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move0 _ bl)|].
 apply and_intro;[|lift move0 wait pending_ren].
 apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;
   rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(move0 _ bn)|exact(move0 _ bt)|exact(move0 _ bl)].
Qed.
Theorem from_returns G Q p n t l i j (fit:limits G p n t l)(read:comparisons G p(code n t l)i j):
 derives G(ArithmeticDevelopedPriceRegion.safe Q p(code n t l)i j).
Proof. eapply(construct false);[exact fit|apply eq_reflexivity|intros J f s m rs walk op _;exact(read J f s m rs walk op)]. Qed.

Definition first_returns G p x i j:=forall J f s,mv G J f->room J(ren f p)s->
 derives J(path(ren f p)(rn f x)(code(s 0)(s 1)(s 2)))->derives J(edge(ren f p)s)->
 derives J(Not(head(s 1)))->derives J(Imp(head(s 4))(rd(pars(ren f p))(s 0)(s 4)(s 5)(rn f i)(rn f j))).
(** Invert the particular pass that opens the first lambda. Only a beta
    can change its root in this way. The surviving case exposes both
    child transitions, the raw substitution and the stamp copy. *)
Definition on_beta G p s X:=forall J f v, mv G J f->
 (forall i,i<ArithmeticLiftedPassProgram.arity ArithmeticLiftedPassProgram.Beta ->
   derives J(Le(v i)(rn f(ArithmeticLiftedPassStorage.fields p 0))))->
 derives J(Eq(v 0)(rn f(s 0)))->
 derives J(Eq(binary TApp(v 1)(v 2))(rn f(s 1)))->
 derives J(Eq(ArithmeticRankedRedexProgram.app_stamp(v 5)(v 3)(v 4))(rn f(s 2)))->
 derives J(Eq(v 12)(rn f(s 4)))->derives J(Eq(v 13)(rn f(s 5)))->
 derives J(ArithmeticLiftedPassCases.observations(ren f(ArithmeticLiftedPassStorage.fields p))ArithmeticLiftedPassProgram.Beta v)->
 derives J(rename_formula f X).

Theorem first_beta G p q s X (ready:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(edge p s))
 (neutral:derives G(Not(head(s 1))))(yes:derives G(head(s 4)))(go:on_beta G p s X):derives G X.
Proof.
 eapply(ArithmeticLiftedPassCases.invert_bounded G(ArithmeticLiftedPassStorage.fields p)(s 0)(s 1)(s 2)(s 4)(s 5)X);
 [do 3 eapply and_right;exact ready|eapply and_left;exact op|].
 intros J f more kind v bounds lev et el eu ea data.
 pose proof(more _ yes)as lambda;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in lambda.
 pose proof(more _ neutral)as flat;unfold Not in flat;cbn[rename_formula]in flat;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in flat.
 destruct kind as [leaf|[]|w|].
 - apply false_elim;eapply imp_elim;[exact flat|].
   eapply ArithmeticFusedOccurrenceCopyRigid.change;[eapply transitivity;[apply symmetry;exact eu|exact et]|exact lambda].
 - apply false_elim;eapply imp_elim;[exact flat|].
   eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
 - apply false_elim;eapply imp_elim;[|exact lambda].
   eapply(ArithmeticDevelopedRigidReturn.not_lambda J TPi(ArithmeticTreeCodes.pair_term(v 7)(v 8)));[discriminate|apply symmetry;exact eu].
 - apply false_elim;eapply imp_elim;[|exact lambda].
   eapply(ArithmeticDevelopedRigidReturn.not_lambda J TApp(ArithmeticTreeCodes.pair_term(ArithmeticWorkerBodyParallelProgram.rigid w(v 7)(v 11))(v 8)));[discriminate|apply symmetry;exact eu].
 - exact(go J f v more bounds lev et el eu ea data).
Qed.
Theorem at_first_lambda G p n t l i j (fit:limits G p n t l)(neutral:derives G(Not(head t)))
 (read:first_returns G p(code n t l)i j):derives G(ArithmeticDevelopedRegionalFiring.payment p n t l i j).
Proof.
 apply ArithmeticDevelopedRegionalFiring.from_region;[exact fit|].
 apply ArithmeticDevelopedPriceRegion.offer;[exact fit|exact neutral|].
 exact(construct true G _ p n t l i j fit neutral read).
Qed.
(** A signed zero-cap source settles every pair at any later non-lambda
    vertex on its mixed history. A sweep from that history cannot be the
    first beta returning a lambda. *)
Theorem after_normal_at G p q W source_depth d t l g h n u a i j (md:derives G(ArithmeticUniformStampObservers.models p))
 (ready:derives G(ArithmeticLiftedPassStorage.ready p q))(ck:derives G(ArithmeticRankedRedexCases.model_at W))
 (signed:derives G(ArithmeticRankedRedexCases.entry W Zero source_depth t l g h))
 (src:limits G p d t l)(dst:limits G p n u a)(history:derives G(path p(code d t l)(code n u a)))
 (neutral:derives G(Not(head u))):derives G(ArithmeticDevelopedRegionalFiring.payment p n u a i j).
Proof.
 apply at_first_lambda;[exact dst|exact neutral|].
 intros J f s more fit next op pre;apply imp_intro,false_elim.
 pose(H:=head(s 4));pose(K:=H::J).
 assert(m:mv G K f)by(intros Z z;apply under;exact(more _ z)).
 pose proof(m _ history)as start;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in start.
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in next.
 pose(reached:=ArithmeticFusedPathClosure.compose _ _ _ _ _ _ start(under J H _ next)).
 unfold ArithmeticRankedRedexCases.model_at in ck;unfold ArithmeticRankedRedexCases.entry in signed.
 pose(fixed:=ArithmeticDevelopedNormalHistory.fixed_after K(ren f p)(ren f q)
   (rn f(W 0))(rn f(W 2))(rn f(W 3))(rn f(W 1))(rn f source_depth)(rn f d)(rn f t)(rn f l)(rn f g)(rn f h)
   (s 0)(s 1)(s 2)(s 4)(s 5)
   ltac:(lift m ck ArithmeticRankedRedexProgram.model_rename)ltac:(lift m signed ArithmeticRankedRedexProgram.fact_rename)
   ltac:(lift m md ArithmeticUniformStampObservers.models_ren)ltac:(lift m ready ArithmeticLiftedPassStorage.ready_ren)
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ m src)
   ltac:(repeat split;apply under;apply fit;lia)reached(under J H _ (and_left _ _ _ op))).
 eapply imp_elim;[apply under;exact pre|].
 exact(ArithmeticFusedOccurrenceCopyRigid.change K true _ _ (and_left _ _ _ fixed)(here J H)).
Qed.
Definition after_normal G p q W d t l g h n u a i j :=
  after_normal_at G p q W d d t l g h n u a i j.

(** A changing firing at a real indexed query must originate at a
    substitution that changed the signed raw term or its stamp. Source and
    copied depths belong to their respective checkers. *)
Theorem changed_copy G X Z P w p q n t l u a i j z
 (source:derives G(ArithmeticRankedRedexCases.model_at(ArithmeticSelectedLambdaComparison.source X)))
 (origin:derives G(ArithmeticDevelopedFiringOrigin.point X Z P w p(code n t l)i j z))
 (md:derives G(ArithmeticUniformStampObservers.models p))(ready:derives G(ArithmeticLiftedPassStorage.ready p q))
 (dst:limits G p n t l)(firing:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (before:derives G(Not(head t)))(after:derives G(head u)):
 derives G(Not(And(Eq(z 8)(z 6))(Eq(z 9)(z 7)))).
Proof.
 pose(W:=ArithmeticSelectedLambdaComparison.source X).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ origin))).
 pose(row:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose(range:=and_left _ _ _ (and_right _ _ _ origin)).
 pose(history:=and_right _ _ _ (and_right _ _ _ origin)).
 apply imp_intro.
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(same:=here J H)end.
 assert(copied:derives K(ArithmeticRankedRedexCases.entry W Zero(z 0)(z 8)(z 9)(z 16)(z 17))).
 { eapply ArithmeticFactTransport.transport;[|apply under;exact row];
   repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_left;exact same|apply symmetry;eapply and_right;exact same]. }
 assert(src:limits K p(z 4)(z 8)(z 9))by(repeat split;apply under;unfold ArithmeticDevelopedFiringOrigin.limits in range;ea_project range).
 pose(same_output:=ArithmeticDevelopedNormalHistory.fixed_after K p q(W 0)(W 2)(W 3)(W 1)
    (z 0)(z 4)(z 8)(z 9)(z 16)(z 17)n t l u a (under _ _ _ source)copied
    (under _ _ _ md)(under _ _ _ ready)src
    ltac:(destruct dst as [[N T] L];repeat split;apply under;assumption)(under _ _ _ history)(under _ _ _ firing)).
 eapply imp_elim;[apply under;exact before|].
 exact(ArithmeticFusedOccurrenceCopyRigid.change K true _ _ (and_left _ _ _ same_output)(under _ _ _ after)).
Qed.
Theorem payment G p n t l i j (fit:limits G p n t l)(neutral:derives G(Not(head t)))
 (read:comparisons G p(code n t l)i j):derives G(ArithmeticDevelopedRegionalFiring.payment p n t l i j).
Proof.
 apply ArithmeticDevelopedRegionalFiring.from_region;[exact fit|].
 apply ArithmeticDevelopedPriceRegion.offer;[exact fit|exact neutral|].
 apply from_returns;assumption.
Qed.
(** Each original root query can be issued to the two already funded
    predecessors of this very firing. The retained lambda uses its own
    body. A selected variable uses the marked result of the right child. *)
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation family:=ArithmeticDevelopedRegionalFiring.family.
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation keys:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation table:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation operands:=ArithmeticFusedOccurrenceCopyBetaEdge.origins.

Definition issues G p cb s r := forall K f i j, mv G K f ->
 derives K(Le i(rank(ren f p)))->derives K(Le j(rank(ren f p)))->
 derives K(keys(fixed seed)true(ren f p)(rn f(s 1))(rn f(app s))(rn f(label s))i j)->
 derives K(rename_formula f(@ArithmeticDevelopedRegionalFiring.needs_reply s r))->
 derives K(operands(fixed family)(ren f p)(ren f cb)(ren f s)(ren f r)i j).

Theorem reply_at_children G P p q d old s r L C a h
 (S:ArithmeticUniformSweepSite.site G(ArithmeticFusedOccurrenceCopyPolicy.observed(fixed family)P)
   p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (V:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed(fixed family)P)p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (step:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (pay:issues G p(table p s r d C)s r):
 derives G(Imp(@ArithmeticDevelopedRegionalFiring.needs_reply s r)
   (ArithmeticFusedOccurrenceCopyMotive.answers(fixed seed)p(s 1)(app s)(label s)(r 9)a)).
Proof.
 pose(site:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(agree:=ArithmeticFusedOccurrenceCopyMotive.compare G
   (ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive(fixed family))(fixed family)
   p q d old s r L site kids F).
 pose(rules:=ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r L C a h F cp).
 pose(left:=ArithmeticFusedOccurrenceCopyDeep.at_body G ArithmeticFusedSelectedOrigins.motive(fixed family)p d old s r L kids F).
 pose(right:=ArithmeticFusedOccurrenceCopyDeep.at_argument _ _ _ _ _ _ _ _ kids).
 apply imp_intro,ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j more bi bj ask.
 pose(guard:=@ArithmeticDevelopedRegionalFiring.needs_reply s r).
 assert(m:mv G K f)by(intros B pf;apply more,under;exact pf).
 pose(fr:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m F).
 pose(model:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose proof(m _ (and_left _ _ _ rules))as raw;rewrite ArithmeticOccurrenceCopyDescent.models_ren in raw.
 pose proof(m _ (and_right _ _ _ rules))as copy;rewrite ArithmeticOccurrenceCopyDescent.move_ren in copy.
 pose proof(m _ step)as result0;rewrite ArithmeticUniformSweepBeta.post_ren in result0.
 pose proof(m _ left)as body;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren in body.
 pose proof(m _ right)as arg;unfold ArithmeticFusedOccurrenceCopyMotive.answers in arg;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in arg.
 pose(act:=ArithmeticFusedOccurrenceCopyBetaEdge.apply_sources K(fixed family)(ren f p)(ren f(table p s r d C))(ren f s)(ren f r)i j
   bi bj(pay K f i j m bi bj ask(more _ (here G guard)))body arg).
 eapply(ArithmeticFusedOccurrenceCopyRoot.propagate_kind K true(pars(ren f p))(ren f p)(ren f p)(ren f(table p s r d C))
   (rn f(s 1))(rn f(r 6))(rn f(r 7))(rn f(s 7))(rn f(r 8))(Succ(rn f(s 1)))(rn f d)(rn f(r 3))(rn f(r 11))i j
   Zero(Succ(rn f(s 1)))(rn f(s 1))(rn f(r 9))(rn f a)(rn f d)(rn f(s 10))(rn f h)).
 - EAProofTactics.ProjectField.field model.
 - exact model.
 - exact model.
 - exact raw.
 - exact(and_left _ _ _ act).
 - exact(and_right _ _ _ act).
 - eapply and_left;exact(ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr).
 - exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr).
 - exact copy.
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact(ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr)].
   repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_left;exact(m _ agree)].
 - EAProofTactics.ProjectField.field result0.
Qed.
End ArithmeticDevelopedRegionalReturns.
Print Assumptions ArithmeticDevelopedRegionalReturns.from_returns.
Print Assumptions ArithmeticDevelopedRegionalReturns.payment.
Print Assumptions ArithmeticDevelopedRegionalReturns.at_first_lambda.
Print Assumptions ArithmeticDevelopedRegionalReturns.first_beta.
Print Assumptions ArithmeticDevelopedRegionalReturns.after_normal.
Print Assumptions ArithmeticDevelopedRegionalReturns.after_normal_at.
Print Assumptions ArithmeticDevelopedRegionalReturns.changed_copy.
Print Assumptions ArithmeticDevelopedRegionalReturns.reply_at_children.
