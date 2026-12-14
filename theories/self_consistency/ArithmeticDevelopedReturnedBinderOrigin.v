(** Follow a request for both grades of the actual returned lambda back
    across a physical beta. The old body and the old argument carry
    different stamps and lie at different binder depths. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticRankedRedexProgram
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLambdaView ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticOffsetSubstitutionSetup ArithmeticStampCopySupply ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticLiftedPassEdges ArithmeticFusedSymbolicNestedReturn
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticSourceStageSelection ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode.
Module ArithmeticDevelopedReturnedBinderOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation reading p:=(read0(pars p)). Local Abbreviation read_ren:=ArithmeticFusedPathDeclarationNestedReturn.read_ren.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation part:=ArithmeticUniformLambdaView.parts. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation bmark:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation box:=ArithmeticOccurrenceCopyCarrier.fields.
Local Ltac moved_cert m p:=let h:=fresh in pose proof(m _ p)as h;
 rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,(ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ _))in h;exact h.

Definition origins p (s r:nat->term) out i j:=
 Or(reading p(Succ(s 1))(r 3)(r 11)i j)
 (And(Eq(r 9)(r 6))(And(Eq out(r 7))(reading p(s 1)(r 6)(r 7)i j))).
Lemma origins_ren p s r a i j f:rename_formula f(origins p s r a i j)=origins(rr f p)(rr f s)(rr f r)(rn f a)(rn f i)(rn f j).
Proof. unfold origins;cbn[rename_formula];rewrite !read_ren;reflexivity. Qed.

Lemma at_view G p d n t l g h A b al bl ag bg dom ah bh i j (eq0:derives G(Eq t(lam A b)))
 (root:derives G(row p d n t l g h))(view:derives G(part p d n A b l g al bl ag bg dom ah bh))
 (prices:derives G(And(Eq dom i)(Eq bg j))):derives G(reading p n t l i j).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyInterface.from_rows G(pars p)d n t l g h A b al bl i j ag ah bh).
 - exact eq0.
 - eapply transitivity;[exact(and_left _ _ _ view)|];apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(and_left _ _ _ prices)]|apply eq_reflexivity].
 - exact(and_left _ _ _ root).
 - eapply and_left;eapply and_left;eapply and_right;exact view.
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_left;do 2 eapply and_right;exact view];repeat first[split|exact tt|apply eq_reflexivity|exact(and_right _ _ _ prices)].
Qed.

Lemma retained G p s r d old P C out h A t B u al bl ag bg dom ah bh
 (fr:frame G p old s d r P)(aligned:derives G(align s r))(copied:derives G(cert(worker p s r d)C out h))
 (pre:derives G(Eq(r 3)(lam A t)))(raw:derives G(Eq(r 9)(lam B u)))(v:derives G(part p d(s 1)B u out(s 10)al bl ag bg dom ah bh)):
 derives G(reading p(Succ(s 1))(r 3)(r 11)dom bg).
Proof.
 pose(body:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr)))).
 eapply(ArithmeticFusedSymbolicNestedReturn.read G p s r d old P C out h A t B u p d(s 10)al bl ag bg dom ah bh _ fr aligned copied pre raw
 (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)v).
 intros J f ll lr la lg ld lh lf more original eqs;rewrite read_ren.
 eapply(at_view J(rr f p)(rn f d)(Succ(rn f(s 1)))(rn f(r 3))(rn f(r 11))(rn f(r 13))(rn f(r 16))(rn f A)(rn f t)ll lr la lg ld lh lf).
 - pose proof(more _ pre)as got;cbn[rename_formula]in got;rewrite ArithmeticBinaryConstructors.binary_rename in got;exact got.
 - lift more body ArithmeticUniformStampObservers.row_ren.
 - exact original.
 - exact eqs.
Qed.

Theorem at_parts G p s r d old P C out h B u al bl ag bg dom ah bh
 (fr:frame G p old s d r P)(aligned:derives G(align s r))(copied:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))
 (raw:derives G(Eq(r 9)(lam B u)))(v:derives G(part p d(s 1)B u out(s 10)al bl ag bg dom ah bh)):derives G(origins p s r out dom bg).
Proof.
 pose(cb:=box(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(worker p s r d))C).
 assert(machine:derives G(ArithmeticOccurrenceCopyDescent.models cb))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr)|eapply and_left;exact copied]).
 assert(cp:derives G(ArithmeticOccurrenceCopyDescent.move cb Zero(r 6)(r 7)(r 3)(r 11)(r 9)out))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)|eapply and_left;eapply and_right;exact copied]).
 pose(split0:=ArithmeticFusedOccurrenceCopyChoice.at_binary G true cb Zero(r 6)(r 7)(r 3)(r 11)(r 9)out B u machine cp raw).
 eapply or_elim;[exact split0|apply or_left|apply or_right].
 - eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2(r 3));[|apply here];unfold ArithmeticQuantifierBlocks.raise;rewrite read_ren.
   pose(f:=fun i=>2+i).
   match goal with |-derives (?H::?K) _=>pose(J:=H::K);assert(m:mv G J f)by(intros Y y;apply(ArithmeticSourceModelWitnesses.under_block 2 (shape true(r 3)::G)(r 3)H),under;exact y)end.
   eapply(retained J(rr f p)(rr f s)(rr f r)(rn f d)old(rp f P)(rn f C)(rn f out)(rn f h)(Var 1)(Var 0)(rn f B)(rn f u)
     (rn f al)(rn f bl)(rn f ag)(rn f bg)(rn f dom)(rn f ah)(rn f bh)).
   + exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m fr).
   + exact(m _ aligned).
   + moved_cert m copied.
   + apply here.
   + pose proof(m _ raw)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0;exact eq0.
   + lift m v ArithmeticUniformLambdaView.parts_ren.
 - match goal with |-derives (?H::?K) _=>pose(input:=here K H)end.
   pose(eq0:=and_right _ _ _ (and_right _ _ _ input)).
   apply and_intro;[exact(and_left _ _ _ eq0)|apply and_intro;[exact(and_right _ _ _ eq0)|]].
   eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[apply symmetry;exact(and_left _ _ _ eq0)|apply symmetry;exact(and_right _ _ _ eq0)|apply under].
   eapply(at_view G p d(s 1)(r 9)out(s 10)h B u al bl ag bg dom ah bh dom bg raw(and_left _ _ _ last)v);apply and_intro;apply eq_reflexivity.
Qed.
Lemma regrade G p n t l i j a b (old:derives G(read0 p n t l i j))(left:derives G(Eq i a))(right:derives G(Eq j b)):derives G(read0 p n t l a b).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true p t l n i j);[exact old|].
 intros K f s m fit data;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack K(rr f p)_ _ _ _ _ s 0).
 - intros k bound;rewrite Nat.add_0_r;exact(fit k bound).
 - eapply ArithmeticFusedOccurrenceCopyInterface.change;[exact(m _ left)|exact(m _ right)|exact data].
Qed.
Lemma regrade_origins G p s r out i j a b (src:derives G(origins p s r out i j))(prices:derives G(And(Eq a i)(Eq b j))):
 derives G(origins p s r out a b).
Proof.
 eapply or_elim;[exact src|apply or_left|apply or_right].
 - eapply regrade;[apply here|apply under,symmetry;exact(and_left _ _ _ prices)|apply under,symmetry;exact(and_right _ _ _ prices)].
 - match goal with |-derives (?H::?K) _=>pose(data:=here K H)end.
   apply and_intro;[exact(and_left _ _ _ data)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ data))|]].
   eapply regrade;[exact(and_right _ _ _ (and_right _ _ _ data))|apply under,symmetry;exact(and_left _ _ _ prices)|apply under,symmetry;exact(and_right _ _ _ prices)].
Qed.

Lemma literal G p s r d old P C out h B u i j (fr:frame G p old s d r P)(aligned:derives G(align s r))
 (copied:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))(eq0:derives G(Eq(r 9)(lam B u)))
 (asked:derives G(reading p(s 1)(r 9)out i j)):derives G(origins p s r out i j).
Proof.
 pose(m:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(seen:=ArithmeticUniformLambdaView.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G _)(eq_reflexivity G _)eq0(and_left _ _ _ last)).
 assert(query:derives G(reading p(s 1)(lam B u)out i j))by(eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[apply symmetry;exact eq0|apply eq_reflexivity|exact asked]).
 eapply(ArithmeticUniformLambdaView.observe G p d(s 1)B u out(s 10)h _ m seen).
 intros J f al bl ag bg dom ah bh more view;rewrite origins_ren.
 eapply(regrade_origins J(rr f p)(rr f s)(rr f r)(rn f out)dom bg).
 - eapply(at_parts J(rr f p)(rr f s)(rr f r)(rn f d)old(rp f P)(rn f C)(rn f out)(rn f h)(rn f B)(rn f u)al bl ag bg dom ah bh).
   + exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more fr).
   + exact(more _ aligned).
   + moved_cert more copied.
   + lift more last ArithmeticUniformSweepBeta.post_ren.
   + pose proof(more _ eq0)as eq1;cbn[rename_formula]in eq1;rewrite ArithmeticBinaryConstructors.binary_rename in eq1;exact eq1.
   + exact view.
 - eapply(ArithmeticFusedOccurrenceCopyInterfaceUse.finish J(rr f p)(rn f(s 1))(rn f B)(rn f u)(rn f out)(rn f i)(rn f j)(rn f d)(rn f(s 1))(rn f(s 10))al bl ag bg dom ah bh).
   + lift more m ArithmeticUniformStampObservers.models_ren.
   + pose proof(more _ query)as price;rewrite read_ren,ArithmeticBinaryConstructors.binary_rename in price;exact price.
   + exact view.
Qed.

Theorem at_firing G p s r d old P C out h i j (fr:frame G p old s d r P)(aligned:derives G(align s r))
 (copied:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))(asked:derives G(reading p(s 1)(r 9)out i j)):
 derives G(origins p s r out i j).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true(pars p)(r 9)out(s 1)i j);[exact asked|].
 intros J f u more fits fields;rewrite origins_ren.
 eapply(literal J(rr f p)(rr f s)(rr f r)(rn f d)old(rp f P)(rn f C)(rn f out)(rn f h)(u 0)(u 1)).
 - exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more fr).
 - exact(more _ aligned).
 - moved_cert more copied.
 - lift more last ArithmeticUniformSweepBeta.post_ren.
 - exact(and_left _ _ _ fields).
 - lift more asked read_ren.
Qed.

End ArithmeticDevelopedReturnedBinderOrigin.
Print Assumptions ArithmeticDevelopedReturnedBinderOrigin.at_parts.
Print Assumptions ArithmeticDevelopedReturnedBinderOrigin.at_firing.
