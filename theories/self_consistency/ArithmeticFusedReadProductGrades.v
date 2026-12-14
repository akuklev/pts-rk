(** Compare both component sorts across an actual dependent substitution.
    The second component uses cutoff one, the recorded shift of the operand
    and the extension by the actual normal domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSourceTreeSetup ArithmeticFusedSourceTreeReadTyping ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationTreeApplication ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedCompactVariableOrigin
 ArithmeticTypingRowDescent ArithmeticTypedSourcePackets ArithmeticRankStampNodes ArithmeticBinderSkeletonCertified ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer
 ArithmeticSourceBinderOffsets ArithmeticTypedModelSyntax ArithmeticTypingFunctionality ArithmeticSourceModelWitnesses ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticParallelPassObservation ArithmeticBinderSkeletonGrammar ArithmeticFiniteComprehension
 ArithmeticHereditaryNormalSyntax ArithmeticTypingOffsetParameters ArithmeticFiniteSetActions ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedReadProductGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation src:=ArithmeticSourceBinderOffsets.input. Local Abbreviation op M v y:=(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;v;y]).
Local Abbreviation budget:=ArithmeticFusedPathDeclarationAllocation.budget. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation cap:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation track:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation gr:=ArithmeticBinderSkeletonGrammar.model. Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Opaque iterate.

(** depth, context, argument and type, original and final components, lifted
    argument, both raw outputs and scripts, and the two formation codes. *)
Definition facts Q (s:nat->term):=
 And(typed Q(Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 13)))
 (And(typed Q(Succ(Succ(s 0)))(xt(xt(s 1)(s 3))(s 4))(s 5)(srt(s 15)))(And(num Q(s 13)(s 14))
 (And(op Q(s 2)(s 8))(And(row Q(s 0)Zero(s 2)(s 4)(s 9)(s 10)(s 6))(row Q(Succ(s 0))(Succ Zero)(s 8)(s 5)(s 11)(s 12)(s 7)))))).
Definition outputs M (s:nat->term) a b:=And(ty M(s 0)(s 1)(s 6)(srt a))(ty M(Succ(s 0))(xt(s 1)(s 6))(s 7)(srt b)).
Lemma facts_ren Q s f:rename_formula f(facts Q s)=facts(rename_parameters f Q)(rr f s).
Proof. unfold facts,num;cbn[rename_formula];rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,
 !ArithmeticArgumentPruning.unary_rename,!fact_rename,!ArithmeticCapturedBinderRows.row_ren;reflexivity. Qed.
Lemma outputs_ren Q s a b f:rename_formula f(outputs Q s a b)=outputs(rename_parameters f Q)(rr f s)(rn f a)(rn f b).
Proof. unfold outputs;cbn[rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma raise_row G Q K n k u t x h z (up:derives G(inc Q K))(old:derives G(row Q n k u t x h z)):derives G(row K n k u t x h z).
Proof. apply and_intro;[exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ up(and_left _ _ _ old))|
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ up(and_right _ _ _ old))]. Qed.

Lemma at_binder G Q K F T R v r (s:nat->term) X (M:=dst F T R)(rs:res G Q K Q F T R(wide v)v r)
 (inc0:derives G(inc Q K))(age:derives G(dep(r 0)Zero(s 0)))(pt:derives G(track Q F r(s 0)Zero(xt(s 1)(s 3))(s 1)(s 2)(s 3)))
 (start:derives G(ty Q(s 0)(s 1)(s 2)(s 3)))(orig:derives G(facts Q s))(grammar:derives G(gr(normal_bound Q)X))
 (left0:derives G(mem X(s 4)))(right0:derives G(mem X(s 5))):derives G(outputs M s(s 13)(s 15)).
Proof.
 pose(mq:=ArithmeticFusedPathDeclarationProductRanks.normal rs). pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(first:=and_left _ _ _ orig). pose(second:=and_left _ _ _ (and_right _ _ _ orig)).
 pose(data:=and_right _ _ _ (and_right _ _ _ orig)). pose(shift:=and_left _ _ _ (and_right _ _ _ data)).
 pose(reads:=and_right _ _ _ (and_right _ _ _ data)).
 pose(l:=raise_row _ _ _ _ _ _ _ _ _ _ inc0(and_left _ _ _ reads)). pose(h:=raise_row _ _ _ _ _ _ _ _ _ _ inc0(and_right _ _ _ reads)).
 pose(wnd:=ArithmeticFusedSymbolicTargetWindow.initial G(cap v)(xt(s 1)(s 3))(s 1)(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 start)(transitive _ _ _ _ qb(increasing 1150 G v)))).
 assert(ol:derives G(occ Q(low Q)(Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 13))))by(apply and_intro;[exact(and_left _ _ _ first)|apply ArithmeticTypingRowDescent.from_typing;[exact mq|exact(and_left _ _ _ first)]]).
 assert(ob:derives G(occ Q(low Q)(Succ(Succ(s 0)))(xt(xt(s 1)(s 3))(s 4))(s 5)(srt(s 15))))by(apply and_intro;[exact(and_left _ _ _ second)|apply ArithmeticTypingRowDescent.from_typing;[exact mq|exact(and_left _ _ _ second)]]).
 pose(da:=ArithmeticFusedPathDeclarationTreeApplication.at_evidence G Q K Q F T R(wide v)v r(low Q)(s 0)Zero(xt(s 1)(s 3))(s 1)(s 2)(s 4)(s 13)(s 9)(s 10)(s 6) rs X grammar left0(reflexive _ _)ol(and_right _ _ _ first)l wnd age
 (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _ _ pt)).
 pose(fit:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ second))(transitive _ _ _ _ qb(increasing 1150 G v))).
 pose(child:=ArithmeticFusedPathDeclarationProductWindow.extend G Q K F T R(wide v)v r(s 0)Zero(xt(s 1)(s 3))(s 1)(s 2)(s 4)(s 3)(s 9)(s 10)(s 6)(s 8)(s 13)(s 14)
 (ArithmeticFusedPathDeclarationProductRanks.ready rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)(ArithmeticFusedPathDeclarationProductRanks.incl rs)
 (ArithmeticFusedPathDeclarationProductRanks.compact rs)(ArithmeticFusedPathDeclarationProductRanks.ksize rs)(ArithmeticFusedPathDeclarationProductRanks.credit rs)
 age wnd fit pt l(ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ inc0 shift)da(and_left _ _ _ data)).
 apply and_intro;[exact da|].
 exact(ArithmeticFusedPathDeclarationTreeApplication.at_evidence G Q K Q F T R(wide v)v r(low Q)(Succ(s 0))(Succ Zero)(xt(xt(s 1)(s 3))(s 4))(xt(s 1)(s 6))(s 8)(s 5)(s 15)(s 11)(s 12)(s 7)rs X grammar right0(reflexive _ _)ob(and_right _ _ _ second)h(and_left _ _ _ child)
 (ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ age(eq_reflexivity _ _)(eq_reflexivity _ _))(and_right _ _ _ child)).
Qed.

Lemma at_source G Q Z v (s:nat->term) g i (paid:derives G(budget Q Z v))(start:derives G(src Q(s 0)(s 1)(s 2)(s 3)g i))
 (orig:derives G(facts Q s))(first:derives G(pure(normal_bound Q)(s 4)))(second:derives G(pure(normal_bound Q)(s 5))):
 derives G(outputs Z s(s 13)(s 15)).
Proof.
 eapply(ArithmeticFusedSourceTreeSetup.supply G Q Z v(s 0)(s 1)(s 2)(s 3)g i _ paid start);intros J f F T R K m M r rs pt mm up bs bn.
 rewrite outputs_ren.
 pose(Q1:=rename_parameters f Q). pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize rs).
 pose(inside:=ArithmeticFusedSourceTreeReadTyping.include J Q1 K(rn f v)1077(ArithmeticFusedPathDeclarationProductRanks.normal rs)
 (ArithmeticFusedPathDeclarationProductRanks.compact rs)(and_left _ _ _ bd)(and_right _ _ _ bd)bs bn).
 pose proof(m _ orig)as data;rewrite facts_ren in data.
 pose proof(m _ (and_left _ _ _ (and_left _ _ _ start)))as seed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in seed.
 eapply(ArithmeticFusedPathDeclarationTreeApplication.choose J(normal_bound Q1)(rn f(s 4))(rn f(s 5))_ ltac:(lift m first ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift m second ArithmeticBinderSkeletonCertified.pure_rename)).
 intros H l X more gr0 left0 right0;rewrite outputs_ren.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)as rs1;rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in rs1.
 pose proof(more _ pt)as site;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren,ArithmeticBinaryConstructors.binary_rename in site.
 pose(value:=at_binder H(rename_parameters l Q1)(rename_parameters l K)(ArithmeticTypingOffsetParameters.rename_parameters l F)(rn l T)(rn l R)(rn l(rn f v))(rr l r)(rr l(rr f s))X rs1 ltac:(lift more inside ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(apply arithmetic,addition_zero)site ltac:(lift more seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift more data facts_ren)gr0 left0 right0).
 pose proof(more _ up)as inc1;rewrite ArithmeticTypedSourceTransfer.includes_rename in inc1.
 apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc1(and_left _ _ _ value))|
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc1(and_right _ _ _ value))].
Qed.
End ArithmeticFusedReadProductGrades.
Print Assumptions ArithmeticFusedReadProductGrades.at_source.
