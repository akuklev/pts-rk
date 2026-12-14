(** The literal lower-row certificate in the prescribed checker. The
    source declaration supplies the two binder judgments. The normalized
    operator supplies the returned product at its actual codomain sort. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedDependentApplication ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedChildReturn
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticFusedSymbolicDeclarationRead
 ArithmeticSourceTypedEndpoint ArithmeticWorkerBodyLabelledLambda ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticFusedCallerProductTyping ArithmeticNeutralLiteralEndpoint ArithmeticNormalizedApplicationOrigin ArithmeticNeutralClassifierReadback
 ArithmeticFusedPaidFiringRead ArithmeticTypedSourcePackets ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticFusedPaidLowerRow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation cover:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation dec:=ArithmeticFusedMarkedCalleeHistory.declaration. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation bounded_rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Opaque iterate.
Lemma close G M n y t u w:ArithmeticFusedPaidFiringRead.use_pair G M n y t u w(receipt M n y t u).
Proof.
 intros J f z d m cost pair;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ pair)|exact(and_right _ _ _ pair)].
Qed.
Lemma scope_cost G P M v (s:derives G(Le(syntax_bound P)v))(n:derives G(Le(normal_bound P)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M))):derives G(cover M P).
Proof.
 pose(f:=fun i=>match i with 0=>syntax_bound P|1=>normal_bound P|_=>Zero end).
 assert(b:forall i,derives G(Le(f i)v))by(intros [|[|i]];[exact s|exact n|apply zero]).
 pose(bound:=expression_bound (ArithmeticFusedMarkedChildReturn.width(Var 0)(Var 1))G f v b).
 rewrite ArithmeticFusedMarkedChildReturn.width_sub in bound.
 assert(w:height(ArithmeticFusedMarkedChildReturn.width(Var 0)(Var 1))<=1264)by(apply Nat.leb_le;vm_compute;reflexivity).
 pose(cost:=transitive _ _ _ _ bound(height_monotone _ 1264 w G v)).
 apply and_intro;eapply transitive;[exact cost|exact bs|exact cost|exact bn].
Qed.

Definition formation M n D F a b cb j ca0 i0 cb0 j0:=And(target M n D F(pi a b)cb)
 (And(grades M n D a b ca0 i0 cb0 j0)(fact(syntax_table M)(Succ(syntax_bound M))Maximum[Succ i0;j0;j])).
Theorem in_checker G M v n D y A t B F ca i cb j a b ca0 i0 cb0 j0
 (s:=slots n D y A B F(pi a b)ca i cb j)
 (mm:derives G(conditions M))
 (size:derives G(Le(Add(syntax_bound M)(normal_bound M))(iterate 3671 v)))
 (prod:derives G(nf M n(pi A B)))(decl:derives G(dec M s t))(operand:derives G(typed M n D y A))
 (returned:derives G(target M n D F(pi a b)cb))
 (ranks:derives G(grades M n D a b ca0 i0 cb0 j0))
 (subject:derives G(receipt M n y t F))(classifier:derives G(receipt M n y B(pi a b))):
 derives G(And(bounded_rows M v s t)(formation M n D F a b cb j ca0 i0 cb0 j0)).
Proof.
 pose(rank:=and_left _ _ _ decl). pose(declared:=and_right _ _ _ decl).
 pose(children:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm prod).
 pose(cost:=and_right _ _ _ (and_right _ _ _ rank)).
 pose(grade:=and_right _ _ _ (and_right _ _ _ returned)).
 pose(all0:=ArithmeticFusedCallerProductTyping.maximum G M M n D a b ca0 i0 cb0 j0 cb j mm mm (and_right _ _ _ grade)
   (and_intro _ _ _ (and_left _ _ _ grade)cost)ranks).
 apply and_intro.
 - eapply (ArithmeticCapturedLowerEntry.paired G M v s t size);[|exact subject|exact classifier].
   apply and_intro;[exact operand|apply and_intro;[apply and_intro;[field(and_left _ _ _ rank)|exact(and_left _ _ _ children)]|]].
   apply and_intro;[exact declared|apply and_intro;[apply and_intro;[field(and_right _ _ _ rank)|exact(and_right _ _ _ children)]|]].
   apply and_intro;[exact grade|apply and_intro;[field returned|apply and_intro;[field(and_left _ _ _ rank)|exact cost]]].
 - apply and_intro;[exact returned|apply and_intro;assumption].
Qed.
Theorem bounded G O M v n D y A t B F ann ca i cb j a b ca0 i0 cb0 j0
 (s:=slots n D y A B F(pi a b)ca i cb j)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(space:derives G(cover M O))
 (size:derives G(Le(Add(syntax_bound M)(normal_bound M))(iterate 3671 v)))
 (callee:derives G(ty O n D ann(pi A B)))(decl:derives G(dec O s t))(operand:derives G(typed M n D y A))
 (returned:derives G(target M n D F(pi a b)cb))
 (ranks:derives G(grades M n D a b ca0 i0 cb0 j0))
 (subject:derives G(receipt M n y t F))(classifier:derives G(receipt M n y B(pi a b))):
 derives G(And(bounded_rows M v s t)(formation M n D F a b cb j ca0 i0 cb0 j0)).
Proof.
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G O M mo mm space).
 pose(rank:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ incl (and_left _ _ _ decl)).
 pose(declared:=ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ incl (and_right _ _ _ decl)).
 pose(prod:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G O M n D ann (pi A B) mo mm
   (and_left _ _ _ space)(and_right _ _ _ space)callee).
 eapply(in_checker G M v n D y A t B F ca i cb j a b ca0 i0 cb0 j0 mm size prod
   (and_intro _ _ _ rank declared)operand returned ranks subject classifier).
Qed.
End ArithmeticFusedPaidLowerRow.
Print Assumptions ArithmeticFusedPaidLowerRow.bounded.
Print Assumptions ArithmeticFusedPaidLowerRow.in_checker.
