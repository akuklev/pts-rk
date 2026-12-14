(** A variable-headed original application after substitution of an identity.
    The two branches use the original numeral relation at the actual cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticSubstitutionConstructors
 ArithmeticTypedSourcePackets ArithmeticFusedOperandBranches ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedCompactPackage
 ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock ArithmeticDevelopedReadTreeClock ArithmeticDevelopedReadTreeBudget
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedReadTreeArgument
 ArithmeticDevelopedReadTreeApplicationSource ArithmeticDevelopedReadTreeIdentity ArithmeticDevelopedReadTreeMissedCall
 ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters.
Module ArithmeticDevelopedReadTreeIdentityCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar). Local Abbreviation id0 A b:=(binary TLam A(vt b)).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap.
Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record.
Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room. Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Local Abbreviation fields:=ArithmeticDevelopedReadTreeArgument.fields. Local Opaque iterate.
Local Ltac transport_num m h:=let z:=fresh in pose proof(m _ h)as z;unfold num in z;rewrite fact_rename in z;exact z.
Lemma selected G K v n k A b c a br d y
 (space:room G K v n k(id0 A b)(vt c)a)(right:derives G(rec true K v n k(id0 A b)a br d y))
 (checked:derives G(fields K v n(id0 A b)br))(hit:derives G(num K c k))(identity:derives G(num K b Zero)):
 derives G(result true K v n k(id0 A b)(app(vt c)a)).
Proof.
 pose(s:=space);destruct s as [mk cash size nn kk uu].
 pose(sc:=and_left _ _ _ checked);pose(rs:=and_right _ _ _ checked).
 assert(varsize:derives G(Le(vt c)(base v)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact size]).
 eapply(ArithmeticDevelopedReadTreeIdentity.at_children G K v n k(id0 A b)(vt c)a A b br d y space).
 - eapply(ArithmeticSubstitutionConstructors.selected G _ _ k(id0 A b)c(original_model _ _ mk)(and_right _ _ _ sc)hit).
   eapply transitive;[|exact(and_left _ _ _ cash)];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| | | |].
   all:apply ArithmeticDevelopedReadTreeBudget.leaf;assumption.
 - exact right.
 - exact identity.
 - exact(and_left _ _ _ sc).
 - exact(and_left _ _ _ rs).
 - exact uu.
 - eapply transitive;[exact(and_right _ _ _ rs)|apply height_monotone;lia].
Qed.
Lemma at_argument G Q K F T R budget v r j n k E D A b c a U (M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(fund:derives G(paid v K))(point:derives G(input Q M F v r(cap Q)j n k E D(id0 A b)a U))
 (space:room G K v n k(id0 A b)(vt c)a)(read:derives G(result true K v n k(id0 A b)a))
 (hit:derives G(num K c k))(identity:derives G(num K b Zero)):derives G(result true K v n k(id0 A b)(app(vt c)a)).
Proof.
 eapply(ArithmeticDevelopedReadTreeArgument.use G Q K F T R budget v r j n k E D(id0 A b)a U _ res fund point read).
 intros J f br d y more right checked;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 pose proof(ArithmeticDevelopedReadTreeNeutralApplication.later more space)as sp.
 rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in right,checked,sp.
 eapply selected;[exact sp|exact right|exact checked|transport_num more hit|transport_num more identity].
Qed.
Theorem application G Q K F T R budget v r j n k E D A b c a W (M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(fund:derives G(paid v K))(previous:derives G(tick Q K M F v r(cap Q)j))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D(id0 A b)(app(vt c)a)W))(identity:derives G(num K b Zero)):
 derives G(result true K v n k(id0 A b)(app(vt c)a)).
Proof.
 eapply or_elim;[exact(classical G(num K c k))| |].
 - eapply(ArithmeticDevelopedReadTreeApplicationSource.children _ Q K F T R budget v r j n k E D(id0 A b)(vt c)a W _
      (ArithmeticFusedOperandBranches.under_resources _ _ _ _ _ _ _ _ _ _ _ res)(under _ _ _ fund)(under _ _ _ previous)(under _ _ _ point)).
   intros J f U V more space left right rd;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
   rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in space,right,rd.
   eapply(at_argument J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f A)(rn f b)(rn f c)(rn f a)U).
   + exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more(ArithmeticFusedOperandBranches.under_resources _ _ _ _ _ _ _ _ _ _ _ res)).
   + pose proof(more _ (under _ _ _ fund))as h;rewrite ArithmeticDevelopedCompactPackage.funded_ren in h;exact h.
   + exact right.
   + exact space.
   + exact rd.
   + transport_num more (here G(num K c k)).
   + transport_num more (under G (num K c k) (num K b Zero) identity).
 - eapply(ArithmeticDevelopedReadTreeMissedCall.application _ true Q K F T R budget v r j n k E D(id0 A b)c a W
        (ArithmeticFusedOperandBranches.under_resources _ _ _ _ _ _ _ _ _ _ _ res)(under _ _ _ fund)(under _ _ _ previous)(under _ _ _ point)(here _ _)).
Qed.
End ArithmeticDevelopedReadTreeIdentityCall.
Print Assumptions ArithmeticDevelopedReadTreeIdentityCall.application.
