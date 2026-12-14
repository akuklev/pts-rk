(** Read a selected beta from the actual history of its contractum. The
    operator, operand and contractum are all checked in the fixed target. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedSourcePackets
 ArithmeticTermTowerBounds ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticParallelPassBounds
 ArithmeticDevelopedReadTreeOffsetHistory ArithmeticDevelopedProjectedHistory ArithmeticDevelopedReadTreeHeadBeta ArithmeticDevelopedCompactPackage
 ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedReadTreeWitness ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticDigitBounds ArithmeticSubstitutionConstructors ArithmeticModelCarrier ArithmeticDevelopedReadTreeScope ArithmeticCapturedBinderRows.
Module ArithmeticDevelopedReadTreeContractumRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation it:=iterate. Local Opaque iterate. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation seed:=ArithmeticSourceLocations.digit. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room.
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation vt:=(unary TVar).
Local Abbreviation sub K k u t y:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;y]).
Local Abbreviation scope K n t:=(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;t]).
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation fits:=ArithmeticDevelopedReadTreeBudget.fits.
Theorem terminal G e mid len v pass K N n k A b c a br raw used z H (u:=lam A b)
 (w:win G e mid len v)(tables:derives G(ready(dst v)pass))(s:room G K v n k u(vt c)a)
 (arg:val G(it 277(seed mid))n k u a br)(body:val G(it 351(seed mid))n Zero br b raw)
 (hit:derives G(num K c k))(original:sc G n u)(nn:derives G(Le n(src mid)))(uu:derives G(Le u(it 277(seed mid))))
 (bs:derives G(Le br(it 351(seed mid))))(initial:derives G(Le(Add n raw)(start mid)))
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z)):
 derives G(result true K v n k u(app(vt c)a)).
Proof.
 pose(space:=s);destruct s as [mk cash size depth cut rep].
 pose(over:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w).
 assert(in0:forall h, h<=432->derives G(Le(it h(seed mid))(it 48 v))).
 { intros h low;eapply transitive;[apply(height_monotone h 432 low)|exact over]. }
 pose(depth0:=transitive _ _ _ _ nn(in0 256 ltac:(lia))).
 pose(us:=transitive _ _ _ _ uu(in0 277 ltac:(lia)));pose(as0:=transitive _ _ _ _ bs(in0 351 ltac:(lia))).
 assert(rsize:derives G(Le raw(it 48 v))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact(transitive _ _ _ _ initial over)]. }
 pose(cap1:=ArithmeticDevelopedCompactPackage.syntax_capacity 430 ltac:(lia) w cash).
 assert(cap2:derives G(Le(it 153(it 351(seed mid)))(syntax_bound K))).
 { eapply transitive with(t:=it 72(it 48 v));[exact(monotone 72 G(start mid)(dst v)over)|].
   exact(transitive _ _ _ _ (height_monotone 120 850 ltac:(lia)G v)(and_left _ _ _ cash)). }
 pose(actual:=ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute _ cap1(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ arg)(original_model _ _ mk)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ arg)).
 pose(to174:=height_monotone 48 174 ltac:(lia) G v);pose(dn:=transitive _ _ _ _ depth0 to174).
 pose(opfields:=ArithmeticDevelopedReadTreeScope.both G K v n u mk cash original dn(transitive _ _ _ _ us to174)).
 pose(argfields:=ArithmeticDevelopedReadTreeScope.both G K v n br mk cash(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ arg)dn(transitive _ _ _ _ as0 to174)).
 pose(bodyfields:=ArithmeticDevelopedReadTreeScope.both G K v n raw mk cash(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ body)dn(transitive _ _ _ _ rsize to174)).
 assert(varsize:derives G(Le(vt c)(base v)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact size]).
 assert(selected:derives G(sub K k u(vt c)u)).
 { eapply(ArithmeticSubstitutionConstructors.selected G _ _ k u c(original_model _ _ mk)(and_right _ _ _ opfields)hit).
   eapply transitive;[|exact(and_left _ _ _ cash)];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| | | |].
   all:apply ArithmeticDevelopedReadTreeBudget.leaf;assumption. }
 eapply(ArithmeticDevelopedReadTreeOffsetHistory.fields G e mid len v pass K N _ n Zero br b raw z used H _ w tables initial body tr mn normal mk cash cap2).
 intros J f d more cert rs zs suffix.
 unfold u in *;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 pose proof(ArithmeticDevelopedReadTreeNeutralApplication.later more space)as sp;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in sp.
 eapply(ArithmeticDevelopedReadTreeHeadBeta.at_children J(rm f K)(rn f v)(rn f n)(rn f k)(lam(rn f A)(rn f b))(vt(rn f c))(rn f a)(rn f A)(rn f b)(rn f br)(rn f raw)d(rn f z)sp).
 - pose proof(more _ selected)as h;rewrite fact_rename in h;cbn[map]in h;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof(more _ actual)as h;rewrite fact_rename in h;exact h.
 - pose proof(more _ (and_left _ _ _ opfields))as h;rewrite fact_rename in h;exact h.
 - pose proof(more _ (and_left _ _ _ argfields))as h;rewrite fact_rename in h;exact h.
 - pose proof(more _ (and_left _ _ _ bodyfields))as h;rewrite fact_rename in h;exact h.
 - exact suffix.
 - exact(ArithmeticDevelopedReadTreeNeutralApplication.replacement _ _ _ _ _ _ _ _ sp).
 - pose proof(more _ as0)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;eapply transitive;[exact h|apply(height_monotone 48 794);lia].
 - eapply transitive;[exact rs|apply(height_monotone 48 794);lia].
 - apply ArithmeticDevelopedReadTreeBudget.leaf;exact cert.
 - apply ArithmeticDevelopedReadTreeBudget.leaf;eapply transitive;[exact zs|apply(height_monotone 48 794);lia].
Qed.
End ArithmeticDevelopedReadTreeContractumRead.
Print Assumptions ArithmeticDevelopedReadTreeContractumRead.terminal.
