(** Reconstruct an original application which contracts immediately after raw substitution. The contractum carries its own actual read and script. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticCallEnvelope ArithmeticHeadReadbackEnvelope ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBetaPrefix
 ArithmeticScopeViews ArithmeticSubstitutionConstructors ArithmeticWeakReadbackConstructors ArithmeticTypedSourcePackets
 ArithmeticCapturedBinderRows ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness
 ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedCompactPackage.
Module ArithmeticDevelopedReadTreeHeadBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation vt:=(unary TVar).
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base. Local Abbreviation fits:=ArithmeticDevelopedReadTreeBudget.fits.
Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room. Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation mark:=ArithmeticBetaPrefix.marker.
Local Abbreviation sub K k u t y:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;y]).
Local Abbreviation sc K n t:=(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;t]).
Local Abbreviation code K t:=(fact(syntax_table K)(Succ(syntax_bound K))Code[t]).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation nq:=ArithmeticNormalizedProgram.query.
Local Opaque iterate.
Local Ltac constant_size G v e :=
 let h:=fresh in pose proof(expression_bound e G(fun _=>v)v(fun _=>reflexive G v))as h;
 change(derives G(Le e(iterate(height e)v)))in h;eapply transitive;[exact h|apply height_monotone;vm_compute;lia].
Local Ltac child h:=first[exact(and_left _ _ _ h)|exact h|let r:=constr:(and_right _ _ _ h)in child r].
Theorem at_children G K v n k u fn a A b br z d y (id0:=lam A b)(source:=app fn a)(raw:=app id0 br)
 (s:room G K v n k u fn a)(operator:derives G(sub K k u fn id0))(right:derives G(sub K k u a br))
 (scoped:derives G(sc K n id0))(arg_scope:derives G(sc K n br))(out_scope:derives G(sc K n z))
 (suffix:derives G(ArithmeticCapturedBinderRows.row K n Zero br b z d y))
 (small:derives G(Le id0(base v)))(bs:derives G(Le br(base v)))(zs:derives G(Le z(base v)))
 (ds:derives G(fits v a d))(ys:derives G(fits v a y)):derives G(result true K v n k u source).
Proof.
 destruct s as [mk money size nn kk uu].
 pose(syn:=original_model _ _ mk);pose(norm:=normal_model _ _ mk).
 pose(syntax_paid:=and_left _ _ _ money);pose(normal_paid:=and_right _ _ _ money).
 pose(kids:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ n A b syn scoped).
 assert(raw_size:derives G(fits v source raw))by(eapply ArithmeticDevelopedReadTreeBudget.node;[apply ArithmeticDevelopedReadTreeBudget.leaf;exact small|apply ArithmeticDevelopedReadTreeBudget.leaf;exact bs]).
 assert(cert_size:derives G(fits v source(binary CConversion mark d))).
 { eapply ArithmeticDevelopedReadTreeBudget.node;[apply ArithmeticDevelopedReadTreeBudget.leaf;constant_size G v mark|exact ds]. }
 assert(out_size:derives G(fits v source y)).
 { eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticHeadReadbackEnvelope.monotone,ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact ys]. }
 assert(prefix:derives G(fact(normal_table K)(Succ(normal_bound K))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)[n;raw;mark;z])).
 { eapply(ArithmeticBetaPrefix.weak G _ _ _ _ n A b br z norm).
   - eapply transitive;[|exact normal_paid];constant_size G v (nq ArithmeticNormalizedProgram.AShape[atom TSort]).
   - eapply transitive;[|exact normal_paid];constant_size G v (nq ArithmeticNormalizedProgram.NShape[ArithmeticBetaPrefix.filler]).
   - exact(and_left _ _ _ kids).
   - exact(and_right _ _ _ kids).
   - exact(arg_scope).
   - exact(and_left _ _ _ suffix).
   - exact(out_scope).
   - eapply transitive;[|exact normal_paid];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| |exact raw_size| |].
     all:apply ArithmeticDevelopedReadTreeBudget.leaf;first[exact nn|exact zs|constant_size G v mark]. }
 eapply ArithmeticDevelopedReadTreeWitness.pack with(x:=raw)(d:=binary CConversion mark d)(y:=y).
 apply and_intro;[|apply and_intro;[|apply and_intro;[exact raw_size|apply and_intro;assumption]]].
 - eapply(ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ k u u fn a id0 br syn(eq_reflexivity _ _)operator right).
   eapply transitive;[|exact syntax_paid];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| | | |exact raw_size].
   all:apply ArithmeticDevelopedReadTreeBudget.leaf;assumption.
 - eapply(ArithmeticWeakReadbackConstructors.expand G _ _ _ _ n raw mark d y z norm prefix(and_right _ _ _ suffix)).
   eapply transitive;[|exact normal_paid];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| |exact raw_size|exact cert_size|exact out_size].
   apply ArithmeticDevelopedReadTreeBudget.leaf;exact nn.
Qed.
End ArithmeticDevelopedReadTreeHeadBeta.
Print Assumptions ArithmeticDevelopedReadTreeHeadBeta.at_children.
