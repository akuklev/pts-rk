(** The original terminal application's dependent classifier is read to
    the very product whose component ranks form its original result grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticOriginalApplicationOccurrences ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedCallerFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation pre:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation raw P:=(ArithmeticCheckerFacts.fact(syntax_table P)(Succ(syntax_bound P))).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation graded:=ArithmeticTypedSourceProductTyping.graded.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Ltac same:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Definition data P n D x B raw0 script C j L H:=And(Eq C(pi L H))(And(raw P Substitute[Zero;x;B;raw0])
 (And(read P n raw0 script(pi L H))(graded P n D L H j))).
Lemma data_ren P n D x B t h C j L H f:rename_formula f(data P n D x B t h C j L H)=
 data(rename_parameters f P)(rn f n)(rn f D)(rn f x)(rn f B)(rn f t)(rn f h)(rn f C)(rn f j)(rn f L)(rn f H).
Proof. unfold data;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticCheckerFacts.fact_rename,
 ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticTypedSourceProductTyping.graded_rename;reflexivity. Qed.
Definition result P n D x B t h C j:=ArithmeticBoundedQuantifierBlocks.exists_block 2 C
 (data(up_parameters 2 P)(up 2 n)(up 2 D)(up 2 x)(up 2 B)(up 2 t)(up 2 h)(up 2 C)(up 2 j)(Var 1)(Var 0)).
Lemma result_ren P n D x B t h C j f:rename_formula f(result P n D x B t h C j)=
 result(rename_parameters f P)(rn f n)(rn f D)(rn f x)(rn f B)(rn f t)(rn f h)(rn f C)(rn f j).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,data_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Theorem at_call G X n D fn x C o (check:derives G(conditions(obs X)))(app0:derives G(orig X n D fn x C o))(product:derives G(pre C)):
 derives G(result(obs X)n D x(o 1)(o 6)(o 7)C(o 5)).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 2 C);[|exact product].
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G C H);pose(shape:=here J H)end.
 pose(Q:=rename_parameters f(obs X)). pose proof(m _ app0)as original;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in original.
 pose(parts:=and_left _ _ _ (and_right _ _ _ original)).
 assert(old:derives K(nf Q(rn f n)(rn f C)))by(field parts).
 assert(type0:derives K(ty Q(rn f n)(rn f D)(rn f C)(srt(rn f(o 4)))))by(field parts).
 assert(run:derives K(read Q(rn f n)(rn f(o 6))(rn f(o 7))(rn f C)))by(field parts).
 apply and_intro;[exact shape|apply and_intro;[field parts|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact run];same.
 - eapply(ArithmeticTypedSourceProductTyping.expose K Q(rn f n)(rn f D)(Var 1)(Var 0)(rn f(o 4))(rn f(o 5))).
   + pose proof(m _ check)as mk;rewrite conditions_rename in mk;exact mk.
   + eapply ArithmeticFactTransport.transport;[|exact old];same.
   + field parts.
   + eapply ArithmeticFactTransport.transport;[|exact type0];same.
Qed.
Lemma open_result G P n D x B t h C j A (paid:derives G(result P n D x B t h C j))
 (go:forall J f L H,mv G J f->derives J(data(rename_parameters f P)(rn f n)(rn f D)(rn f x)(rn f B)(rn f t)(rn f h)(rn f C)(rn f j)L H)->derives J(rename_formula f A)):derives G A.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact paid];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End ArithmeticDevelopedCallerFormation.
Print Assumptions ArithmeticDevelopedCallerFormation.at_call.
