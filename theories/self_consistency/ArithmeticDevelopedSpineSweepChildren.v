(** Instantiate the signed function's induction hypothesis at its concrete
    child transition, including when the enclosing application contracts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticRankedRedexProgram ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticLiftedPassAgreementNodes
 ArithmeticDevelopedSpineSweepDemand ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSpineSweepChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation app:=(binary TApp).
Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid. Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge.
Local Abbreviation line:=ArithmeticDevelopedSpineSweepDemand.line. Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation kind:=ArithmeticLiftedPassAgreementNodes.app.
Local Abbreviation fn:=ArithmeticLiftedPassProgram.function. Local Abbreviation mark:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation out:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Ltac distinct E:=solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Theorem children G R e f T l uf ux bl br k y b X
 (tab:derives G(tables(grid e)))(parent:derives G(edge e(app uf ux)(tag k bl br)y b))(prior:derives G(line R e f T l uf bl))
 (go:forall J z bit s,mv G J z->(forall i,i<ArithmeticLiftedPassProgram.arity(kind bit)->derives J(Le(s i)(rn z(e 24))))->
 derives J(Eq(out(kind bit)s)(rn z y))->derives J(Eq(label(kind bit)s)(rn z b))->derives J(obs(grid(rr z e))(kind bit)s)->
 derives J(edge(rr z e)(rn z uf)(rn z bl)(fn(kind bit)s)(mark(kind bit)s))->derives J(edge(rr z e)(rn z ux)(rn z br)(s 8)(s 10))->
 derives J(result R(rr z e)(rn z f)(rn z T)(rn z l)(rn z uf)(rn z bl)(fn(kind bit)s)(mark(kind bit)s))->derives J(rename_formula z X)):derives G X.
Proof.
 eapply(ArithmeticLiftedPassCases.invert_bounded G(grid e)(e 30)(app uf ux)(tag k bl br)y b X tab parent).
 intros J z ext v s bd en et el eu ea data;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct v as [[]|[]|head|];try solve[distinct et].
 all:pose(first:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);pose(second:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et);
 pose(marks:=ArithmeticPairDeductions.second _ _ _ _ _ el);pose(left_mark:=ArithmeticPairDeductions.first _ _ _ _ _ marks);pose(right_mark:=ArithmeticPairDeductions.second _ _ _ _ _ marks).
 1:pose(bit:=Some head). 2:pose(bit:=@None ArithmeticWorkerBodyParallelProgram.rigid_shape).
 1:pose(right:=and_right _ _ _ data). 2:pose(right:=and_left _ _ _ (and_right _ _ _ data)).
 all:pose(left:=and_left _ _ _ data);
 assert(lhs:derives J(edge(rr z e)(rn z uf)(rn z bl)(fn(kind bit)s)(mark(kind bit)s)))by
 (eapply ArithmeticFactTransport.transport;[|exact left];repeat first[split|exact tt|apply eq_reflexivity|assumption]);
 assert(rhs:derives J(edge(rr z e)(rn z ux)(rn z br)(s 8)(s 10)))by
 (eapply ArithmeticFactTransport.transport;[|exact right];repeat first[split|exact tt|apply eq_reflexivity|assumption]);
 pose proof(ext _ prior)as ih;rewrite ArithmeticDevelopedSpineSweepDemand.line_ren in ih;
 exact(go J z bit s ext bd eu ea data lhs rhs(ArithmeticDevelopedSpineSweepDemand.use J R(rr z e)_ _ _ _ _ _ _ ih lhs)).
Qed.
End ArithmeticDevelopedSpineSweepChildren.
Print Assumptions ArithmeticDevelopedSpineSweepChildren.children.
