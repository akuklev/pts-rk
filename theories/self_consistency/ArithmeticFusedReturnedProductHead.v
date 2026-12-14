(** A read returning a product pays for its own counted head path. Retain
    both standard component paths as well as the reads in the same checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedFacts ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticStandardBounds ArithmeticStandardProgram ArithmeticStandardChainSyntax
 ArithmeticReadbackCommonChain ArithmeticReadbackStandardModels ArithmeticReadbackStandardModelSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticStandardViews ArithmeticBinaryConstructors ArithmeticFusedSymbolicClassifierHead ArithmeticFusedFixedHeadRead ArithmeticFusedCalleeReturnedScripts
 ArithmeticCapturedBetaEndpoint ArithmeticHeadPathProgram.
Module ArithmeticFusedReturnedProductHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation packet:=ArithmeticFusedCalleeReturnedScripts.packet.
Local Abbreviation sd:=ArithmeticStandardProgram.fact. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation obs:=ArithmeticFusedSymbolicClassifierHead.observation. Local Abbreviation left:=ArithmeticFusedSymbolicClassifierHead.left.
Local Abbreviation right:=ArithmeticFusedSymbolicClassifierHead.right. Local Abbreviation count:=ArithmeticFusedSymbolicClassifierHead.count.
Local Abbreviation seed Q:=(ArithmeticReadbackCommonChain.seed(syntax_bound Q)(normal_bound Q)(syntax_table Q)(normal_table Q)).
Local Abbreviation limit Q:=(ArithmeticStandardBounds.limit(normal_bound Q)).

Definition counted G Q n t d u X (mq:derives G(conditions Q))(rd:derives G(read Q n t d u))
 (go:forall J f W H S0 j,mv G J f->derives J(chain(rn f(syntax_bound Q))(rn f(normal_bound Q))W W(rn f(syntax_table Q))(rn f(normal_table Q))H S0)->
 derives J(Le j(rn f d))->derives J(sd W S0(rn f n)(rn f t)j(rn f u))->derives J(rename_formula f X)):derives G X.
Proof.
 pose(package:=ArithmeticReadbackStandardModels.construct G(seed Q)true n t d u(normal_model _ _ mq)rd).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3);[|exact package]. unfold raise.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(ArithmeticReadbackStandardModelSyntax.storage(seed Q)) A);
 pose(J:=A::C);pose(f:=fun i=>3+i);pose(p:=here C A) end.
 pose(Q1:=rename_parameters f Q);pose(m1:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 pose(machine:=and_left _ _ _ p).
 assert(ch:derives J(chain(syntax_bound Q1)(normal_bound Q1)(limit Q1)(limit Q1)(syntax_table Q1)(normal_table Q1)(Var 2)(Var 1))).
 {apply and_intro;[exact(original_model _ _ m1)|apply and_intro;[exact(normal_model _ _ m1)|apply and_intro;[exact(and_left _ _ _ machine)|exact(and_left _ _ _ (and_right _ _ _ machine))]]]. }
 eapply ex_elim;[exact(and_right _ _ _ p)|].
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match goal with |-derives (?A::?C) _=>pose(m2:=ArithmeticSourceModelWitnesses.under_binder J A);pose(J2:=A::C);pose(seen:=here C A)end.
 pose(g:=fun i=>Datatypes.S(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m m2).
 pose proof(m2 _ ch)as c;rewrite ArithmeticStandardChainSyntax.chain_rename in c.
 unfold Q1,rename_parameters in c;cbn[map_parameters syntax_bound normal_bound syntax_table normal_table]in c;rewrite !rename_term_comp in c.
 eapply(go _ g (rn Datatypes.S(limit Q1))(Var 3)(Var 2)(Var 0)both c).
 - assert(bd:derives J2(Le(Var 0)(rn Datatypes.S(rn f d))))by exact(and_left _ _ _ seen);rewrite rename_term_comp in bd;exact bd.
 - change(derives J2 (sd (rn Datatypes.S(limit Q1))(Var 2)(rn g n)(rn g t)(Var 0)(rn g u))).
   assert(red:derives J2 (sd (rn Datatypes.S(limit Q1))(Var 2)(rn Datatypes.S(rn f n))(rn Datatypes.S(rn f t))(Var 0)(rn Datatypes.S(rn f u))))by exact(and_right _ _ _ (and_right _ _ _ seen)).
   rewrite !rename_term_comp in red;exact red.
Qed.

Definition expose G Q W H S0 n t d a b j X (mq:derives G(conditions Q))
 (ch:derives G(chain(syntax_bound Q)(normal_bound Q)W W(syntax_table Q)(normal_table Q)H S0))
 (bd:derives G(Le j d))(red:derives G(sd W S0 n t j(pi a b)))(rd:derives G(read Q n t d(pi a b)))
 (go:forall J f (h:obs J(rn f n)(rn f t)(rn f a)(rn f b)(rn f d)),mv G J f->
 derives J(packet(rename_parameters f Q)(rn f n)(left _ _ _ _ _ _ h)(right _ _ _ _ _ _ h)(rn f a)(rn f b)(count _ _ _ _ _ _ h)(rn f d))->
 derives J(rename_formula f X)):derives G X.
Proof.
 pose(view:=ArithmeticStandardViews.node_view G ArithmeticBinaryConstructors.PiNode W S0 W H n t j a b(ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ ch)red).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5);[|exact view]. unfold raise.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G W A);pose(J:=A::C);pose(r:=here C A)end.
 pose(f:=fun i=>5+i). pose(Q1:=rename_parameters f Q). pose proof(m _ ch)as chain1;rewrite ArithmeticStandardChainSyntax.chain_rename in chain1.
 pose(price:=left_equality _ _ _ _ (and_left _ _ _ r)(m _ bd)).
 pose(edge:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
 pose(h:=ArithmeticFusedSymbolicClassifierHead.Head J(rn f n)(rn f t)(rn f a)(rn f b)(rn f d)(syntax_bound Q1)(normal_bound Q1)(rn f W)(rn f W)
 (syntax_table Q1)(normal_table Q1)(rn f H)(rn f S0)chain1(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)price edge(and_left _ _ _ (and_right _ _ _ r))(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))).
 eapply(go J f h m).
 pose proof(m _ rd)as read1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in read1.
 eapply(ArithmeticFusedFixedHeadRead.at_path J Q1(syntax_bound Q1)(syntax_table Q1)(normal_bound Q1)(normal_table Q1)(rn f W)(rn f H)(rn f n)(rn f t)(Var 2)(Var 4)(Var 3)(rn f d)(rn f a)(rn f b)).
 - lift m mq conditions_rename.
 - exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ chain1).
 - exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ chain1).
 - exact(ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ chain1).
 - exact edge.
 - exact read1.
Qed.
Definition use G Q n t d a b X:=forall J f W N P Z R T H S0 L U ct i j,mv G J f->
 derives J(chain W N P Z R T H S0)->derives J(Le(Add ct(Add i j))(rn f d))->
 derives J(ArithmeticHeadPathProgram.fact P H(rn f n)(rn f t)ct(pi L U))->
 derives J(sd Z S0(rn f n)L i(rn f a))->derives J(sd Z S0(Succ(rn f n))U j(rn f b))->
 derives J(packet(rename_parameters f Q)(rn f n)L U(rn f a)(rn f b)ct(rn f d))->derives J(rename_formula f X).
Theorem from_read G Q n t d a b X (mq:derives G(conditions Q))(rd:derives G(read Q n t d(pi a b)))(go:use G Q n t d a b X):derives G X.
Proof.
 eapply(counted G Q n t d(pi a b)X mq rd);intros J f W H S0 j m ch size red.
 rewrite ArithmeticBinaryConstructors.binary_rename in red.
 pose proof(m _ rd)as rd1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rd1.
 eapply(expose J(rename_parameters f Q)W H S0(rn f n)(rn f t)(rn f d)(rn f a)(rn f b)j _
 ltac:(lift m mq conditions_rename)ch size red rd1).
 intros K g h more both;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 destruct h as [W1 N1 P1 S1 R1 T1 H1 D1 ch1 L U ct i j1 size1 edge le ri].
 cbn[left right count]in both;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in both.
 rewrite !rename_term_comp in size1;rewrite !rename_term_comp in edge;rewrite !rename_term_comp in le;rewrite !rename_term_comp in ri.
 exact(go K (fun i=>g(f i))W1 N1 P1 S1 R1 T1 H1 D1 L U ct i j1 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more) ch1 size1 edge le ri both).
Qed.
End ArithmeticFusedReturnedProductHead.
Print Assumptions ArithmeticFusedReturnedProductHead.counted.
Print Assumptions ArithmeticFusedReturnedProductHead.expose.
Print Assumptions ArithmeticFusedReturnedProductHead.from_read.
