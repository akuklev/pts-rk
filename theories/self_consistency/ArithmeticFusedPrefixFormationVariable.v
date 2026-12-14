(** A selected variable has a product classifier throughout a retained
    prefix if its original declaration is a product. The new lookup may have
    any observed classifier. This rules out the selected functional variable
    as a sort-typed formation leaf at every binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticProjectedRawInput ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount ArithmeticOffsetContextData
 ArithmeticIndexOffset ArithmeticRankStampOffsetGrade ArithmeticTypedOffsetPrefix ArithmeticSelectedDeclarationTransport ArithmeticLookupFunctionality
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSelectedVariableClassifier ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticOriginalApplicationOccurrences ArithmeticLambdaCallOrigin ArithmeticSelectedProductRoot ArithmeticRankStampNodes ArithmeticFactTransport
 ArithmeticFreshProductGrades ArithmeticAdditionOrder ArithmeticTypingOffsetOrigin ArithmeticRankedLookupInterfaces
 ArithmeticFusedFutureEntry ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct.
Module ArithmeticFusedPrefixFormationVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation base:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation parts:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation prefixes:=ArithmeticSelectedStampWitness.prefixes.
Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation look W R D i t:=(fact R (Succ W) Lookup [D;i;t]).
Module Import O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Import EAProofTactics.ProjectField.
Import EAProofTactics.TransportLift.

Lemma same_lookup G W R V S D i T U (mr:derives G(model W R(Succ W)))(ms:derives G(model V S(Succ V)))
 (left:derives G(look W R D i T))(right:derives G(look V S D i U)):derives G(Eq T U).
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G (Add W V));intros J g H m mh.
 pose(l:=ArithmeticModelCarrier.original_fact J (rn g W)(Add(rn g W)(rn g V))(rn g R)H Lookup [rn g D;rn g i;rn g T]
   (ArithmeticAdditionCancellation.extend_right _ _ _)ltac:(lift m mr model_rename)mh ltac:(lift m left fact_rename)).
 pose(r:=ArithmeticModelCarrier.original_fact J (rn g V)(Add(rn g W)(rn g V))(rn g S)H Lookup [rn g D;rn g i;rn g U]
   (ArithmeticDigitBounds.extend_left _ _ _)ltac:(lift m ms model_rename)mh ltac:(lift m right fact_rename)).
 exact(ArithmeticLookupFunctionality.lookup_unique _ _ _ _ _ _ _ mh l r).
Qed.

Lemma inserted_offset G F W R n D k E i j U V h T
 (mf:derives G(cfg F))(mr:derives G(model W R(Succ W)))
 (ins:derives G(ArithmeticOffsetContextData.insertion (O.insert_table F)(Succ(O.context_bound F))n D k E))
 (old:derives G(look (O.src_bound F)(O.src_original F)D i(pi U V)))
 (well:derives G(ty(base F)n D(pi U V)(srt h)))
 (index:derives G(ArithmeticIndexOffset.offset k(O.amount F)i j))
 (observed:derives G(look W R E j T)):derives G(ArithmeticTypingOffsetOrigin.offset F k(O.amount F)(pi U V)T).
Proof.
 pose(cert:=ArithmeticTypingOffsetCarrier.subject_offset G F n D(pi U V)(srt h)k mf
    (ArithmeticTypingOffsetTransport.cutoff _ _ _ _ _ _ mf ins)well).
 eapply(ArithmeticRankStampOffsetGrade.expose G F n k(pi U V)_ cert);intros J g m u action.
 rewrite ArithmeticBinaryConstructors.binary_rename in action.
 pose(Fj:=O.rename_parameters g F). pose(mj:=ltac:(lift m mf ArithmeticTypingOffsetSetup.conditions_rename):derives J(cfg Fj)).
 pose proof(m _ old)as old1;rewrite fact_rename in old1;cbn [map] in old1;rewrite ArithmeticBinaryConstructors.binary_rename in old1.
 pose(lk:=ArithmeticTypingOffsetTransport.lookup_transport J Fj (rn g n)(rn g D)(rn g k)(rn g E)(rn g i)(pi(rn g U)(rn g V))u(rn g j)
   mj ltac:(lift m ins ArithmeticOffsetContextData.insertion_rename)old1 action ltac:(lift m index ArithmeticIndexOffset.offset_rename)).
 pose(eq0:=same_lookup J (rn g W)(rn g R)(O.out_bound Fj)(O.out_original Fj)(rn g E)(rn g j)(rn g T)u
   ltac:(lift m mr model_rename)(ArithmeticTypingOffsetModels.target_original _ _ mj)ltac:(lift m observed fact_rename)lk).
 rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticFactTransport.transport;[|exact action];repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact eq0].
Qed.

Theorem offset_at_prefix G F W R n D d E i U V h T (mf:derives G(cfg F))(mr:derives G(model W R(Succ W)))
 (depth:derives G(Le d(O.amount F)))(room:derives G(Le E(ArithmeticOffsetContextData.seed(O.contexts F))))
 (prefix:derives G(pre F n D d E))(old:derives G(look(O.src_bound F)(O.src_original F)D i(pi U V)))
 (well:derives G(ty(base F)n D(pi U V)(srt h)))(now:derives G(look W R E(Add i d)T)):derives G(ArithmeticTypingOffsetOrigin.offset F Zero d(pi U V)T).
Proof.
 eapply ex_elim;[exact(ArithmeticTypingOffsetReamount.construct G F d mf depth)|].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A)end.
 pose(F1:=ArithmeticTypingOffsetReamount.at_amount (O.rename_parameters Datatypes.S F)(shift_term d)(Var 0)).
 assert(m1:derives _ (cfg F1))by(eapply and_right;apply here).
 pose proof(m _ well)as w;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in w.
 pose proof(m _ old)as o;rewrite fact_rename in o;cbn [map] in o;rewrite ArithmeticBinaryConstructors.binary_rename in o.
 unfold shift_formula;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply(inserted_offset _ F1 (shift_term W)(shift_term R)(shift_term n)(shift_term D)Zero(shift_term E)(shift_term i)(Add(shift_term i)(shift_term d))
   (shift_term U)(shift_term V)(shift_term h)(shift_term T)m1 ltac:(lift m mr model_rename));[|exact o|exact w| |lift m now fact_rename].
 - eapply(ArithmeticTypedOffsetPrefix.realize _ F1);[exact m1|exact(ArithmeticTypingOffsetCarrier.typed_context _ F1 _ _ _ _ m1 w)|
    lift m prefix ArithmeticTypedOffsetPrefix.state_rename|exact(m _ room)].
 - apply or_right,and_intro;[apply zero|apply eq_reflexivity].
Qed.

Theorem observed_lookup G X n D U V c cv ca i cb j d E m f A B
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(decl:derives G(ArithmeticSelectedProductRoot.root(prefixes X)n D U V c cv ca i cb j))
 (prefix:derives G(pre(prefixes X) n D d E))(age:derives G(Eq(Add n d)m))
 (call:derives G(ty(obs X)m E f(pi A B)))(selected:derives G(look(syntax_bound(obs X))(syntax_table(obs X))E d(pi A B))):
 derives G(ArithmeticRankedLookupInterfaces.grades (ArithmeticFusedFutureEntry.readout(prefixes X))m E A B ca  i  cb  j ).
Proof.
 pose(F:=prefixes X). pose(P:=obs X). pose(family:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(mf:=and_left _ _ _ family).
 assert(depth:derives G(Le d(O.amount F))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply left_equality;[apply symmetry;exact age|]].
   eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 call)|field family]. }
 pose(room:=ArithmeticSelectedDeclarationTransport.enough _ _ _ _ family(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 call)).
 assert(lk:derives G(look(syntax_bound P)(syntax_table P)E(Add Zero d)(pi A B))).
 { eapply ArithmeticFactTransport.transport;[|exact selected];repeat first[split|apply eq_reflexivity|apply symmetry,ArithmeticAdditionOrder.left_zero|exact tt]. }
 pose(offset:=offset_at_prefix G F (syntax_bound P)(syntax_table P) n  D d E Zero U V c (pi A B)
   mf(original_model _ _ (and_left _ _ _ ready))depth room prefix ltac:(field decl)
   ltac:(field(and_left _ _ _ (and_right _ _ _ decl)))lk).
 eapply ArithmeticFusedPathDeclarationRootProduct.retime;[exact age|].
 exact(ArithmeticFusedPathDeclarationProductTransport.transport G F n D d E U V A B ca  i  cb  j 
   mf prefix depth room ltac:(field decl)offset).
Qed.

Theorem selected_offset G X p body U V l h r z d E name T
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(origin:derives G(ArithmeticLambdaCallOrigin.origin X p body U V l h r z))
 (prefix:derives G(pre(prefixes X)(Succ(p 0))(ctx p)d E))
 (value:derives G(fact(syntax_table(obs X))(Succ(syntax_bound(obs X)))Natural[name;d]))
 (judgment:derives G(ty(obs X)(Add(Succ(p 0))d)E(var name)T)):derives G(ArithmeticTypingOffsetOrigin.offset (prefixes X)Zero d(pi U V)T).
Proof.
 pose(F:=prefixes X). pose(P:=obs X). pose(mp:=and_left _ _ _ ready).
 pose(family:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(decl:=and_left _ _ _ origin).
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index G P (Add(Succ(p 0))d)E name d T mp value judgment)).
 assert(obs0:derives G(look(syntax_bound P)(syntax_table P)E(Add Zero d)T)).
 { eapply ArithmeticFactTransport.transport;[|exact lk];repeat first[split|apply eq_reflexivity|exact tt|
     apply symmetry,ArithmeticAdditionOrder.left_zero]. }
 eapply(offset_at_prefix G F (syntax_bound P)(syntax_table P)(Succ(p 0))(ctx p)d E Zero U V(p 4)T (and_left _ _ _ family)(original_model _ _ mp)).
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 judgment)|field family]].
 - eapply ArithmeticSelectedDeclarationTransport.enough;[exact family|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 judgment)].
 - exact prefix.
 - field decl.
 - field(and_left _ _ _ (and_right _ _ _ decl)).
 - exact obs0.
Qed.
Theorem selected G X p body U V l h r z d E name T
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(origin:derives G(ArithmeticLambdaCallOrigin.origin X p body U V l h r z))
 (prefix:derives G(pre(prefixes X)(Succ(p 0))(ctx p)d E))
 (value:derives G(fact(syntax_table(obs X))(Succ(syntax_bound(obs X)))Natural[name;d]))
 (judgment:derives G(ty(obs X)(Add(Succ(p 0))d)E(var name)T)):derives G(parts T).
Proof.
 pose(family:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.preserve G (prefixes X)Zero d(pi U V)T
   (and_left _ _ _ family)(selected_offset G X p body U V l h r z d E name T ready origin prefix value judgment)).
 exact(ArithmeticFusedPathDeclarationRecoveredProduct.put _ _ _ _ (eq_reflexivity _ _)).
Qed.

Theorem formed_product G X p body U V l h r z d E name A B
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(origin:derives G(ArithmeticLambdaCallOrigin.origin X p body U V l h r z))
 (prefix:derives G(pre(prefixes X)(Succ(p 0))(ctx p)d E))
 (value:derives G(fact(syntax_table(obs X))(Succ(syntax_bound(obs X)))Natural[name;d]))
 (judgment:derives G(ty(obs X)(Add(Succ(p 0))d)E(var name)(pi A B))):
 derives G(ArithmeticRankedLookupInterfaces.grades (ArithmeticFusedFutureEntry.readout (prefixes X))
  (Add(Succ(p 0))d)E A B(p 6)(p 7)(p 8)(p 9)).
Proof.
 pose(family:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(decl:=and_left _ _ _ origin).
 eapply(ArithmeticFusedPathDeclarationProductTransport.transport G (prefixes X)(Succ(p 0))(ctx p)d E U V A B(p 6)(p 7)(p 8)(p 9)
   (and_left _ _ _ family)prefix).
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 judgment)|field family]].
 - eapply ArithmeticSelectedDeclarationTransport.enough;[exact family|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 judgment)].
 - field decl.
 - exact(selected_offset G X p body U V l h r z d E name(pi A B)ready origin prefix value judgment).
Qed.

Theorem excludes_sort G X p body U V l h r z d E name c
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(origin:derives G(ArithmeticLambdaCallOrigin.origin X p body U V l h r z))
 (prefix:derives G(pre(prefixes X)(Succ(p 0))(ctx p)d E))
 (value:derives G(fact(syntax_table(obs X))(Succ(syntax_bound(obs X)))Natural[name;d]))
 (judgment:derives G(ty(obs X)(Add(Succ(p 0))d)E(var name)(srt c))):derives G Bot.
Proof.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G (srt c) _ (selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready origin prefix value judgment)).
 intros J g A B m eq0;rewrite ArithmeticArgumentPruning.unary_rename in eq0.
 eapply(ArithmeticTreeDeductions.unary_distinct J TSort TPi _ _ ltac:(discriminate));exact eq0.
Qed.
End ArithmeticFusedPrefixFormationVariable.
Print Assumptions ArithmeticFusedPrefixFormationVariable.selected.
Print Assumptions ArithmeticFusedPrefixFormationVariable.excludes_sort.
Print Assumptions ArithmeticFusedPrefixFormationVariable.formed_product.
Print Assumptions ArithmeticFusedPrefixFormationVariable.observed_lookup.
