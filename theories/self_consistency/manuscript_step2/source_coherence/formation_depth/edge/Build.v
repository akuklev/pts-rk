(** Replay the literal original clauses and certify the height of the
    three generated nodes on the same proof codes. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptFormationEdge Require Import ProductEdge Actions.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticCallTowerHeights ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma list_height xs:height(codes xs)=fold_right ArithmeticCallTowerHeights.pair_height 26(map height xs).
Proof. induction xs;[reflexivity|cbn[codes fold_right map];rewrite ArithmeticCallTowerHeights.pair_height_exact,IHxs;reflexivity]. Qed.
Local Ltac syntax_height:=
 cbn [request fst snd out values cons_fields cons_result tree_fields ProductEdge.proof product_code reflexive_code node key
      sym_args prod_args refl_args back forward same body dom];
 unfold ej,tj,binary,unary,atom;
 repeat first[rewrite ArithmeticCallTowerHeights.call_height|rewrite ArithmeticCallTowerHeights.pair_height_exact|
 rewrite list_height|progress cbn[fold_right map]|rewrite ArithmeticCallTowerHeights.numeral_height];
 vm_compute;lia.
Lemma registers_height l:height(codes(values l Var))<=512.
Proof. destruct l;syntax_height. Qed.
Lemma head_height l:height(request(out l Var))<=512.
Proof. destruct l;syntax_height. Qed.
Definition room B:=it 512 B.
Lemma input_price G v B t (b:Workspace.small G v B)(h:height t<=512):derives G(Le(subst_term v t)(room B)).
Proof. eapply transitive;[apply expression_bound,b|apply height_monotone,h]. Qed.
Theorem install G Q S v B l (M:derives G(model Q S(Succ Q)))(b:Workspace.small G v B)(space:derives G(Le(room B)Q))
 (ins:facts G Q S(needs l v)):derives G(ask S Q(out l v)).
Proof.
 eapply(ArithmeticGroundClauseConstruction.original_instance G (clause l)(slot l) Q S (regs(values l v))(request(out l v))).
 - destruct l;reflexivity.
 - exact M.
 - intros i _. eapply transitive;[apply RuleStorage.component|];eapply transitive;[|exact space].
   rewrite <-Actions.regs_sub;apply input_price;[exact b|apply registers_height].
 - rewrite head;apply eq_reflexivity.
 - destruct l;apply eq_reflexivity.
 - rewrite children;apply CostProgram.values,ins.
 - eapply transitive;[|exact space];rewrite <-Actions.out_sub;apply input_price;[exact b|apply head_height].
Qed.
Local Opaque fact node key ej tj binary unary codes.
Local Ltac store l v M b space:=
 lazymatch type of M with derives ?G(model ?Q ?S _) =>
 let row:=fresh "row" in assert(row:derives G (ask S Q (out l v)))by
   (eapply(install _ _ _ _ _ l M b space);cbn[needs facts];repeat first[assumption|exact tt|split]) end.
Theorem raw G Q S v B (M:derives G(model Q S(Succ Q)))(b:Workspace.small G v B)(space:derives G(Le(room B)Q))
 (gd:facts G Q S(guards v))(mx:facts G Q S(grade v))(src:facts G Q S(proofs v)):
 derives G(fact S(Succ Q)Tree[ProductEdge.proof v;back v]).
Proof.
 destruct gd as [hn [cx [A [A' [bb [ag [bg [sn _]]]]]]]].
 destruct mx as [mg [maximum _]]. destruct src as [domain [cod _]].
 store ProductEdge.extend v M b space. store body_sort v M b space. store left_pi v M b space.
 store right_pi v M b space. store max_sort v M b space.
 store refl_rule v M b space. store product_rule v M b space. store sym_rule v M b space.
 store empty v M b space. store body_child v M b space. store refl_tree v M b space.
 store right_child v M b space. store both_children v M b space. store product_tree v M b space.
 store product_child v M b space. store reverse_tree v M b space. assumption.
Qed.
Definition level n t:=Nat.iter n Succ t.
Theorem measured G Q S V H B v h k (M:derives G(model Q S(Succ Q)))(D:derives G(Depth.model V H))
 (b:Workspace.small G v B)(space:derives G(Le(room B)Q))(dspace:derives G(Le(Workspace.price(room B))V))
 (gd:facts G Q S(guards v))(mx:facts G Q S(grade v))(src:facts G Q S(proofs v))
 (pd:derives G(Depth.tree V H(v 13)h))(cd:derives G(Depth.tree V H(v 14)k))
 (dh:derives G(Le h(v 15)))(dk:derives G(Le k(v 15))):
 derives G(And(fact S(Succ Q)Tree[ProductEdge.proof v;back v])(Depth.tree V H(ProductEdge.proof v)(level 3(v 15)))).
Proof.
 apply and_intro;[exact(raw _ _ _ _ _ M b space gd mx src)|].
 assert(fit:forall l,derives G(Le(request(out l v))(room B))).
 { intro l;rewrite <-Actions.out_sub;apply input_price;[exact b|apply head_height]. }
 assert(node_fit:forall l,derives G(Le(nth 0(snd(out l v))Zero)(room B))).
 { intro l;eapply transitive;[apply ArithmeticCallBounds.call_field|exact(fit l)]. }
 assert(level_fit:forall n,n<=3->derives G(Le(level n(v 15))(room B))).
 { intros [|[|[|[|n]]]] ok;try lia;[exact(input_price _ _ _ (Var 15)b ltac:(cbn;lia))|
 exact(input_price _ _ _ (Succ(Var 15))b ltac:(cbn;lia))|
 exact(input_price _ _ _ (Succ(Succ(Var 15)))b ltac:(cbn;lia))|
 exact(input_price _ _ _ (Succ(Succ(Succ(Var 15))))b ltac:(cbn;lia))]. }
 assert(cr:derives G(Depth.tree V H(reflexive_code v)(level 1(v 15)))).
 { eapply(Construct.node _ _ _ _ _ _ _ _ D dspace (level_fit 1 ltac:(lia)) (node_fit refl_tree)).
   intros [|[|i]] t e;try discriminate;injection e as e;subst.
   apply(DepthView.put _ _ _ _ _ k);[apply ArithmeticSuccessorDeductions.successor_monotone,dk|exact cd]. }
 assert(pr:derives G(Depth.tree V H(product_code v)(level 2(v 15)))).
 { eapply(Construct.node _ _ _ _ _ _ _ _ D dspace (level_fit 2 ltac:(lia)) (node_fit product_tree)).
   intros [|[|[|i]]] t e;try discriminate;injection e as e;subst.
   - apply(DepthView.put _ _ _ _ _ h);[apply successor_right,ArithmeticSuccessorDeductions.successor_monotone,dh|exact pd].
   - eapply DepthView.put;[apply reflexive|exact cr]. }
 eapply(Construct.node _ _ _ _ _ _ _ _ D dspace (level_fit 3 ltac:(lia)) (node_fit reverse_tree)).
 intros [|[|i]] t e;try discriminate;injection e as e;subst;eapply DepthView.put;[apply reflexive|exact pr].
Qed.
Print Assumptions raw.
Print Assumptions measured.
