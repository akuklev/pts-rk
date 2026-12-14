(** Recover both selected child sites of a physical typing application.
    Parent erasure and scope suffice for both child erasures and scopes. *)
From ManuscriptSourceSix Require Export SelectedTags PhysicalCongruence.
From ManuscriptArithmeticDecoration Require Import SubjectTags TagPackets RuleStorage Storage.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticScopeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi). Local Abbreviation sel:=SignedFamily.selected.
Local Abbreviation act:=SignedFamily.act.
Lemma decompose G S H W R n f u y Z
 (M:derives G(TypingProgram.model S R(Succ W)H))(O:derives G(model W R(Succ W)))
 (parent:derives G(erases S H n(ap f u)y))(scoped:derives G(fact R(Succ W)Scope[n;y]))
 (use:forall J j,extends G J j->forall x z,
 derives J(erases(rn j S)(rn j H)(rn j n)(rn j f)x)->derives J(erases(rn j S)(rn j H)(rn j n)(rn j u)z)->
 derives J(fact(rn j R)(Succ(rn j W))Scope[rn j n;x])->derives J(fact(rn j R)(Succ(rn j W))Scope[rn j n;z])->
 derives J(Eq(ap x z)(rn j y))->derives J(rename_formula j Z)):derives G Z.
Proof.
 eapply(inspect_shape G S R(Succ W)H n eapp(SignedRows.regs[Zero;f;u])y _ M parent).
 intros J j a mv N I Y [C _];pose proof(mv _ O)as raw;rewrite model_rename in raw.
 pose proof(mv _ scoped)as sc;rewrite fact_rename in sc.
 pose(l:=ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ I).
 pose(r:=ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ I).
 pose(p:=ArithmeticScopeViews.node_children J ArithmeticBinaryConstructors.AppNode (rn j W)(rn j R)(rn j n)(a 3)(a 4) raw
   (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ Y) sc)).
 exact(use J j mv (a 3)(a 4)(transport_input _ _ _ _ _ _ _ _ N l(C 0 _ _ eq_refl))
 (transport_input _ _ _ _ _ _ _ _ N r(C 1 _ _ eq_refl))(and_left _ _ _ p)(and_right _ _ _ p)Y).
Qed.
Definition args d C f u A B T p q F h U j:=SignedRows.regs[tj d C(ap f u)T;d;C;A;B;f;u;p;q;F;h;U;j].
Definition typed_site e t A c x h:=And(fact(e 1)(Succ(e 0))Tree[c;tj(e 8)(e 9)t A])(TagPackets.ready_formula(e 0)(e 2)c x h).
Lemma site_ren e t A c x h f:rename_formula f(typed_site e t A c x h)=typed_site(act(rn f)e)(rn f t)(rn f A)(rn f c)(rn f x)(rn f h).
Proof. unfold typed_site;cbn[rename_formula];rewrite fact_rename,formula_ren;cbn[map];rewrite ArithmeticTypedSourceTreeViews.tj_rename;reflexivity. Qed.
Theorem at_node G Q R Tag S H W O n d C f u A B T p q F h U j X marks y Z
 (e:=SignedRows.regs[Q;R;Tag;S;H;O;Succ W;n;d;C])(a:=args d C f u A B T p q F h U j)
 (root:=node application_case a)
 (joint:derives G(TypingProgram.model S O(Succ W)H))(raw:derives G(model W O(Succ W)))
 (original:derives G(model Q R(Succ Q)))(tags:derives G(SubjectTags.model(ceiling Q)Tag))
 (left:derives G(ready_formula Q Tag p F h))(right:derives G(ready_formula Q Tag q U j))
 (children:derives G(fact R(Succ Q)Children[codes[p;q];codes[tj d C f(pi A B);tj d C u A]]))
 (parent:derives G(sel e(ap f u)(occ T root X marks y)))
 (use:forall J z,extends G J z->forall b t,
 derives J(sel(act(rn z)e)(rn z f)(occ(rn z(pi A B))(rn z p)(rn z F)(rn z h)b))->
 derives J(sel(act(rn z)e)(rn z u)(occ(rn z A)(rn z q)(rn z U)(rn z j)t))->
 derives J(Eq(rn z X)(ap(rn z F)(rn z U)))->derives J(Eq(rn z marks)(ap(rn z h)(rn z j)))->
 derives J(Eq(ap b t)(rn z y))->derives J(rename_formula z Z)):derives G Z.
Proof.
 pose(R0:=and_left _ _ _ parent).
 pose(P:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ parent))).
 pose(B0:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 R0)).
 pose(L:=LeafOccurrence.evidence_of _ _ _ _ _ _ left);pose(U0:=LeafOccurrence.evidence_of _ _ _ _ _ _ right).
 pose(shape:=SelectedTags.physical G Q Tag application_case a X marks tags B0 (L,U0) P).
 pose(kids:=SignedChildren.physical G Q R [p;q][tj d C f(pi A B);tj d C u A]).
 pose(one:=and_intro _ _ _ (kids 0 eq_refl ltac:(cbn;lia) original children)left).
 pose(two:=and_intro _ _ _ (kids 1 eq_refl ltac:(cbn;lia) original children)right).
 eapply(decompose G S H W O n F U y Z joint raw (PhysicalCongruence.at_shape _ _ _ _ _ parent (and_left _ _ _ shape)) (SignedSteps.scopes _ _ _ _ parent)).
 intros J z mv b t eb et sb st endpoint.
 pose proof(mv (typed_site e f(pi A B)p F h)one)as l;pose proof(mv(typed_site e u A q U j)two)as r;rewrite site_ren in l,r.
 pose proof(mv _ (and_left _ _ _ shape))as x;pose proof(mv _ (and_right _ _ _ shape))as m.
 change(derives J(Eq(rn z X)(rn z(ap F U))))in x;change(derives J(Eq(rn z marks)(rn z(ap h j))))in m;rewrite ArithmeticBinaryConstructors.binary_rename in x,m.
 apply(use J z mv b t);[| |exact x|exact m|exact endpoint].
 - exact(and_intro _ _ _ (and_left _ _ _ l)(and_intro _ _ _ (and_right _ _ _ l)(and_intro _ _ _ eb sb))).
 - exact(and_intro _ _ _ (and_left _ _ _ r)(and_intro _ _ _ (and_right _ _ _ r)(and_intro _ _ _ et st))).
Qed.
Print Assumptions decompose.
Print Assumptions at_node.

From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules.
Definition code d C f u A B T p q:=node application_case(args d C f u A B T p q Zero Zero Zero Zero).
Lemma code_ren d C f u A B T p q z:rn z(code d C f u A B T p q)=
 code(rn z d)(rn z C)(rn z f)(rn z u)(rn z A)(rn z B)(rn z T)(rn z p)(rn z q).
Proof.
 unfold code;rewrite TagInductionRules.node_ren;unfold node.
 reflexivity.
Qed.
Theorem from_original G Q R Tag S H W O n d C f u A B T p q X marks y Z
 (e:=SignedRows.regs[Q;R;Tag;S;H;O;Succ W;n;d;C])
 (joint:derives G(TypingProgram.model S O(Succ W)H))(raw:derives G(model W O(Succ W)))
 (original:derives G(model Q R(Succ Q)))(tags:derives G(SubjectTags.model(ceiling Q)Tag))
 (children:derives G(fact R(Succ Q)Children[codes[p;q];codes[tj d C f(pi A B);tj d C u A]]))
 (parent:derives G(sel e(ap f u)(occ T(code d C f u A B T p q)X marks y)))
 (use:forall J z,extends G J z->forall F h U j b t,
 derives J(sel(act(rn z)e)(rn z f)(occ(rn z(pi A B))(rn z p)F h b))->
 derives J(sel(act(rn z)e)(rn z u)(occ(rn z A)(rn z q)U j t))->
 derives J(Eq(rn z X)(ap F U))->derives J(Eq(rn z marks)(ap h j))->
 derives J(Eq(ap b t)(rn z y))->derives J(rename_formula z Z)):derives G Z.
Proof.
 pose(kids:=SignedChildren.physical G Q R [p;q][tj d C f(pi A B);tj d C u A]).
 pose(left:=TagInduction.typing _ _ _ _ _ _ _ _ _ original tags(kids 0 eq_refl ltac:(cbn;lia) original children)).
 pose(right:=TagInduction.typing _ _ _ _ _ _ _ _ _ original tags(kids 1 eq_refl ltac:(cbn;lia) original children)).
 eapply(TagInductionRules.two _ _ _ _ _ _ left right);intros J z mv F h U j l r.
 pose proof(mv _ joint)as M;rewrite TypingViews.model_ren in M.
 pose proof(mv _ raw)as O0;rewrite model_rename in O0.
 pose proof(mv _ original)as R0;rewrite model_rename in R0.
 pose proof(mv _ tags)as T0;rewrite TagInductionRules.model_ren in T0.
 pose proof(mv _ children)as K;rewrite fact_rename in K;cbn[map]in K;
 rewrite !ArithmeticTypedSourceApplicationRules.codes_rename in K;cbn[map]in K;
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in K.
 pose proof(mv _ parent)as P;rewrite SignedFamily.sel_ren in P;unfold map_site in P;cbn[classifier proof full SignedFamily.marks erased]in P;
 rewrite code_ren,ArithmeticBinaryConstructors.binary_rename in P.
 eapply(at_node J (rn z Q)(rn z R)(rn z Tag)(rn z S)(rn z H)(rn z W)(rn z O)(rn z n)(rn z d)(rn z C)
 (rn z f)(rn z u)(rn z A)(rn z B)(rn z T)(rn z p)(rn z q) F h U j (rn z X)(rn z marks)(rn z y) _ M O0 R0 T0
 (LeafOccurrence.formula_of _ _ _ _ _ _ l)(LeafOccurrence.formula_of _ _ _ _ _ _ r) K P).
 intros J' g more b t first second Xeq Heq Yeq;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 assert(both:extends G J'(fun i=>g(z i)))by(intros V v;pose proof(more _ (mv _ v))as w;now rewrite ArithmeticDomainSyntax.rename_formula_comp in w).
 apply(use J' (fun i=>g(z i))both(rn g F)(rn g h)(rn g U)(rn g j)b t).
 all: try solve [rewrite !rename_term_comp in Xeq;exact Xeq | rewrite !rename_term_comp in Heq;exact Heq |rewrite !rename_term_comp in Yeq;exact Yeq].
 all: unfold SignedFamily.selected,SignedFamily.act,e,SignedRows.regs in first,second|-*;cbn[nth classifier proof SignedFamily.full SignedFamily.marks erased]in first,second|-*.
 all: repeat rewrite ArithmeticBinaryConstructors.binary_rename in first;repeat rewrite rename_term_comp in first.
 all: repeat rewrite ArithmeticBinaryConstructors.binary_rename in second;repeat rewrite rename_term_comp in second.
 all: cbn[rename_term]in first,second|-*;repeat rewrite rename_term_comp in first;repeat rewrite rename_term_comp in second.
 all: repeat rewrite ArithmeticBinaryConstructors.binary_rename;assumption.
Qed.
Print Assumptions from_original.
