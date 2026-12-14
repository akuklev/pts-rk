(** Both signed inductions for original application equality apply at the
    children extracted from arbitrary proofs of its two endpoints. *)
From ManuscriptSourceSix Require Export ApplicationParts.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation ap:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation sel:=SignedFamily.selected. Local Abbreviation full:=SignedFamily.full. Local Abbreviation label:=SignedFamily.marks.
Local Abbreviation er:=SignedFamily.erased. Local Abbreviation width:=SelectionBounds.width.
Lemma fields_ren e f u x h a b z:rename_formula z(ApplicationParts.fields e f u x h a b)=
 ApplicationParts.fields(act(rn z)e)(rn z f)(rn z u)(rn z x)(rn z h)(map_site(rn z)a)(map_site(rn z)b).
Proof. unfold ApplicationParts.fields;cbn[rename_formula];rewrite !sel_ren;reflexivity. Qed.
Local Ltac field1 P:=constr:(and_left _ _ _ P).
Local Ltac field2 P:=constr:(and_left _ _ _ (and_right _ _ _ P)).
Local Ltac shape P:=constr:(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ P))).
Lemma at_fields G e S H W R V K n d C f g u v c1 c2 fs gs us vs x y
 (F:=SignedGraft.ctx e S H R(Succ W)n d C)(B:=width(e 0)S)
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (operator:derives G(family F B c1 f g))(argument:derives G(family F B c2 u v))
 (L:derives G(sel F(ap f u)x))(D:derives G(sel F(ap g v)y))
 (left:derives G(ApplicationParts.fields F f u(full x)(label x)fs us))(right:derives G(ApplicationParts.fields F g v(full y)(label y)gs vs))
 (reserve:derives G(Le(Receiver.raw_width S)W))(space:derives G(Le(Receiver.width S)V)):
 derives G(answer(SignedGraft.ctx e V K R(Succ W)n d C)(Receiver.width S)(er x)(er y)).
Proof.
 let F1:=field1 left in let U1:=field2 left in let G1:=field1 right in let V1:=field2 right in
 let A:=shape left in let B:=shape right in
 eapply WrittenEndpoints.applications;[exact src|exact dst|exact raw|exact(PhysicalCongruence.at_shape _ _ _ _ _ L A)|
 exact(PhysicalCongruence.at_shape _ _ _ _ _ D B)|exact(SignedReflexivity.erasure _ _ _ _ F1)|
 exact(SignedReflexivity.erasure _ _ _ _ G1)|exact(SignedReflexivity.erasure _ _ _ _ U1)|exact(SignedReflexivity.erasure _ _ _ _ V1)|
 exact(SignedSteps.scopes _ _ _ _ U1)|exact(SignedSteps.scopes _ _ _ _ G1)|exact reserve|exact space|
 exact(SignedFamily.read _ _ _ _ _ _ _ _ operator(SelectionBounds.both _ _ _ _ _ _ F1 G1)F1 G1)|
 exact(SignedFamily.read _ _ _ _ _ _ _ _ argument(SelectionBounds.both _ _ _ _ _ _ U1 V1)U1 V1)].
Qed.
Lemma pieces G e S H W R n d C f u x (F:=SignedGraft.ctx e S H R(Succ W)n d C)
 (M:derives G(TypingProgram.model S R(Succ W)H))(O:derives G(model W R(Succ W)))
 (original:derives G(SignedOriginal.original F))(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (site:derives G(sel F(ap f u)x)):derives G(ApplicationParts.parts F f u(full x)(label x)).
Proof.
 destruct x;exact(ApplicationParts.from_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M O original tags site).
Qed.
Theorem tag14 G e S H W R V K n d C A B f g u v p q c1 c2 x y
 (F:=SignedGraft.ctx e S H R(Succ W)n d C)(lim:=width(e 0)S)
 (joint:derives G(TypingProgram.model S R(Succ W)H))(dest:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (original:derives G(SignedOriginal.original F))(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (children:derives G(SignedOriginal.kids F[p;q][ej d C f g(pi A B);ej d C u v A]))
 (operator:derives G(SignedGraft.claim F lim c1 p f g(pi A B)))(argument:derives G(SignedGraft.claim F lim c2 q u v A))
 (left:derives G(sel F(ap f u)x))(right:derives G(sel F(ap g v)y))
 (reserve:derives G(Le(Receiver.raw_width S)W))(space:derives G(Le(Receiver.width S)V)):
 derives G(answer(SignedGraft.ctx e V K R(Succ W)n d C)(Receiver.width S)(er x)(er y)).
Proof.
 pose(slot:=SignedChildren.physical G(e 0)(e 1)[p;q][ej d C f g(pi A B);ej d C u v A]).
 pose(op:=imp_elim _ _ _ operator(slot 0 eq_refl ltac:(cbn;lia) original children)).
 pose(arg:=imp_elim _ _ _ argument(slot 1 eq_refl ltac:(cbn;lia) original children)).
 pose(L:=pieces _ _ _ _ _ _ _ _ _ _ _ _ joint raw original tags left).
 pose(U:=pieces _ _ _ _ _ _ _ _ _ _ _ _ joint raw original tags right).
 eapply ApplicationParts.choose;[exact L|]. intros J z mv fs us first;rewrite answer_ren,Receiver.width_ren.
 pose proof(mv _ U)as lifted;rewrite ApplicationParts.parts_ren in lifted.
 eapply ApplicationParts.choose;[exact lifted|]. intros J' k mo gs vs second;rewrite answer_ren,Receiver.width_ren.
 pose(push:=fun P (h:derives G P)=>mo _ (mv _ h)).
 pose proof(push _ joint)as O;pose proof(push _ dest)as T;rewrite !TypingViews.model_ren in O,T.
 pose proof(push _ raw)as service;rewrite !model_rename in service.
 pose proof(push _ op)as fpath;pose proof(push _ arg)as apath;rewrite !family_ren in fpath,apath.
 pose proof(push _ left)as l;pose proof(push _ right)as r;rewrite !sel_ren,!ArithmeticBinaryConstructors.binary_rename in l,r.
 pose proof(mo _ first)as first';rewrite fields_ren in first'.
 pose proof(push _ reserve)as room;cbn[rename_formula]in room;unfold Receiver.raw_width,SignedApplication.base in room;rewrite !SignedSteps.price_ren in room.
 pose proof(push _ space)as large;cbn[rename_formula]in large;rewrite !Receiver.width_ren in large.
 eapply(at_fields J'(act(rn k)(act(rn z)e)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (map_site(rn k)(map_site(rn z)x))(map_site(rn k)(map_site(rn z)y)));
 [exact O|exact T|exact service|exact fpath|exact apath|exact l|exact r|exact first'|exact second|exact room|exact large].
Qed.
Print Assumptions tag14.
