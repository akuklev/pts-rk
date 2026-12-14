(** All arithmetic actions and both replay boards are picked internally.
    The input consists of original judgments, scope rows and their heights. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From ManuscriptMeasuredRebase Require Source Insertion Converted Endpoint Public Clock.
From ManuscriptChangedBinders Require Images Funding.
From ManuscriptFormationOperator Require Side.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPolynomialShift ArithmeticPolynomialShiftSyntax
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma image G z O R F n k t (raw:derives G(model O R(Succ O)))
 (target:derives G(model(Funding.source z)F(Succ(Funding.source z))))(nf:le G n(Workspace.price z))(tf:le G t(Workspace.price z))
 (cut:le G k n)(sc:derives G(row O R Scope[n;t])):
 derives G(ArithmeticPolynomialShiftSyntax.result(Funding.source z)F n k t).
Proof.
 pose(args:=fun i=>match i with O=>n|_=>t end).
 assert(fit:Workspace.small G args(Workspace.price z)).
 { intros [|i];[exact nf|exact tf]. }
 apply(ArithmeticPolynomialShift.construct _ _ _ _ _ _ _ _ raw target);[|exact cut|exact sc].
 change(Funding.source z)with(ArithmeticTermTowerBounds.iterate(256+256)z). rewrite ArithmeticTermTowerBounds.iterate_add.
 exact(Workspace.pay G(ArithmeticPolynomialShiftSyntax.capacity(Var 0)(Var 1))args(Workspace.price z)ltac:(vm_compute;lia)fit).
Qed.
Theorem at_intake G O R V H a d c h x t z cap F
 (D:Source.input G O R V H a d c h x t)(o:le G O(Funding.source z))(v:le G V(Funding.source z))
 (nf:le G(Succ(a 2))(Workspace.price z))(af:le G(a 9)(Workspace.price z))(cf:le G(a 4)(Workspace.price z))
 (xf:le G x(Workspace.price z))(tf:le G t(Workspace.price z))
 (raw:derives G(model(Funding.source z)F(Succ(Funding.source z))))
 (bh:le G(Insertion.ceiling a h)cap)(vh:le G(Converted.height a d)cap)
 (total:le G(Endpoint.fee a d h)cap)(size:le G cap z):
 derives G(Side.saved(Funding.middle z)(Endpoint.output a x t)(Endpoint.fee a d h)).
Proof.
 pose(old:=Source.raw _ _ _ _ _ _ _ _ _ _ _ D).
 pose(two:=ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero G(a 2))).
 pose(select:=fun n k t=>image G z O R F n k t old raw).
 pose(n0:=transitive _ _ _ _(successor_right _ _ _ (reflexive G(a 2)))nf).
 pose(dl:=select _ _ _ n0 af (zero _ _)(Source.old_scope _ _ _ _ _ _ _ _ _ _ _ D)).
 pose(dr:=select _ _ _ n0 cf (zero _ _)(Source.new_scope _ _ _ _ _ _ _ _ _ _ _ D)).
 pose(xl:=select _ _ _ nf xf two(Source.left_scope _ _ _ _ _ _ _ _ _ _ _ D)).
 pose(xr:=select _ _ _ nf tf two(Source.right_scope _ _ _ _ _ _ _ _ _ _ _ D)).
 assert(floor:le G(Workspace.price(Workspace.price z))(Funding.source z))by(apply reflexive).
 eapply(Images.open_all G(Funding.source z)F(a 2)(a 9)(a 4)x t (Workspace.price z) _ raw
  floor nf(and_intro _ _ _ dl dr)(and_intro _ _ _ xl xr)).
 intros J f m A1 C1 y u dd rows;rewrite Side.moved,Funding.middle_ren,Public.out_ren.
 pose proof(m _ raw)as dst;rewrite model_rename,Funding.source_ren in dst.
 rewrite Funding.source_ren in rows.
 pose proof(m _ o)as o1;pose proof(m _ v)as v1;cbn [rename_formula]in o1,v1;rewrite Funding.source_ren in o1,v1.
 exact(Source.from_images J _ _ _ _ _ _ (act f a) _ _ _ _ _ A1 C1 y u dd _ _ _
   (Source.move _ _ _ _ _ _ _ _ _ _ _ _ _ m D)o1 v1
   dst rows(m _ bh)(m _ vh)(m _ total)(Funding.boards _ _ _ (m _ size))).
Qed.
Theorem from_original G O R V H a d c h x t z cap
 (D:Source.input G O R V H a d c h x t)(o:le G O z)(v:le G V z)
 (bh:le G(Insertion.ceiling a h)cap)(vh:le G(Converted.height a d)cap)
 (total:le G(Endpoint.fee a d h)cap)(size:le G cap z):
 derives G(Side.saved(Funding.middle z)(Endpoint.output a x t)(Endpoint.fee a d h)).
Proof.
 eapply(OriginalPackets.at_model G(Funding.source z));intros J f F m _ raw.
 rewrite Funding.source_ren in raw;rewrite Side.moved,Funding.middle_ren,Public.out_ren.
 pose(E:=Source.move _ _ _ _ _ _ _ _ _ _ _ _ _ m D).
 pose(base:=ArithmeticTermTowerBounds.increasing 512 J(rn f z)).
 pose(sm:=transitive _ _ _ _ (m _ o)(ArithmeticTermTowerBounds.increasing 256 J(rn f z))).
 apply(at_intake J _ _ _ _ (act f a) _ _ _ _ _ (rn f z)(rn f cap)F E(transitive _ _ _ _ (m _ o)base)(transitive _ _ _ _(m _ v)base)).
 all:first[exact raw|exact(m _ bh)|exact(m _ vh)|exact(m _ total)|exact(m _ size)|
 eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 1(Source.next _ _ _ _ _ _ _ _ _ _ _ E))|
 exact(Workspace.field _ _ _ _ _ 1(Source.old_scope _ _ _ _ _ _ _ _ _ _ _ E))|exact(Workspace.field _ _ _ _ _ 1(Source.new_scope _ _ _ _ _ _ _ _ _ _ _ E))|
 exact(Workspace.field _ _ _ _ _ 1(Source.left_scope _ _ _ _ _ _ _ _ _ _ _ E))|exact(Workspace.field _ _ _ _ _ 1(Source.right_scope _ _ _ _ _ _ _ _ _ _ _ E))]|exact sm]].
Qed.
Theorem at_occurrence G O R V H a d c h x t z j r rest i
 (D:Source.input G O R V H a d c h x t)(o:le G O z)(v:le G V z)
 (decl:le G(a 8)d)(body:le G h(nth i rest Zero))
 (key:le G(pair_term j(pair_term r(codes(d::rest))))z):
 derives G(Side.saved(Funding.middle z)(Endpoint.output a x t)(Endpoint.fee a d h)).
Proof.
 destruct(Clock.occurrence G j r a d rest i h decl body)as [[bh vh]slack].
 pose(l:=codes(d::rest)).
 pose(grow:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G r l))
   (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G j(pair_term r l)))).
 assert(paid:le G(Endpoint.fee a d h)(pair_term j(pair_term r l))).
 { eapply transitive;[|exact slack];do 4 apply successor_right;apply reflexive. }
 exact(from_original _ _ _ _ _ _ _ _ _ _ _ z _ D o v(transitive _ _ _ _ bh grow)(transitive _ _ _ _ vh grow)paid key).
Qed.
Print Assumptions at_intake.
Print Assumptions from_original.
Print Assumptions at_occurrence.
