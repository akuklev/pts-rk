(** Endpoint of the initial physical acquisition. Both registered sources,
    the paid history, and the full tree refer to one actual observer and
    one mark. The represented source checker is the original checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedInitialize ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedPacket ArithmeticFusedSelectedIndexedAccepted
 ArithmeticFusedSelectedLive ArithmeticDevelopedBookedChart ArithmeticDevelopedIndexedResources ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedSelectedOperandLookup ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedIndexedEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation path X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)).
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation aux:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin.
Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)).
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation pass:=ArithmeticFusedSelectedIndexedPacket.pass.
Local Abbreviation client:=ArithmeticFusedSelectedIndexedWorker.client. Local Abbreviation accepted:=ArithmeticFusedSelectedIndexedAccepted.accepted.
Definition geometry (full:bool)(N n:term):Prop:=if full then N=Succ n else True.
(** Retain the original declaration address when a client will compare
    its looked-up classifier with the physical lambda's annotation. *)
Inductive address := anonymous | located (index context classifier:term)
 | source_address (index context classifier operand_context operand body body_type:term).
Inductive detail := unspecified | declaration | source_terms.
Definition legacy (linked:bool) := if linked then declaration else unspecified.
Definition address_for kind k C V D u t type0 := match kind with
 | unspecified=>anonymous | declaration=>located k C V | source_terms=>source_address k C V D u t type0 end.
Definition rename_address f a := match a with
 | anonymous => anonymous
 | located k C V => located (rn f k) (rn f C) (rn f V)
 | source_address k C V D u t type0 => source_address (rn f k) (rn f C) (rn f V) (rn f D) (rn f u) (rn f t) (rn f type0)
 end.
Definition source_position full a (w:fs) D V T n f : Prop :=
 let depth := if full:bool then w 3=rn f n /\ w 0=Succ(w 3) else w 3=rn f n in
 match a with
 | anonymous => depth
 | located k C U => depth /\ w 4=rn f k /\ w 1=rn f C /\ V=rn f U
 | source_address k C U E u t type0 => depth /\ w 4=rn f k /\ w 1=rn f C /\ V=rn f U /\
     D=rn f E /\ w 5=rn f u /\ w 12=rn f t /\ T=rn f type0
 end.
Definition position full a w V n f := source_position full a w Zero V Zero n f.
Definition use_at (full:bool) a G X(q:fs)n y d result:=forall J f (control:fs)Z P w base Q U D V T mark oh th flag,mv G J f->(forall i,control i=rn f(q i))->source_position full a w D V T n f->
 let Y:=ren f X in let live:=observer base Q U(cap Y w)in
 derives J(path Y w)->derives J(fund Y P w)->derives J(book Y Z P w Q)->derives J(aux Y Z w U)->
 derives J(origin Y Z w live D V T(rn f y)mark(rn f d)oh th Zero flag)->
 derives J(booked live control(rn f d)(rn f n)(rn f y)mark Zero flag)->derives J(good live(rn f n)(rn f y)mark)->derives J(ArithmeticFusedPathDeclarationVariableLaw.law Y w)->derives J(rename_formula f result).
Definition use_for full:=use_at full anonymous.
Definition use:=use_for false.
Definition later_at full a G X q n y d result K k(m:mv G K k)(go:use_at full a G X q n y d result):use_at full (rename_address k a) K(ren k X)(rr k q)(rn k n)(rn k y)(rn k d)(rename_formula k result).
Proof.
 intros J f control Z P w base Q U D V T mark oh th flag more eq room;cbn zeta;intros path0 funds table values orig started tree decl.
 pose(fk:=fun i=>f(k i));rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ren_comp in path0,funds,table,values,orig,started,tree,decl;rewrite !rename_term_comp in orig,started,tree.
 assert(pos:source_position full a w D V T n fk).
 { destruct a,full;cbn[source_position rename_address]in room|-*;unfold fk;rewrite !rename_term_comp in room;exact room. }
 repeat rewrite rename_term_comp in started;repeat rewrite rename_term_comp in orig;repeat rewrite rename_term_comp in tree.
 eapply(go J fk control Z P w base Q U D V T mark oh th flag(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more));[intro i;rewrite eq;exact(rename_term_comp(q i)f k)|exact pos|exact path0|exact funds|exact table|exact values|exact orig|exact started|exact tree|exact decl].
Defined.
Definition later_for full:=later_at full anonymous.
Definition later:=later_for false.
Theorem client_with_address full address0 G X Z r f(s o p:fs) B mark out a q result (limit:s 32=Zero)(level:geometry full(s 29)(s 26))
 (addressed:match address0 with
 | anonymous => True
 | located k C V => s 34=k /\ rn f(r 2)=C /\ rn f(r 7)=V
 | source_address k C V D u t type0 => s 34=k /\ rn f(r 2)=C /\ rn f(r 7)=V /\
     rn f(r 3)=D /\ s 17=u /\ s 30=t /\ rn f(r 5)=type0
 end)
 (H:derives G(booked(pass(keep p s o)a)q(s 9)(s 26)(s 36)mark Zero out))(go:use_at full address0 G(ren f X)q(s 26)(s 36)(s 9)result):
 client accepted G X Z r f s o p B mark out a result.
Proof.
 intros K k P move;intros J g w base Q U more ew ep;cbn zeta;intros path0 funds table values orig tree decl.
 pose(prev:=pass(keep p s o)a);pose(Y:=ren g(ren k(ren f X))).
 pose proof(move _ H)as prior;rewrite ArithmeticDevelopedBookedChart.booked_ren in prior.
 pose(live:=ArithmeticDevelopedBookedChart.on_chart K(rr k prev)(rr k q)(rn k(s 9))(rn k(s 26))(rn k(s 36))(rn k mark)Zero(rn k out)
   J g base Q U(cap Y w)more(fun i _=>ep i)prior).
 pose(use0:=later_at full address0 _ _ _ _ _ _ _ _ _ move go). rewrite limit in orig;cbn[rename_term]in orig.
 assert(depth:w 3=rn g(rn k(s 26)))by(exact(ew 3 ltac:(discriminate))).
 assert(level0:geometry full(w 0)(w 3)).
 { destruct full;[|exact I];unfold geometry in level|-*;rewrite depth,(ew 0 ltac:(discriminate));change(rn g(rn k(s 29))=Succ(rn g(rn k(s 26))));rewrite level;reflexivity. }
 assert(located0:source_position full(rename_address k address0)w(rn g(rn k(rn f(r 3))))
   (rn g(rn k(rn f(r 7))))(rn g(rn k(rn f(r 5))))(rn k(s 26))g).
 { assert(geo:position full anonymous w(rn g(rn k(rn f(r 7))))(rn k(s 26))g)by(destruct full;[split;assumption|exact depth]).
   destruct address0 as [|idx ctx typ|idx ctx typ dom u t type0];[exact geo| |].
   - destruct addressed as [<- [<- <-]];split;[exact geo|].
     repeat split;first[reflexivity|exact(ew 4 ltac:(discriminate))|exact(ew 1 ltac:(discriminate))].
   - destruct addressed as [<- [<- [<- [<- [<- [<- <-]]]]]];split;[exact geo|].
     repeat split;first[reflexivity|exact(ew 4 ltac:(discriminate))|exact(ew 1 ltac:(discriminate))|
       exact(ew 5 ltac:(discriminate))|exact(ew 12 ltac:(discriminate))]. }
 rewrite depth in tree.
 eapply(use0 J g(rr g(rr k q))(rn g(rn k(rn f Z)))(rp g P)w base Q U (rn g(rn k(rn f(r 3))))(rn g(rn k(rn f(r 7))))(rn g(rn k(rn f(r 5))))
 (rn g(rn k mark))(rn g(rn k(s 12)))(rn g(rn k(s 33)))(rn g(rn k out))more);[reflexivity|exact located0|exact path0|exact funds|exact table|exact values|exact orig|exact live|exact tree|exact decl].
Qed.
Definition client_for full G X Z r f(s o p:fs) B mark out a q result (limit:s 32=Zero)(level:geometry full(s 29)(s 26)):=
 client_with_address full anonymous G X Z r f s o p B mark out a q result limit level I.
Theorem client_at G X Z r f(s o p:fs) B mark out a q result (limit:s 32=Zero)
 (H:derives G(booked(pass(keep p s o)a)q(s 9)(s 26)(s 36)mark Zero out))(go:use G(ren f X)q(s 26)(s 36)(s 9)result):
 client accepted G X Z r f s o p B mark out a result.
Proof. exact(client_for false G X Z r f s o p B mark out a q result limit I H go). Qed.
End ArithmeticFusedSelectedIndexedEndpoint.
Print Assumptions ArithmeticFusedSelectedIndexedEndpoint.client_at.
