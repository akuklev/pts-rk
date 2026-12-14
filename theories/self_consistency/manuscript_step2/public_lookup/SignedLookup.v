From Stdlib Require Import Lists.List Lia.
From SubstitutionBinders Require Import Ops.
From CutTransform Require Import Calls LiveFrames Projected.
From CutLocal Require World.
From CutConversion Require Import FrameOps.
From OperandOffset Require Requests Caller OffsetFacts.
From OperandFrameWork Require Tables Resources Fixed.
From BlockRelay Require Bank.
From ContextRelabel Require Chart.
From SuffixOrigin Require Signed Chain Suffix Geometry.
From PublicLookupStep Require Import SuffixFrame.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticParallelPassObservation ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation cx:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Definition address W t D A B j:=nth j [Zero;Zero;Zero;Zero;Zero;Zero;Zero;W;Zero;Zero;Zero;Zero;t;cx D A;cx D B;Zero] Zero.
Definition chart W t D A B:=Chart.valid(address W t D A B).
Lemma chart_fields p q (a:p 7=q 7)(b:p 12=q 12)(c:p 13=q 13)(d:p 14=q 14)(i:p 15=q 15):
 Chart.valid p=Chart.valid q.
Proof.
 unfold Chart.valid,Chart.VC.predicate,Chart.VC.row,Chart.VC.point.
 rewrite !Chart.base_value,!Chart.edge_value.
 unfold Chart.base_test,Chart.edge_test,ArithmeticParallelPassObservation.ren. now rewrite a,b,c,d,i.
Qed.
Lemma chart_ren W t D A B f:rename_formula f(chart W t D A B)=chart(rn f W)(rn f t)(rn f D)(rn f A)(rn f B).
Proof. unfold chart. rewrite Chart.valid_ren. apply chart_fields;cbn [address nth ArithmeticParallelPassObservation.ren];
 try reflexivity;apply ArithmeticBinaryConstructors.binary_rename. Qed.

(* The first seventeen coordinates are chart parameters and the base context.
   This leaves the remaining coordinates free for the allocated checker tables. *)
Definition params (e:nat->term) W tab D A B j:=
 match j with
 | 0|1|2|3|4|5|6=>Zero |7=>W|8|9|10|11=>Zero|12=>tab|13=>cx D A|14=>cx D B|15=>Zero|16=>D
 | S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S(S k))))))))))))))))=>e k
 end.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Theorem in_world G e W R d D A B g gv dn h L E X Y tab
 (w:derives G(World.ready e))(aux:derives G(Tables.rows(e 6)(Tables.aux e)))
 (sm:derives G(model W R(Succ W)))(room:derives G(Le(e 2)W))
 (depth:derives G(old e Natural[d;e 18]))(ctx:derives G(old e Context[e 18;D]))
 (sa:derives G(old e Scope[e 18;A]))(sb:derives G(old e Scope[e 18;B]))
 (grade:derives G(old e Natural[g;gv]))(ug:derives G(Le(U g)(e 0)))
 (depth':derives G(old e Natural[dn;total(e 18)h]))(ctx':derives G(old e Context[total(e 18)h;E]))
 (wf:derives G(Projected.member(e 4)(Succ(e 2))(cj dn E)))
 (source:derives G(Requests.available Fixed.template e(ej d D A B(U g))))
 (geo:derives G(chart W tab D A B))(cell:derives G(Chart.cell tab h L E h))
 (oldrow:derives G(rr W R Lookup[L;h;X]))(newrow:derives G(rr W R Lookup[E;h;Y])):
 derives G(Projected.member(e 4)(Succ(e 2))(ej dn E X Y(U g))).
Proof.
 pose (p:=params e W tab D A B).
 pose (bd:=fun op xs j (r:derives G(rr W R op xs))=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ j r)).
 assert (fit:Chart.fits G p h L E h).
 { intros [|[|[|[|j]]]] hj;try lia;first [exact(bd _ _ 1 oldrow)|exact(bd _ _ 0 oldrow)|exact(bd _ _ 0 newrow)]. }
 assert (layout:Chart.valid p=chart W tab D A B) by (apply chart_fields;reflexivity).
 pose (map0:=observed G p h L E h B w aux ctx eq_refl ltac:(rewrite layout;exact geo) fit cell).
 pose (hk:=amount_bound _ e _ _ _ depth').
 pose (map1:=imp_elim _ _ _ (imp_elim _ _ _ map0 hk)ctx').
 pose (block:=finish _ e _ _ _ _ _ w aux depth ctx depth' ctx' wf map1).
 pose (q:=Signed.slots e W R (e 18) A B tab D).
 assert (geometry:SuffixOrigin.Geometry.valid q=chart W tab D A B) by (apply chart_fields;reflexivity).
 pose (fund:=Signed.funds G e W R (e 18) A B tab D w sm room sb sa).
 pose (root0:=Chain.affected G q D D eq_refl eq_refl eq_refl fund).
 pose (off:=Chain.observed true G q h L E h X Y ltac:(rewrite geometry;exact geo) fund root0
            (bd _ _ 1 oldrow) cell oldrow newrow).
 pose (images:=imp_elim _ _ _ off hk).
 pose (f:=Caller.address d D dn E (Succ h)).
 pose (ff:=Fixed.classification _ e f _ w (and_left _ _ _ block) depth).
 pose (sort_image:=OffsetFacts.fixed_sort _ e f _ g gv w ff grade (bound_field _ e _ _ 1 depth)ug).
 exact(Bank.signed _ _ _ _ _ _ _ _ _ _ _ _ _ w source block
   (transitive _ _ _ _ (bound_field _ e _ _ 0 depth')(Resources.raw_small _ _ w))
   (and_left _ _ _ images)(and_right _ _ _ images)sort_image).
Qed.
Print Assumptions in_world.
