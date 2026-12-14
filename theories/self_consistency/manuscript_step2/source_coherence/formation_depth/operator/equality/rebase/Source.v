(** Prepare the two-board service from the original declarations, the
    signed source edge, the measured old body and independent raw images. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From ManuscriptMeasuredRebase Require Public Insertion Converted Endpoint.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFundedBoard Require Board.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticFiniteSetActions.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticModelCarrier ArithmeticScopeConstructors
 ArithmeticShiftConstructors ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation px:=Workspace.price.
Definition complete(a:env) A1 C1 dd (i:nat):=match i with 10|14=>U(a 5)|13=>A1|15=>C1|16=>dd|_=>a i end.
Record input G O R V H (a:env) d c h x t:Type:=Input {
 raw:derives G(model O R(Succ O));dim:derives G(Depth.model V H);
 number:derives G(row O R Natural[a 0;a 2]);context:derives G(row O R Context[a 2;a 1]);
 next:derives G(row O R Natural[a 3;Succ(a 2)]);grade:derives G(row O R Natural[a 5;a 6]);
 new_scope:derives G(row O R Scope[a 2;a 4]);old_scope:derives G(row O R Scope[a 2;a 9]);
 new_domain:derives G(row O R Tree[a 7;tj(a 0)(a 1)(a 4)(U(a 5))]);new_height:derives G(Depth.tree V H(a 7)(a 8));
 old_domain:derives G(row O R Tree[a 11;tj(a 0)(a 1)(a 9)(U(a 5))]);old_height:derives G(Depth.tree V H(a 11)(a 12));
 signed:derives G(row O R Tree[d;ej(a 0)(a 1)(a 9)(a 4)(U(a 5))]);
 body:derives G(row O R Tree[c;tj(a 3)(ext(a 1)(a 9))x t]);height:derives G(Depth.tree V H c h);
 left_scope:derives G(row O R Scope[Succ(a 2);x]);right_scope:derives G(row O R Scope[Succ(a 2);t])
}.
Definition image P F n k t y:=And(row P F Shift[k;t;y])(row P F Scope[Succ n;y]).
Definition pair P F n k x t y u:=And(image P F n k x y)(image P F n k t u).
Definition acts P F (a:env)x t A1 C1 y u dd:=And(pair P F(a 2)Zero(a 9)(a 4)A1 C1)
 (And(pair P F(Succ(a 2))(Succ Zero)x t y u)(row P F Natural[dd;Succ(Succ(a 2))])).
Lemma acts_ren P F a x t A1 C1 y u dd f:rename_formula f(acts P F a x t A1 C1 y u dd)=
 acts(rn f P)(rn f F)(act f a)(rn f x)(rn f t)(rn f A1)(rn f C1)(rn f y)(rn f u)(rn f dd).
Proof. unfold acts,pair,image;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma move G J f O R V H a d c h x t (m:mv G J f)(D:input G O R V H a d c h x t):
 input J(rn f O)(rn f R)(rn f V)(rn f H)(act f a)(rn f d)(rn f c)(rn f h)(rn f x)(rn f t).
Proof.
 destruct D;constructor;unfold Depth.tree,Depth.row in *;
 repeat match goal with d:derives G ?F|-_=>let a:=fresh in pose proof(m _ d)as a;clear d;
 first[rewrite model_rename in a|rewrite Depth.model_ren in a|rewrite fact_rename in a];cbn[map rename_term]in a;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename,?ArithmeticTypedSourceApplicationRules.ej_rename,?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in a end;assumption.
Qed.
Theorem install G O R V H P F W' a d c h x t A1 C1 y u dd (W:=px P)(b:=complete a A1 C1 dd)
 (D:input G O R V H a d c h x t)(orig:le G O P)(depth:le G V P)(images:derives G(model P F(Succ P)))
 (target:derives G(model W W'(Succ W)))(rows:derives G(acts P F a x t A1 C1 y u dd)):
 Public.inputs G P W' V H b d c h x t y u.
Proof.
 destruct D as [raw dim dn ctx sn g cs dom ds dh asrc ah eqn old ht xs ts].
 pose(pw:=ArithmeticTermTowerBounds.increasing 256 G P).
 pose(copy:=fun k a=>ArithmeticModelCarrier.original_fact G O W R W' k a(transitive _ _ _ _ orig pw)raw target).
 pose(lift:=fun k a=>ArithmeticModelCarrier.original_fact G P W F W' k a pw images target).
 pose(left:=and_left _ _ _ rows);pose(Ash:=and_left _ _ _(and_left _ _ _ left));pose(Csh:=and_left _ _ _(and_right _ _ _ left)).
 pose(Csc:=and_right _ _ _(and_right _ _ _ left));pose(tail:=and_right _ _ _ rows);pose(two:=and_left _ _ _ tail).
 pose(xsh:=and_left _ _ _(and_left _ _ _ two));pose(tsh:=and_left _ _ _(and_right _ _ _ two));pose(ddnum:=and_right _ _ _ tail).
 pose(Ubound:=snd(CutCodomain.label_fields _ _ _ _ _ _ _ _ asrc)).
 assert(fit:forall i,i<17->le G(b i)P).
 { intros i idx;do 17(destruct i as [|i];[unfold b,complete;first[exact(Workspace.field _ _ _ _ _ 2 Ash)|
   exact(Workspace.field _ _ _ _ _ 2 Csh)|exact(Workspace.field _ _ _ _ _ 0 ddnum)|
   eapply transitive;[first[exact Ubound|exact(Workspace.field _ _ _ _ _ 0 dn)|exact(Workspace.field _ _ _ _ _ 1 dn)|
     exact(Workspace.field _ _ _ _ _ 1 ctx)|exact(Workspace.field _ _ _ _ _ 0 sn)|exact(Workspace.field _ _ _ _ _ 0 g)|
     exact(Workspace.field _ _ _ _ _ 1 g)|exact(Workspace.field _ _ _ _ _ 1 cs)|exact(Workspace.field _ _ _ _ _ 1 dom)|
     exact(Workspace.field _ _ _ _ _ 0 ds)|exact(Workspace.field _ _ _ _ _ 0 asrc)]|exact orig]|
   eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 1 dh)|exact(Workspace.field _ _ _ _ _ 1 ah)]|exact depth]]|]);lia. }
 pose(z:=fun i=>nth i[a 2;a 5]Zero).
 assert(bounds:Workspace.small G z P).
 { intros [|[|i]];first[exact(fit 2 ltac:(lia))|exact(fit 5 ltac:(lia))|destruct i;apply zero]. }
 pose(scope:=ArithmeticScopeConstructors.leaf G false W W'(a 2)(a 5)(a 6)target(copy _ _ g)(eq_reflexivity _ _)
   (Workspace.pay _ (invoke Scope[Var 0;U(Var 1)])z P ltac:(vm_compute;lia)bounds)).
 pose(sh:=ArithmeticShiftConstructors.copy G false W W' Zero(a 5)(a 6)target(copy _ _ g)(eq_reflexivity _ _)
   (Workspace.pay _ (invoke Shift[Zero;U(Var 1);U(Var 1)])z P ltac:(vm_compute;lia)bounds)).
 assert(site:ManuscriptStandaloneWeak.Site.rows G W W' V H b).
 { constructor;first[exact(copy _ _ dn)|exact(copy _ _ ctx)|exact(copy _ _ cs)|exact(copy _ _ g)|exact(copy _ _ sn)|exact(copy _ _ ds)|
    exact dh|exact(copy _ _ asrc)|exact ah|exact(copy _ _ dom)|exact scope|exact(lift _ _ Ash)|exact sh|
    exact(lift _ _ Csh)|exact(lift _ _ Csc)|exact(lift _ _ ddnum)]. }
 exact(Public.Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ site target dim(transitive _ _ _ _ depth pw)fit(copy _ _ eqn)(copy _ _ old)ht
   (copy _ _ xs)(copy _ _ ts)(lift _ _ xsh)(lift _ _ tsh)).
Qed.
Theorem from_images G O R V H P F a d c h x t A1 C1 y u dd cap cap2 z
 (D:input G O R V H a d c h x t)(orig:le G O P)(depth:le G V P)(images:derives G(model P F(Succ P)))
 (rows:derives G(acts P F a x t A1 C1 y u dd))
 (bh:le G(Insertion.ceiling a h)cap)(vh:le G(Converted.height a d)cap)(total:le G(Endpoint.fee a d h)cap2)
 (space:le G(Planning.allowance(Public.Q P cap)cap2)z):
 derives G(Side.saved z(Endpoint.output a x t)(Endpoint.fee a d h)).
Proof.
 eapply(OriginalPackets.at_model G(px P));intros J f M m _ raw.
 unfold px in raw;rewrite ArithmeticTermTowerBounds.iterate_rename in raw.
 pose proof(m _ images)as img;rewrite model_rename in img.
 pose proof(m _ rows)as r;rewrite acts_ren in r.
 pose(inputs:=install _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ _ _ m D)(m _ orig)(m _ depth)img raw r).
 rewrite Side.moved,Public.out_ren.
 pose proof(m _ space)as bill;cbn [rename_formula]in bill. unfold Planning.allowance in bill;
 rewrite ArithmeticScopeCarrier.scope_limit_rename in bill;unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity in bill;
 cbn [rename_term]in bill;rewrite Board.v_ren in bill;unfold Planning.inflate in bill;cbn[rename_term]in bill;rewrite Public.q_ren in bill.
 exact(Public.from_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inputs(m _ bh)(m _ vh)(m _ total)bill).
Qed.
Print Assumptions install.
Print Assumptions from_images.
