(** Choose the transformed original typing and its full tag in a single
    structural replay. Conversion reuses the measured original equality
    transformer. Product and lambda keep the grades of their source rule. *)
From Equations Require Import Equations.
From Stdlib Require Import Lia Arith.PeanoNat.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptWeakHead Require Import TaggedSyntax.
From ManuscriptSourceDecoration Require Import SourceCut Coherence.
From ManuscriptFormationDepth Require Import Transform.

Section Replay.
Variable Env:forall {n m},Ctx nat n -> Ctx nat m -> (Fin n->Term nat m) -> Type.
Variable extend:forall n m (G:Ctx nat n)(D:Ctx nat m)s A,
 Env G D s -> Env (G & A)(D & replace s A)(transpose s).
Variable values:forall n m (G:Ctx nat n)(D:Ctx nat m)s,Env G D s -> Fin n -> expr m.
Variable lifted:forall n m (G:Ctx nat n)(D:Ctx nat m)s A e i,
 values _ _ _ _ _(extend n m G D s A e)i=TaggedSyntax.lift(values _ _ _ _ _ e)i.
Variable rate:nat.
Variable positive:0<rate.
Variable lookup:forall n m (G:Ctx nat n)(D:Ctx nat m)s e(w:E.wf D)i,
 {v:E.typ D (s i)(replace s(G!!i)) | ht v<=hw w+rate /\ tag v=values n m G D s e i}.
Local Definition read n m (G:Ctx nat n)(D:Ctx nat m)(s:Fin n->Term nat m)(e:Env G D s)(w:E.wf D)(i:Fin n) :
 {v:E.typ D (s i)(replace s(G!!i))|ht v<=hw w+rate}.
Proof. destruct(lookup n m G D s e w i)as [v [b _]];exact(exist _ v b). Defined.
Local Abbreviation price F:=(charge (@Env) F).
Local Abbreviation images F:=(values _ _ _ _ _(current (@Env) extend F)).
Local Definition W n G (p:@E.wf n G):=forall m D s (F:@Frames (@Env) n m G D s),
 {v:E.wf D|hw v<=price F+rate*hw p}.
Local Definition T n G t A (p:@E.typ n G t A):=forall m D s (F:@Frames (@Env) n m G D s),
 {v:E.typ D (replace s t)(replace s A)|ht v<=price F+rate*ht p /\ tag v=sub (images F)(tag p)}.
Local Definition Q n G t u A (p:@E.equal n G t u A):=unit.
Local Lemma under_tag n m G D s (F:@Frames (@Env) n m G D s) A (x:expr(S n)):
 sub(images(SourceCut.lift _ _ _ _ A F))x=sub(TaggedSyntax.lift(images F))x.
Proof. apply sub_ext;intro i;apply lifted. Qed.
Local Ltac bound :=
 cbn[hw ht charge replace]in *;repeat rewrite Nat.mul_succ_r;
 repeat match goal with |-context[Nat.max ?a ?b]=>destruct(Nat.max_spec a b)as [[? ->]|[? ->]]end;nia.

Theorem transformed n G t A (p:@E.typ n G t A):T n G t A p.
Proof.
 revert n G t A p;apply(ty_rect' W T Q);unfold W,T,Q.
 - intros m D s F;dependent elimination F;match goal with w:E.wf _ |- _=>exists w;bound end.
 - intros n G A a p ih m D s F;dependent elimination F.
   + match goal with w:E.wf _ |- _=>exists w;bound end.
   + match goal with f:Frames _ _ _ _ |- _=>destruct(ih _ _ _ f)as [v [b tagv]]end.
     exists(E.wf_extend _ _ _ v);bound.
 - intros n G i w ih m D s F;destruct(ih _ _ _ F)as [v b].
   exists(E.typ_sort _ _ v);split;[apply layer1;assumption|reflexivity].
 - intros n G i w ih m D s F;destruct(ih _ _ _ F)as [v b].
   destruct(lookup _ _ _ _ _(current (@Env) extend F)v i)as [p [hp tags]].
   exists p;split;[bound|exact tags].
 - intros n G A B i j p ip q iq m D s F.
   destruct(ip _ _ _ F)as [v [bv tv]]. destruct(iq _ _ _(SourceCut.lift _ _ _ _ _ F))as [w [bw tw]].
   exists(E.typ_product _ _ _ _ _ v w);split;[exact(layer2 _ _ _ _ _ _ positive bv bw)|].
   change(product i j(tag v)(tag w)=product i j(sub(images F)(tag p))(sub(TaggedSyntax.lift(images F))(tag q))).
   f_equal;[exact tv|exact(eq_trans tw (under_tag _ _ _ _ _ F A (tag q)))].
 - intros n G A B t i j p ip q iq r ir m D s F.
   destruct(ip _ _ _ F)as [v [bv tv]]. destruct(iq _ _ _(SourceCut.lift _ _ _ _ _ F))as [w [bw tw]].
   destruct(ir _ _ _(SourceCut.lift _ _ _ _ _ F))as [x [bx tx]].
   exists(E.typ_lambda _ _ _ _ _ _ v w x);split;[exact(layer3 _ _ _ _ _ _ _ _ positive bv bw bx)|].
   change(abstraction(tag v)(tag x)=abstraction(sub(images F)(tag p))(sub(TaggedSyntax.lift(images F))(tag r))).
   f_equal;[exact tv|exact(eq_trans tx (under_tag _ _ _ _ _ F A (tag r)))].
 - intros n G A B t u p ip q iq m D s F;cbn[replace];rewrite replace_subst.
   destruct(ip _ _ _ F)as [v [bv tv]]. destruct(iq _ _ _ F)as [w [bw tw]].
   exists(E.typ_application _ _ _ _ _ v w);split;[exact(layer2 _ _ _ _ _ _ positive bv bw)|].
   change(application(tag v)(tag w)=application(sub(images F)(tag p))(sub(images F)(tag q))).
   f_equal;assumption.
 - intros n G t A B i p ip q _ m D s F;destruct(ip _ _ _ F)as [v [bv tv]].
   destruct(bounded_e (@Env) extend rate positive read _ _ _ _ _ q _ _ _ F)as [w bw].
   exists(E.typ_conversion _ _ _ _ _ v w);split;[exact(layer2 _ _ _ _ _ _ positive bv bw)|exact tv].
 - intros;exact tt.
 - intros;exact tt.
 - intros;exact tt.
 - intros;exact tt.
 - intros;exact tt.
 - intros;exact tt.
 - intros;exact tt.
 - intros;exact tt.

Defined.
End Replay.
Print Assumptions transformed.
