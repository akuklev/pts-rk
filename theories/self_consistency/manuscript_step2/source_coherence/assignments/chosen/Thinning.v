(** Every captured original operand can be replayed at a future thinning.
    The output includes its actual full tag and the measured source height. *)
From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations.
From ManuscriptSourceDecoration Require Import SourceCut Coherence.
From ManuscriptFormationDepth Require Import Transform Cut.
From ManuscriptChosenAssignments Require ReplayTags.
Record names {n m} (G:Ctx nat n)(D:Ctx nat m)(s:Fin n->Term nat m):={
 map_index:Fin n->Fin m;
 subject:forall i,s i=var(map_index i);
 classifier:forall i,replace s(G!!i)=D!!(map_index i)
}.
Arguments map_index {_ _ _ _ _} _ _.
Arguments subject {_ _ _ _ _} _ _.
Arguments classifier {_ _ _ _ _} _ _.
Definition extend n m (G:Ctx nat n)(D:Ctx nat m)s A(e:names G D s):
 names(G & A)(D & replace s A)(transpose s).
Proof.
 refine {|map_index:=weak(map_index e)|};intro i;dependent elimination i as [fzero|fsucc i].
 - reflexivity.
 - change(shift(s i)=var(fsucc(map_index e i)));rewrite (subject e i);reflexivity.
 - apply replace_lift_shift.
 - change(replace(transpose s)(shift(G!!i))=shift(D!!(map_index e i))).
   now rewrite replace_lift_shift,(classifier e i).
Defined.
Definition images n m (G:Ctx nat n)(D:Ctx nat m)s(e:names G D s)i:=variable(map_index e i).
Lemma lifted n m G D s A (e:@names n m G D s)i:
 images _ _ _ _ _(extend _ _ _ _ _ A e)i=TaggedSyntax.lift(images _ _ _ _ _ e)i.
Proof. dependent elimination i;reflexivity. Qed.
Definition lookup n m (G:Ctx nat n)(D:Ctx nat m)s(e:names G D s)(w:E.wf D)i:
 {v:E.typ D(s i)(replace s(G!!i))|ht v<=hw w+1 /\ tag v=images _ _ _ _ _ e i}.
Proof. rewrite(subject e i),(classifier e i);exists(E.typ_variable _ _ w);split;[cbn[ht];lia|reflexivity]. Defined.
Lemma sub_names m n (rho:Fin m->Fin n)(s:expr m):sub(fun i=>variable(rho i))s=ren rho s.
Proof. rewrite <-(sub_vars _ (ren rho s));rewrite sub_ren;reflexivity. Qed.

Definition choose {n m G D u A}(q:@E.typ n G u A)(rho:Fin n->Fin m)(e:Cut.thin G D rho)(w:E.wf D):
 {v:E.typ D(rename rho u)(rename rho A)|ht v<=hw w+ht q /\ tag v=ren rho(tag q)}.
Proof.
 pose(s:=fun i=>@var nat m(rho i)).
 unshelve epose (frame:=@Build_names _ _ G D s rho (fun _=>eq_refl) _).
 { intro i;unfold s;rewrite replace_as_rename;apply e. }
 pose proof(ReplayTags.transformed (@names) extend images lifted 1 ltac:(lia) lookup _ _ _ _ q _ _ s
   (base _ _ _ _ w frame))as out.
 change({v:E.typ D(replace s u)(replace s A)|ht v<=hw w+1*ht q /\ tag v=sub(fun i=>variable(rho i))(tag q)})in out.
 unfold s in out;rewrite !replace_as_rename,Nat.mul_1_l,sub_names in out;exact out.
Defined.
Theorem compare {n m G D u A}(p:@E.typ n G u A)(rho:Fin n->Fin m)(e:Cut.thin G D rho)(w:E.wf D)
 T(q:E.typ D(rename rho u)T):
 (SourceEquations.same(rename rho A)T * (ren rho(tag p)=tag q))%type.
Proof.
 destruct(choose p rho e w)as [v [_ t]].
 destruct(Coherence.compare _ _ _ _ v _ _ q(fun i=>identical _))as [c h].
 exact(c,eq_trans(eq_sym t)h).
Defined.
Print Assumptions choose.
Print Assumptions compare.
