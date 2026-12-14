(** Account for all stored term, rank, child and signed equality fields of
    the six-rule certificate. Variable indices are charged at serialization. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice SourcePayload.

Fixpoint mass {n G s T g} (p:@judgment n G s T g) : nat :=
 match p with
 | ax_var _ _ => 1
 | ax_sort _ i => 32+i
 | ax_product _ a b A B => 32+a+b+span A+span B
 | intro_abs _ a b A s B p => 32+a+b+span A+span s+span B+mass p
 | elim_app _ a b A B f u p q => 32+a+b+span A+span B+span f+span u+mass p+mass q
 | @convert _ _ _ A B _ p e => 8+span A+span B+mass p+cost e
 end.

Definition marks {n G s T g} (p:@judgment n G s T g) := labels (select p).
Definition output {n} (G:telescope n) s T g (line:Term nat n) budget :=
 {p:judgment G s T g | marks p=line /\ mass p<=budget}.

Lemma subject_mass n G s T g (p:@judgment n G s T g) : span s<=mass p.
Proof. induction p;cbn [span mass];lia. Qed.
Lemma positive n G s T g (p:@judgment n G s T g) : 1<=mass p.
Proof. destruct p;cbn [mass];lia. Qed.

Definition endpoints {n} {x y u v:Term nat n} (hx:x=u)(hy:y=v)(e:equation u v):equation x y.
Proof. destruct hx,hy;exact e. Defined.
Lemma endpoints_cost n (x y u v:Term nat n) hx hy (e:equation u v):
 cost (@endpoints n x y u v hx hy e)=cost e.
Proof. destruct hx,hy;reflexivity. Qed.
Definition rename_edge m n (f:Fin m->Fin n) A B (e:conv A B):conv (ren f A)(ren f B):=
 endpoints (erase_ren _ A _ f)(erase_ren _ B _ f)(renamed f e).
Definition substitute_edge m n (f:Fin m->expr n) A B (e:conv A B):conv(sub f A)(sub f B):=
 endpoints (erase_sub _ A _ f)(erase_sub _ B _ f)(substituted (fun i=>erase(f i)) e).
Lemma rename_conversion m n (f:Fin m->Fin n) A B (e:conv A B):
 cost (rename_edge _ _ f A B e)=cost e.
Proof. unfold rename_edge;rewrite endpoints_cost;apply ren_weight. Qed.
Lemma substitute_conversion m n (f:Fin m->expr n) A B (e:conv A B) k :
 1<=k -> (forall i,span(f i)<=k) -> cost (substitute_edge _ _ f A B e)<=cost e*k.
Proof.
 intros pos fits;unfold substitute_edge;rewrite endpoints_cost;apply substitute_cost;[exact pos|].
 intro i;eapply Nat.le_trans;[apply erasure_span|apply fits].
Qed.

Theorem rename_proof m G s T g (p:@judgment m G s T g) :
 forall n (D:telescope n) (f:Fin m->Fin n),renaming G D f ->
 output D (ren f s)(ren f T)g (rename f(marks p)) (mass p).
Proof.
 induction p;intros n' D rho env;cbn [marks select labels mass ren rename].
 - destruct(env i)as [ty gr];rewrite <-ty,<-gr;exists(ax_var D(rho i));split;reflexivity.
 - exists(ax_sort D i);split;reflexivity.
 - exists(ax_product D a b (ren rho A)(ren(weak rho)B));split;[reflexivity|cbn [mass];rewrite !span_rename;lia].
 - destruct(IHp _ _ (weak rho)(lift_renaming _ _ _ _ _ _ _ env))as [q [lab bill]].
   exists(intro_abs D a b _ _ _ q);split;[unfold marks in *;cbn [select labels rename replace tags] in *;f_equal;assumption|cbn [mass];rewrite !span_rename;lia].
 - destruct(IHp1 _ _ rho env)as [q [lab bill]],(IHp2 _ _ rho env)as [r [lab' bill']].
   rewrite ren_single;exists(elim_app D a b _ _ _ _ q r);split;
    [unfold marks in *;cbn [select labels rename replace tags] in *;f_equal;assumption|cbn [mass];rewrite !span_rename;apply Nat.add_le_mono;[apply Nat.add_le_mono_l;exact bill|exact bill']].
 - destruct(IHp _ _ rho env)as [q [lab bill]].
   exists(convert q(rename_edge _ _ rho _ _ c));split;[exact lab|cbn [mass];rewrite !span_rename,rename_conversion;lia].
Defined.
Print Assumptions rename_proof.
