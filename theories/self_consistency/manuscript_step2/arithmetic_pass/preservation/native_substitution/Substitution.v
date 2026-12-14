(** Simultaneously substitute in a six-rule typing proof and its label wire.
    Every conversion transports the actual checked equality certificate. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptElaborationCost Require Import Weight TaggedPrice SourcePayload.
From ManuscriptPricedSubstitution Require Import Certificate.

Definition images {m n} (G:telescope m) (D:telescope n) f (l:Fin m->Term nat n) k :=
 forall i,output D (f i)(sub f(lookup G i))(grade G i)(l i) k.
Lemma image_spans m n G D f l k (env:@images m n G D f l k) i : span(f i)<=k.
Proof. destruct(env i)as [q [_ H]];eapply Nat.le_trans;[apply (subject_mass _ _ _ _ _ q)|exact H]. Qed.
Lemma under_binder m n G D f l k (env:@images m n G D f l k)(pos:1<=k) A a :
 images(extend G A a)(extend D(sub f A)a)(lift f)(transpose l) k.
Proof.
 intros i;dependent elimination i as [fzero|fsucc i];cbn [grade lookup lift transpose fin_match];rewrite sub_ren.
 - change (output (extend D(sub f A)a)(variable fzero)(sub (fun j=>ren fsucc(f j)) A)a(var fzero) k).
   rewrite <-ren_sub;exists(ax_var (extend D(sub f A)a) fzero);split;[reflexivity|exact pos].
 - change (output (extend D(sub f A)a)(ren fsucc(f i))(sub (fun j=>ren fsucc(f j))(lookup G i))(grade G i)(shift(l i)) k).
   rewrite <-ren_sub;destruct(env i)as [q [lab bill]].
   destruct(rename_proof _ _ _ _ _ q _ (extend D(sub f A)a) fsucc ltac:(intro j;split;reflexivity))as [r [same paid]].
   exists r;split;[unfold shift;rewrite <-lab;exact same|lia].
Defined.

Theorem substitute m G s T g (p:@judgment m G s T g) :
 forall n (D:telescope n) f l k,1<=k -> images G D f l k ->
 output D(sub f s)(sub f T)g (replace l(marks p)) (mass p*k).
Proof.
 induction p;intros n' D rho line k pos env;cbn [marks select labels mass sub replace].
 - rewrite Nat.mul_1_l;apply env.
 - exists(ax_sort D i);split;[reflexivity|cbn [mass];nia].
 - pose(fits:=image_spans _ _ _ _ _ _ _ env).
   pose(inner:=under_binder _ _ _ _ _ _ _ env pos A a).
   pose(da:=span_substitute _ A _ rho k pos fits).
   pose(db:=span_substitute _ B _(lift rho)k pos(image_spans _ _ _ _ _ _ _ inner)).
   exists(ax_product D a b _ _);split;[reflexivity|cbn [mass];nia].
 - pose(inner:=under_binder _ _ _ _ _ _ _ env pos A a).
   destruct(IHp _ _ _ _ k pos inner)as [q [label paid]].
   pose(fit:=image_spans _ _ _ _ _ _ _ env);pose(up:=image_spans _ _ _ _ _ _ _ inner).
   pose(da:=span_substitute _ A _ _ k pos fit);pose(db:=span_substitute _ B _ _ k pos up);
   pose(ds:=span_substitute _ s _ _ k pos up).
   exists(intro_abs D a b _ _ _ q);split;[unfold marks in *;cbn [select labels rename replace tags] in *;f_equal;assumption|cbn [mass];nia].
 - destruct(IHp1 _ _ _ _ k pos env)as [q [label paid]],(IHp2 _ _ _ _ k pos env)as [r [label' paid']].
   pose(inner:=under_binder _ _ _ _ _ _ _ env pos A a).
   pose(fit:=image_spans _ _ _ _ _ _ _ env);pose(up:=image_spans _ _ _ _ _ _ _ inner).
   pose(da:=span_substitute _ A _ _ k pos fit);pose(db:=span_substitute _ B _ _ k pos up);
   pose(df:=span_substitute _ f _ _ k pos fit);pose(du:=span_substitute _ u _ _ k pos fit).
   rewrite sub_single;exists(elim_app D a b _ _ _ _ q r);split;
   [unfold marks in *;cbn [select labels rename replace tags] in *;f_equal;assumption|cbn [mass];change (32+a+b+span(sub rho A)+span(sub(lift rho) B)+span(sub rho f)+span(sub rho u)+mass q+mass r <= (32+a+b+span A+span B+span f+span u+mass p1+mass p2)*k);nia].
 - destruct(IHp _ _ _ _ k pos env)as [q [label paid]].
   pose(fit:=image_spans _ _ _ _ _ _ _ env);pose(da:=span_substitute _ A _ _ k pos fit);
   pose(db:=span_substitute _ B _ _ k pos fit);pose(eqcost:=substitute_conversion _ _ rho _ _ c k pos fit).
   exists(convert q(substitute_edge _ _ rho _ _ c));split;[exact label|cbn [mass];nia].
Defined.

Theorem instantiate n G A a s B b u (body:@judgment (S n)(extend G A a)s B b)
 (arg:judgment G u A a):
 output G(single s u)(single B u)b (subst(marks body)(marks arg))(mass body*mass arg).
Proof.
 apply(substitute _ _ _ _ _ body _ G (fin_match u variable)(fin_match(marks arg)(@var nat n))(mass arg));
 [apply positive|].
 intro i;dependent elimination i as [fzero|fsucc i];cbn [grade lookup fin_match];rewrite sub_ren,sub_vars.
 - exists arg;split;reflexivity.
 - exists(ax_var G i);split;[reflexivity|apply positive].
Defined.
Print Assumptions substitute.
Print Assumptions instantiate.
