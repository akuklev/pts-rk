(** Price one degree pass on an actual six-rule typing certificate. The
    returned equality has the original subject and the processed subject
    as its endpoints. Its cost is included in the recursive bill. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass PassMachine.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice.
From ManuscriptPricedSubstitution Require Certificate PassJoin.

Local Abbreviation mass:=Certificate.mass.
Local Abbreviation marks:=Certificate.marks.

Definition charge m l r:=8192*(1+m+l+r)*(1+m+l+r).

Fixpoint budget {n G s T g}(p:@judgment n G s T g):nat:=
 let m:=mass p in
 match p with
 | intro_abs _ _ _ _ _ _ q => charge m (budget q) 0
 | elim_app _ _ _ _ _ _ _ q r => charge m (budget q)(budget r)
 | convert q _ => charge m (budget q) 0
 | _ => charge m 0 0
 end.

Definition receipt {n}(G:telescope n)(s T:expr n) g (x:marked n) bill:Type:=
 {q:judgment G(subject x)T g & {e:conv s(subject x) |
   marks q=labels x /\ mass q+cost e<=bill}}.

Local Lemma linear m l r:5*(1+m+l+r)<=charge m l r.
Proof.
 set(z:=1+m+l+r); unfold charge;fold z.
 eapply Nat.le_trans with (m:=8192*z);[apply Nat.mul_le_mono_r;apply Nat.leb_le;reflexivity|].
 rewrite <-(Nat.mul_1_r(8192*z)) at 1;apply Nat.mul_le_mono_l;unfold z;lia.
Qed.

Local Lemma frozen n G s T g (p:@judgment n G s T g):
 mass p+cost(identical(erase s))<=charge (mass p) 0 0.
Proof. rewrite refl_cost;pose proof(Certificate.subject_mass _ _ _ _ _ p);pose proof(erasure_span _ s);
 eapply Nat.le_trans;[|apply linear];lia. Qed.

(** The application join may change both the operator and the argument
    before contracting. The argument equality also pays for changing the
    instantiated classifier back to the caller's original one. *)
Theorem run n G s T g (p:@judgment n G s T g) d:
 receipt G s T g(pass d(select p))(budget p).
Proof.
 induction p.
 - exists(ax_var G i),(identical(erase(variable i)));split;[reflexivity|exact(frozen _ _ _ _ _(ax_var G i))].
 - exists(ax_sort G i),(identical(erase(sort i)));split;[reflexivity|exact(frozen _ _ _ _ _(ax_sort G i))].
 - exists(ax_product G a b A B),(identical(erase(product a b A B)));split;[reflexivity|exact(frozen _ _ _ _ _(ax_product G a b A B))].
 - destruct IHp as [q [edge [line fee]]].
   exists(intro_abs G a b A _ B q),(lambda_body (𝓤 dummy) edge);split.
   + change(lam(tags a b)(marks q)=lam(tags a b)(labels(pass d(select p))));rewrite line;reflexivity.
   + cbn [budget];eapply Nat.le_trans;[|apply linear].
     eapply Nat.le_trans;[apply Nat.add_le_mono_l,Nat.eq_le_incl,(lam_weight _ (𝓤 dummy) _ _ edge)|].
     pose proof(count_cost _ _ _ edge);pose proof(Certificate.subject_mass _ _ _ _ _ q).
     cbn [mass Weight.term];unfold dummy;lia.
 - destruct IHp1 as [F [ef [lf pf]]],IHp2 as [U [eu [lu pu]]].
   destruct(PassJoin.application _ d G a b A B f u _ _ F U lf lu ef eu)as [q [e [labels0 fee]]].
   exists q,e;split;[exact labels0|].
   eapply Nat.le_trans;[exact fee|]. cbn [budget];unfold charge.
   apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];unfold PassJoin.size;cbn [span mass];lia.
 - destruct IHp as [q [e [line fee]]].
   exists(convert q c),e;split;[exact line|].
   cbn [budget];eapply Nat.le_trans;[|apply linear];cbn [mass select];lia.
Defined.

Definition processed {n G s T g} d (p:@judgment n G s T g):=pass d(select p).
Definition execution {n G s T g} d (p:@judgment n G s T g):=
 PassMachine.execute d (marks p)(full s).

Lemma wires n G s T g d (p:@judgment n G s T g):
 PassMachine.data(execution d p)=full(subject(processed d p)) /\
 PassMachine.marks(execution d p)=labels(processed d p).
Proof.
 pose proof(PassMachine.execute_correct n d(select p))as both.
 unfold PassMachine.represents in both;rewrite selected_subject in both;exact both.
Qed.
Print Assumptions wires.

Theorem machine n G s T g (p:@judgment n G s T g) d:
 {q:judgment G(subject(processed d p))T g & {e:conv s(subject(processed d p)) |
    full(subject(processed d p))=PassMachine.data(execution d p) /\
    marks q=PassMachine.marks(execution d p) /\ mass q+cost e<=budget p}}.
Proof.
 destruct(run _ _ _ _ _ p d)as [q [edge [line fee]]].
 destruct(wires _ _ _ _ _ d p)as [data label].
 exists q,edge;split;[symmetry;exact data|split;[rewrite label;exact line|exact fee]].
Defined.
Print Assumptions run.
Print Assumptions machine.
