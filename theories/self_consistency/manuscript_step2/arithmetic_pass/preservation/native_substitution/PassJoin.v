(** Reassemble one application of the native degree pass.  Child certificates
    retain the old classifier; only the processed operand changes the family
    instance. Both the family conversion and the subject conversion are priced. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass PassMachine.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice SourcePayload.
From ManuscriptPricedSubstitution Require Import Certificate.
From ManuscriptPricedSubstitution Require Converted.

Definition result {n} (G:telescope n) s T b line start price :=
 {p:judgment G s T b & {e:conv start s |
    Certificate.marks p=line /\ mass p+cost e<=price}}.

Definition child_size {n G a b A B x y}
 (F:@judgment n G(subject x)(product a b A B)(rank a b))(U:judgment G(subject y)A a):=
 1+span(product a b A B)+mass F+mass U.

Lemma kept n G a b A B x y
 (F:@judgment n G(subject x)(product a b A B)(rank a b))(U:judgment G(subject y)A a)
 (fm:Certificate.marks F=labels x)(um:Certificate.marks U=labels y):
 result G(subject(mapp x y))(single B(subject y))b(labels(mapp x y))
   (application(subject x)(subject y))(7040*child_size F U*child_size F U).
Proof.
 pose(p:=elim_app G a b A B (subject x)(subject y) F U).
 exists p,(identical(erase(application(subject x)(subject y))));split.
 - unfold p,Certificate.marks in *;cbn [select labels];now rewrite fm,um.
 - rewrite refl_cost;cbn [p mass erase term];pose proof(subject_mass _ _ _ _ _ F);pose proof(subject_mass _ _ _ _ _ U).
   pose proof(erasure_span _ (subject x));pose proof(erasure_span _ (subject y)).
   set(w:=child_size F U).
   eapply Nat.le_trans with(m:=4*w);[unfold w,child_size;cbn [span];lia|].
   assert(pos:1<=w)by(unfold w,child_size;lia).
   change(4*w<=(704*10)*w*w);clear - pos;nia.
Defined.

Definition beta n (A:expr n) t u : conv(application(abstraction A t)u)(single t u):=
 Certificate.endpoints eq_refl (erase_single n t u)(CheckedEquations.contract (𝓤 dummy)(erase t)(erase u)).
Lemma beta_price n (A:expr n) t u : cost(beta n A t u)<=5+span t+span u.
Proof. unfold beta;rewrite endpoints_cost,beta_cost;change (5+term(erase t)+term(erase u)<=5+span t+span u);pose proof(erasure_span _ t);pose proof(erasure_span _ u);lia. Qed.

Lemma site n degree G a b A B x y
 (F:@judgment n G(subject x)(product a b A B)(rank a b))(U:judgment G(subject y)A a)
 (fm:Certificate.marks F=labels x)(um:Certificate.marks U=labels y):
 result G(subject(finish degree x y))(single B(subject y))b(labels(finish degree x y))
  (application(subject x)(subject y))(7040*child_size F U*child_size F U).
Proof.
 pose(stay:=kept _ _ _ _ _ _ _ _ F U fm um).
 destruct x as [i|c d C D|i|c d C body|l r];try exact stay.
 cbn [finish];destruct (Nat.eqb (rank c d) degree);[|exact stay].
 unfold result;rewrite subject_plug,labels_plug.
 destruct(Converted.contract n G C (subject body)a b A B(subject y)F U)as [p [marked price]].
 exists p,(beta n C (subject body)(subject y));split.
 - rewrite marked;f_equal;[exact(f_equal (@Converted.body_wire n) fm)|exact um].
 - pose proof(subject_mass _ _ _ _ _ F)as h;change(4+span C+span(subject body)<=mass F) in h.
   pose(j:=subject_mass _ _ _ _ _ U);pose(bill:=beta_price n C (subject body)(subject y)).
   assert(w:Converted.size F U=child_size F U)by(change(1+mass F+mass U+span(product a b A B)=1+span(product a b A B)+mass F+mass U);lia).
   change(mass p<=7024*Converted.size F U*Converted.size F U)in price.
   rewrite w in price;set(z:=child_size F U)in *.
   assert(small:5+span(subject body)+span(subject y)<=5*z)by(unfold z,child_size;lia).
   assert(pos:1<=z)by(unfold z,child_size;lia).
   clear - price bill small pos.
   change (mass p<=(7000+24)*z*z) in price.
   change (mass p+cost(beta n C (subject body)(subject y))<=(7000+40)*z*z).
   rewrite <-!Nat.mul_assoc in price|-*;assert(grows:z<=z*z)by nia.
   replace 7000 with (700*10) in * by reflexivity;lia.
Defined.

Definition family n (B:expr(S n))(u v:expr n)(e:conv u v):conv(single B v)(single B u):=
 Certificate.endpoints (erase_single _ B v)(erase_single _ B u)
 (reverse(family_equation _ (erase B)(erase u)(erase v)e)).
Lemma family_price n B u v (e:@conv n u v) w
 (pos:1<=w)(s:span B<=w)(old:span u<=w)(new:span v<=w)(fee:cost e<=w):
 cost(family n B u v e)<=32*w*w.
Proof.
 unfold family,family_equation;rewrite endpoints_cost;measure;unfold abs,dummy;cbn [term].
 pose proof(count_cost _ _ _ e);pose proof(erasure_span _ B);pose proof(erasure_span _ u);pose proof(erasure_span _ v).
 assert(count e<=w)by lia.
 assert(1+S(3+term(erase B))<=6*w)by lia.
 pose(mult:=Nat.mul_le_mono _ _ _ _ H3 H4).
 assert(w<=w*w)by nia. nia.
Qed.

Definition children n (f u x y:expr n)(ef:conv f x)(eu:conv u y):conv(application f u)(application x y):=
 compose(operator(erase u)ef)(operand(erase x)eu).
Lemma children_price n f u x y (ef:@conv n f x)(eu:conv u y) w
 (pos:1<=w)(old:span u<=w)(new:span x<=w)(left:cost ef<=w)(right:cost eu<=w):
 cost(children n f u x y ef eu)<=8*w*w.
Proof.
 unfold children;measure;pose proof(count_cost _ _ _ ef);pose proof(count_cost _ _ _ eu).
 pose proof(erasure_span _ u);pose proof(erasure_span _ x);nia.
Qed.

Definition size {n G a b A B f u x y}
 (F:@judgment n G(subject x)(product a b A B)(rank a b))(U:judgment G(subject y)A a)
 (ef:conv f(subject x))(eu:conv u(subject y)):=
 1+span(product a b A B)+span f+span u+mass F+mass U+cost ef+cost eu.

Theorem application n degree G a b A B f u x y
 (F:@judgment n G(subject x)(product a b A B)(rank a b))(U:judgment G(subject y)A a)
 (fm:Certificate.marks F=labels x)(um:Certificate.marks U=labels y)
 (ef:conv f(subject x))(eu:conv u(subject y)):
 result G(subject(finish degree x y))(single B u)b(labels(finish degree x y))
  (TaggedSyntax.application f u)(8192*size F U ef eu*size F U ef eu).
Proof.
 destruct(site n degree G a b A B x y F U fm um)as [p [hit [marked local_fee]]].
 pose(back:=family n B u (subject y)eu).
 pose(before:=children n f u (subject x)(subject y)ef eu).
 exists(convert p back),(compose before hit);split;[exact marked|].
 cbn [mass];rewrite trans_cost;set(w:=size F U ef eu).
 pose(l:=subject_mass _ _ _ _ _ F);pose(r:=subject_mass _ _ _ _ _ U).
 assert(pos:1<=w)by(unfold w,size;lia).
 assert(sB:span B<=w)by(unfold w,size;cbn [span];lia).
 assert(su:1+span u<=w)by(unfold w,size;lia).
 assert(sy:1+span(subject y)<=w)by(unfold w,size;lia).
 assert(sx:span(subject x)<=w)by(unfold w,size;lia).
 assert(de:cost ef<=w /\ cost eu<=w)by(unfold w,size;split;lia).
 destruct de as [df du].
 pose proof(family_price _ B _ _ eu w pos sB ltac:(lia) ltac:(lia) du)as back_fee.
 pose proof(children_price _ _ _ _ _ ef eu w pos ltac:(lia) sx df du)as before_fee.
 pose(left:=span_single _ B(subject y));pose(right:=span_single _ B u).
 pose(inst1:=Nat.mul_le_mono _ _ _ _ sB sy);pose(inst2:=Nat.mul_le_mono _ _ _ _ sB su).
 assert(k:child_size F U<=w)by(unfold w,size,child_size;lia).
 assert(site_fee:mass p+cost hit<=7040*w*w).
 { eapply Nat.le_trans;[exact local_fee|];apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];exact k. }
 fold back in back_fee;fold before in before_fee.
 clear - back_fee before_fee inst1 inst2 left right site_fee pos.
 assert(unit:1<=w*w)by nia.
 change(mass p+cost hit<=(704*10)*w*w)in site_fee.
 rewrite <-!Nat.mul_assoc in site_fee,back_fee,before_fee|-*.
 change(8+span(single B(subject y))+span(single B u)+mass p+cost back+
    S(cost before+cost hit)<=(8*1024)*(w*w)).
 lia.
Defined.
Print Assumptions site.
Print Assumptions application.
