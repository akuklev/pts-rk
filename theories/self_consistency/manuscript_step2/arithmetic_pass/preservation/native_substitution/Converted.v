(** Contract a native six-rule redex when its operator has passed through an
    arbitrary conversion spine. Use the actual signed projections on each side. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice SourcePayload.
From ManuscriptPricedSubstitution Require Import Certificate Projection.

Definition lambda_view {n} (G:telescope n) (s T:expr n) (line:Term nat n) budget : Type :=
 match s with
 | abstraction A t =>
     {a & {b & {B & {body:judgment (extend G A a) t B b &
       {e:conv (product a b A B) T |
         line=lam (tags a b)(marks body) /\
         mass body<=budget /\ mass body+span(product a b A B)+cost e<=3*budget}}}}}
 | _ => unit
 end.

Lemma follow n (G:telescope n) s A B line budget (e:conv A B):
 lambda_view G s A line budget ->
 lambda_view G s B line (8+span A+span B+budget+cost e).
Proof.
 destruct s;cbn [lambda_view];intro v;try exact tt.
 destruct v as [i [j [P [child [edge [same [small paid]]]]]]].
 exists i,j,P,child,(compose edge e);split;[exact same|split;[lia|rewrite trans_cost;lia]].
Defined.

Theorem invert n G s T g (p:@judgment n G s T g):
 lambda_view G s T (marks p)(mass p).
Proof.
 induction p;try exact tt.
 - exists a,b,B,p,(identical(erase(product a b A B)));split;[reflexivity|].
   split;[cbn [mass];lia|].
   rewrite refl_cost;pose proof(erasure_span _ (product a b A B));cbn [mass span] in *;lia.
 - exact(follow _ _ _ _ _ _ _ c IHp).
Defined.

Definition body_wire {n} (x:Term nat n):Term nat(S n):=
 match x with lam _ b=>b | _=>𝓤 0 end.

Definition size {n G A t c d C D u}
 (op:@judgment n G(abstraction A t)(product c d C D)(rank c d))(arg:judgment G u C c):=
 1+mass op+mass arg+span(product c d C D).

From ManuscriptPricedSubstitution Require Substitution.

Theorem contract n G A t c d C D u
 (op:@judgment n G(abstraction A t)(product c d C D)(rank c d))(arg:judgment G u C c) :
 output G(single t u)(single D u)d (subst(body_wire(marks op))(marks arg))
   (7024*size op arg*size op arg).
Proof.
 destruct(invert _ _ _ _ _ op)as [a [b [B [body [e [line [bodycost invcost]]]]]]].
 pose proof(Projection.both _ _ _ _ _ _ _ _ _ e)as prices.
 destruct(product_fields n a b c d A C B D e)as [[[ea eb] da] db].
 cbn [fst snd] in prices;destruct prices as [domain codomain];subst a b.
 pose(input:=convert arg(reverse da)).
 destruct(Substitution.instantiate _ _ _ _ _ _ _ _ body input)as [out [labels bill]].
 pose(edge:=substitute_edge _ _ (fin_match u variable) _ _ db).
 exists(convert out edge);split.
 - change(marks out=subst(body_wire(marks op))(marks arg));rewrite line;exact labels.
 - set(w:=size op arg).
   pose(U:=subject_mass _ _ _ _ _ arg).
   assert(fields:Projection.allowance _ _ _ _ _ _ _ _ _ e<=3500*w).
   { unfold Projection.allowance,w,size;lia. }
   assert(argcost:mass input<=3512*w).
   { unfold input;cbn [mass];rewrite sym_cost;unfold w,size in *;cbn [span] in *;lia. }
   assert(edgecost:cost edge<=cost db*(1+span u)).
   { apply substitute_conversion;[lia|intros i;dependent elimination i as [fzero|fsucc i];cbn [fin_match span];lia]. }
   pose(left:=span_single _ B u);pose(right:=span_single _ D u).
   change(8+span(single B u)+span(single D u)+mass out+cost edge<=7024*w*w).
   assert(scale:1<=w /\ span B+span D<=4*w /\ mass body<=w /\ 1+span u<=w).
   { unfold w,size;cbn [span] in *;repeat split;try lia. }
   destruct scale as [pos [sd [mb su]]].
   assert(bout:mass out<=3512*w*w)by(eapply Nat.le_trans;[exact bill|];nia).
   assert(eqout:cost edge<=3500*w*w)by(eapply Nat.le_trans;[exact edgecost|];nia).
   pose(spans:=Nat.mul_le_mono _ _ _ _ sd su).
   rewrite Nat.mul_add_distr_r in spans.
   assert(both:span(single B u)+span(single D u)<=4*w*w)by lia.
   clear - pos both bout eqout.
   assert(square:1<=w*w)by nia.
   rewrite <-!Nat.mul_assoc in both,bout,eqout|-*.
   change(8+span(single B u)+span(single D u)+mass out+cost edge<=(3512+3500+4+8)*(w*w)).
   lia.
Defined.
Print Assumptions invert.
Print Assumptions contract.
