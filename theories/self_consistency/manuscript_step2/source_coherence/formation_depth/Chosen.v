(** Choose all three sides simultaneously. Every induction call is to an
    immediate typing or equality premise of the original derivation. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ArithmeticTreeCodes.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular.
From ManuscriptFormationDepth Require Import Transform Cut Change Lookup Parts Input.
Import ListNotations.
Local Abbreviation enc:=ArithmeticTreeCodes.encode.
Local Abbreviation qt:=ExplicitProofChecker.quote_typing.
Local Abbreviation qe:=ExplicitProofChecker.quote_equality.
Local Abbreviation qw:=ExplicitProofChecker.quote_context.
Definition paid {n G t u T} (s:@sides n G t u T) x:=
 ht(left s)<=x /\ ht(right s)<=x /\ ht(proof(classifier s))<=x.
Definition fee x:=x+(2+x)*x+16.
Lemma cover x:fee x<=ceiling x.
Proof. unfold fee,ceiling;change(x+(2+x)*x+16<=(4+x)*((4+x)*((4+x)*((4+x)*1))));nia. Qed.
Local Ltac deposit xs x:=
 lazymatch xs with
 |nil=>idtac
 |?c::?rest=>let h:=fresh "credit" in let raw:=fresh "raw_depth" in
   lazymatch c with
   |qw ?p=>pose proof(proj1 Input.input _ _ p)as raw
   |qt ?p=>pose proof(proj1(proj2 Input.input)_ _ _ _ p)as raw
   |qe ?p=>pose proof(proj2(proj2 Input.input)_ _ _ _ _ p)as raw
   end;assert(h:enc c<=x)by(unfold x;apply children_paid;simpl;tauto);deposit rest x
 end.
Local Ltac open_site:=
 cbn[qt qe];lazymatch goal with |-context[enc(ExplicitProofChecker.node ?r ?xs)] =>
 let x:=fresh "m" in set(x:=maximum xs);
 let room:=fresh "room" in
 pose proof(Nat.le_trans _ _ _ (cover x)(Input.room r xs))as room;
 deposit xs x
 end.
Local Ltac split_fee:=
 unfold paid;cbn[left right classifier proof he ht hw];repeat split.
Lemma capped z a v base out (bound:out <= base+a*v) (B:base<=1+z)(A:a<=2+z)(V:v<=z):
 out<=1+z+(2+z)*z.
Proof. pose proof(Nat.mul_le_mono _ _ _ _ A V);lia. Qed.
Lemma base_fee z : z <= fee z.
Proof. unfold fee;lia. Qed.
Lemma product_fee z : 1+z+(2+z)*z <= fee z.
Proof. unfold fee;lia. Qed.
Local Ltac finish:=
 lazymatch goal with z:=maximum _ |- _ =>
 eapply Nat.le_trans with (m:=fee z);[|assumption];
 first [apply Nat.le_trans with (m:=z);[eassumption|apply base_fee]
 |apply Nat.le_trans with (m:=z);[eapply Nat.le_trans;[eassumption|eassumption]|apply base_fee]
 |apply Nat.le_trans with (m:=1+z+(2+z)*z);[assumption|apply product_fee]|unfold fee;
 repeat match goal with |-context[Nat.max ?p ?q]=>destruct(Nat.max_spec p q)as [[? ->]|[? ->]] end;
 nia] end.
Local Ltac cut_witness arg body v :=
 let bound:=fresh "cut_depth" in destruct(Cut.ty arg body) as [v bound];unfold Cut.rate in bound;
 let ctx:=fresh "context_depth" in pose proof(Lookup.context_height _ _ _ _ arg)as ctx;
 lazymatch goal with z:=maximum _ |- _=>
 let c:=fresh "cut_paid" in pose proof(capped z (S(ht arg)) (ht body) (hw(ctx_of arg)) (ht v) bound
   ltac:(lia) ltac:(lia) ltac:(lia))as c end.
Local Ltac parts p d h :=
 let inv:=fresh "parts_depth" in pose proof(Parts.inverted _ _ _ _ p)as inv;
 destruct(apart p)as [d h];cbn[Parts.cap fst snd] in inv;destruct inv.
Fixpoint regular {n G t T}(p:@E.typ n G t T){struct p}:formed _ G T(enc(qt p))
 with ends {n G t u T}(e:@E.equal n G t u T){struct e}:
 {s:Regular.sides G t u T|paid s(enc(qe e))}.
Proof.
 - destruct p as [n G i w|n G i w|n G A B a b d f|n G A B t a b d f pt|
   n G A B f x op arg|n G t A B a p e];unfold formed;open_site.
   + exists(form 0(E.typ_sort G 0 w));split_fee;finish.
   + destruct(Lookup.select _ _ w i)as [s hs];exists s;finish.
   + pose proof(Lookup.context_height _ _ _ _ d).
     exists(form 0(E.typ_sort G _ (ctx_of d)));split_fee;finish.
   + exists(form _ (E.typ_product G A B a b d f));split_fee;finish.
   + destruct(@regular _ _ _ _ op)as [opform cop].
     parts (proof opform) d h. cut_witness arg (proof h) v.
     exists(form(grade h)v);cbn[proof]. finish.
   + destruct(@ends _ _ _ _ _ e)as [s [l [r cl]]].
     exists(form a(right s));cbn[proof];finish.
 - destruct e as [n G t T p|n G x y T e|n G x y z T e f|n G A B t u a b d f pt arg|
   n G A A' B B' a b d f|n G A A' B t t' a b d f h|n G A B g h u v f x|
   n G t u T T' a f d];open_site.
   + destruct(@regular _ _ _ _ p)as [s hs];exists(pack p p s);split_fee;finish.
   + destruct(@ends _ _ _ _ _ e)as [s [l [r cl]]];exists(pack(right s)(left s)(classifier s));split_fee;finish.
   + destruct(@ends _ _ _ _ _ e)as [s [l [r cl]]];destruct(@ends _ _ _ _ _ f)as [v [ll [rr cc]]].
     exists(pack(left s)(right v)(classifier s));split_fee;finish.
   + cut_witness arg pt body. cut_witness arg f cod.
     exists(pack(E.typ_application G A B _ u(E.typ_lambda _ _ _ _ _ _ d f pt)arg)body(form b cod));split_fee;finish.
   + destruct(@ends _ _ _ _ _ d)as [s [l [r cl]]];destruct(@ends _ _ _ _ _ f)as [v [ll [rr cc]]].
     destruct(Parts.move d(right s)(right v))as [cod price].
     pose proof(capped m _ _ _ _ price ltac:(lia) ltac:(lia) ltac:(lia)). pose proof(Lookup.context_height _ _ _ _ (left s)).
     exists(pack(E.typ_product G A B a b(left s)(left v))(E.typ_product G A' B' a b(right s)cod)
              (form 0(E.typ_sort G _ (ctx_of(left s)))));split_fee;finish.
   + destruct(@ends _ _ _ _ _ d)as [s [l [r cl]]];destruct(@ends _ _ _ _ _ f)as [v [ll [rr cc]]].
     destruct(Parts.move d(right s)h)as [cod fc];destruct(Parts.move d(right s)(right v))as [body fb].
     pose proof(capped m _ _ _ _ fc ltac:(lia) ltac:(lia) ltac:(lia)).
     pose proof(capped m _ _ _ _ fb ltac:(lia) ltac:(lia) ltac:(lia)).
     exists(pack(E.typ_lambda G A B t a b(left s)h(left v))
       (E.typ_conversion _ _ _ _ _ (E.typ_lambda G A' B t' a b(right s)cod body)
         (E.equal_symmetric _ _ _ _ (E.equal_product G A A' B B a b d(E.equal_reflexive _ _ _ h))))
       (form _(E.typ_product _ _ _ _ _ (left s)h)));split_fee;finish.
   + destruct(@ends _ _ _ _ _ f)as [fn [l [r cl]]];destruct(@ends _ _ _ _ _ x)as [args [ll [rr cc]]].
     parts (proof(classifier fn)) d cod.
     pose(edge:=instance_eq(proof d)(proof cod)(left args)(right args)x).
     assert(transport:he edge<=m+8)by(apply Parts.instance_bound;lia).
     cut_witness (left args)(proof cod)v0.
     exists(pack(E.typ_application _ _ _ _ _(left fn)(left args))
       (E.typ_conversion _ _ _ _ _(E.typ_application _ _ _ _ _(right fn)(right args))(E.equal_symmetric _ _ _ _ edge))
       (form(grade cod)v0));split_fee;finish.
   + destruct(@ends _ _ _ _ _ f)as [old [l [r cl]]];destruct(@ends _ _ _ _ _ d)as [dom [ll [rr cc]]].
     exists(pack(E.typ_conversion _ _ _ _ _(left old)d)(E.typ_conversion _ _ _ _ _(right old)d)(form a(right dom)));split_fee;finish.
Defined.
Print Assumptions regular.
Print Assumptions ends.
