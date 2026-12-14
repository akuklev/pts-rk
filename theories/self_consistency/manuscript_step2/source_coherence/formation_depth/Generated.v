(** Ground clients of the chosen original witnesses. The application site
    exposes the actual codomain cut and the tag equation used by beta_tags. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes ArithmeticTreeCodes.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular Coherence Substitution.
From ManuscriptWeakHead Require TaggedSyntax.
From ManuscriptFormationDepth Require Import Transform Cut Lookup Parts Input Receipt Chosen.
Import ListNotations.
Local Abbreviation qt:=ExplicitProofChecker.quote_typing.
Local Abbreviation qe:=ExplicitProofChecker.quote_equality.
Local Abbreviation enc:=ArithmeticTreeCodes.encode.
Definition regular {n G t T}(p:@E.typ n G t T):
 {f:formation G T & below(proof f)(qt p)}.
Proof. destruct(Chosen.regular p)as [f paid];exists f;apply accepted,paid. Defined.
Definition ends {n G t u T}(e:@E.equal n G t u T):
 {s:Regular.sides G t u T & (below(left s)(qe e)*(below(right s)(qe e)*below(proof(classifier s))(qe e)))%type}.
Proof. destruct(Chosen.ends e)as [s [l [r c]]];exists s;exact(accepted _ _ l,(accepted _ _ r,accepted _ _ c)). Defined.
Section Application.
Context {n}{G:Ctx nat n}{A B f u}(op:E.typ G f(Π A B))(arg:E.typ G u A).
Definition source:=qt(E.typ_application _ _ _ _ _ op arg).
Record site:Type:=selected {
 function_formation:formation G (Π A B);
 domain:formation G A;
 codomain:formation(Context.cons G A)B;
 result:E.typ G (subst B u)(𝓤(grade codomain));
 function_paid:below(proof function_formation)source;
 domain_paid:below(proof domain)source;
 codomain_paid:below(proof codomain)source;
 result_paid:below result source;
 agreement:TaggedSyntax.single(tag(proof codomain))(tag arg)=tag result
}.
Definition application:site.
Proof.
 destruct(Chosen.regular op)as [f0 fare].
 pose proof(Parts.inverted _ _ _ _ (proof f0)) as parts.
 destruct(apart(proof f0))as [d b];cbn[Parts.cap fst snd]in parts;destruct parts as [ad bd].
 destruct(Cut.ty arg(proof b))as [v paid].
 apply(selected f0 d b v);[apply accepted|apply accepted|apply accepted|apply accepted|
 exact(snd(Substitution.beta_tags _ _ _ _ _ _ (proof b)arg _ v))].
 all:set(m:=Input.maximum[qt op;qt arg]);assert(O:enc(qt op)<=m)by(unfold m;apply Input.children_paid;simpl;tauto);
 assert(A0:enc(qt arg)<=m)by(unfold m;apply Input.children_paid;simpl;tauto);
 unfold source;cbn[qt];eapply Nat.le_trans;[|exact(Nat.le_trans _ _ _ (Chosen.cover m)(Input.room _ _))].
 1-3:eapply Nat.le_trans;[|apply Chosen.base_fee];lia.
 pose proof(proj1(proj2 Input.input)_ _ _ _ arg)as harg.
 pose proof(Lookup.context_height _ _ _ _ arg)as ctx.
 unfold Cut.rate in paid;eapply Nat.le_trans;[|apply Chosen.product_fee].
 eapply (Chosen.capped m _ _ _ _ paid);lia.
Defined.
End Application.
Print Assumptions regular.
Print Assumptions ends.
Print Assumptions application.
