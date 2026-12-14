(** Ternary graphs in the answer-relative H structure. Read the actual Hw
    code for a triple, including both Kuratowski pair witnesses. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardSets RelativeCardPairs RelativeCardOrdered RelativeCardTables.
Import ListNotations.
Unset Implicit Arguments.
Section Structure.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X:=(hs_carrier M).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation R:=(RelativeHLogic.member B M).
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation reads:=(RelativeRecovery.interpret B M).
Local Abbreviation core:=(RelativeCardCore.core B M).
Local Abbreviation ordered:=(RelativeCardPairs.opair B M).
Local Abbreviation refl:=(RelativeHLogic.refl B M hm).
Local Abbreviation ext:=(hs_extend M).
Local Abbreviation tm:=(hs_term_denote M).
Definition triple a b c t := J(exists u,ordered a b u /\ ordered u c t).
Definition row f a b c := J(exists t,R t f /\ triple a b c t).
Lemma triple_read v a b c t:reads v (h_triple_formula a b c t)<->triple (tm v a)(tm v b)(tm v c)(tm v t).
Proof. unfold h_triple_formula,h_instance;rewrite RelativeHLogic.substitution. unfold h_triple_template,triple.
 rewrite RelativeHLogic.existential. apply RelativeR.congr;split;intros[u h];exists u;
 now rewrite RelativeHLogic.conjunction,!RelativeCardPairs.ordered_read in *. Qed.
Lemma row_read v f a b c:reads v (h_relation_formula f a b c)<->row(tm v f)(tm v a)(tm v b)(tm v c).
Proof. unfold h_relation_formula,h_instance;rewrite RelativeHLogic.substitution. unfold h_relation_template,row.
 rewrite RelativeHLogic.existential. apply RelativeR.congr;split;intros[t h];exists t;
 now rewrite RelativeHLogic.conjunction,triple_read in *. Qed.
Lemma exists_triple a b c (ca:core a)(cb:core b)(cc:core c):J(exists t,core t /\ triple a b c t).
Proof. intro no;apply(RelativeCardPairs.ordered_exists B M hm a b ca cb);intros[u [cu ab]].
 apply(RelativeCardPairs.ordered_exists B M hm u c cu cc);intros[t [ct uc]]. apply no;exists t;split;[exact ct|].
 apply RelativeR.unit;exists u;auto. Qed.
Lemma coordinates a b c x y z t (one:triple a b c t)(two:triple x y z t): E a x /\ E b y /\ E c z.
Proof.
 assert(both:J(E a x /\ E b y /\ E c z)).
 { intro no;apply one;intros[u [ab uc]]. apply two;intros[v [xy vz]].
   destruct(RelativeCardOrdered.coordinates B M hm u c v z t uc vz)as [uv cz].
   pose proof(RelativeCardOrdered.move B M hm a b u a b v(refl a)(refl b)uv ab)as abv.
   destruct(RelativeCardOrdered.coordinates B M hm a b x y v abv xy);auto. }
 repeat split;intro reject;apply both;intros[ax [ay cz]];auto.
Qed.
Definition definable (P:X->X->X->Prop) := exists p v,formula_wf TH p=true /\
 forall a b c,reads(ext a(ext b(ext c v)))p<->P a b c.
Lemma proper P (df:definable P) a b c x y z (ax:E a x)(by_:E b y)(cz:E c z):P a b c->P x y z.
Proof. destruct df as[p [v [_ test]]]. rewrite <- !test.
 assert(ag:forall i,E(ext a(ext b(ext c v))i)(ext x(ext y(ext z v))i)).
 { intros[|[|[|i]]];cbn [hs_extend];[exact ax|exact by_|exact cz|apply refl]. }
 exact(proj1(RelativeDomain.proper B M hm p _ _ ag)). Qed.
End Structure.
Print Assumptions row_read.
Print Assumptions coordinates.
