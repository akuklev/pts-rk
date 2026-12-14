(** Simultaneously choose the literal operator and numeral domain. A
    standard function may have an arbitrary dependent codomain. *)
From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Logic.ConstructiveEpsilon.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations.
From PTSrk Require Import -(notations) Context.
From Pi1Limits Require Import FixedDegreeEmitStock FixedDegreeQuoteTyping FixedDegreeQuoteRanks
 FixedDegreeQuoteCompiler FixedDegreeQuoteCodec FixedDegreeQuoteCheck.
Import StructuralCodes.

Record port (F:Term nat 0)(B:Term nat 1):Type:=Port {
  numbers:stock; op:expr 0; family:expr 1; grade:nat;
  original_operator:forget op=F; original_family:forget family=B;
  operator_row:judgment empty op (product 3 grade(dom numbers)family)(rank 3 grade)
}.
Arguments numbers {_ _} _. Arguments op {_ _} _. Arguments family {_ _} _.
Arguments grade {_ _} _. Arguments operator_row {_ _} _.
Lemma with_domain A (ann:tagged ε Codes.Domain A):
 exists z s, exists j:judgment empty z A 3, exists q:judgment empty s(product 3 3 A(ren fsucc A))4,
 forget z=Codes.zero /\ forget s=Codes.successor.
Proof.
 destruct (choose _ _ _ _ Foundations.zero_typed) as [v zv],
 (choose _ _ _ _ Foundations.successor_typed) as [f sf].
 assert(emp:aligned ε empty) by (intros i;inversion i).
 pose proof(FixedDegreeQuoteRanks.renamed _ _ _ _ ann _ _ fsucc (typed_ren_shift _ Codes.Domain)) as up.
 pose proof(Typing.weakening Ranks.RankSorts _ _ Codes.Domain Foundations.domain_formation) as wu.
 pose(pr:=product_tag ε _ _ 3 3 A (ren fsucc A) Foundations.domain_formation wu ann up).
 destruct(elaborate _ _ _ _ Foundations.zero_typed _ wf_empty emp _ _ _ zv ann Foundations.domain_formation)as [j].
 destruct(elaborate _ _ _ _ Foundations.successor_typed _ wf_empty emp _ _ 4 sf pr
 (typ_Π 3 3 4 Foundations.domain_formation wu eq_refl))as [q].
 exists v,f,j,q;split;eapply original;eassumption.
Qed.
Lemma available F B (p:ty 0 ε F (Π Codes.Domain B)):inhabited(port F B).
Proof.
 pose proof(@wf_empty nat Ranks.RankSorts)as wf.
 destruct(type_is_correct _ _ p wf) as [g formed].
 destruct(choose _ _ _ _ p)as [fn fn0],(choose _ _ _ _ formed)as [T typedT].
 pose proof typedT as inv;dependent elimination inv.
 match goal with ha:ty 0 ε Codes.Domain (𝓤 ?i),hb:ty _ _ ?B (𝓤 ?j),ann:tagged ε Codes.Domain ?A |- _ =>
 assert(eqi:i=3)by(eapply same_rank;[exact ha|exact Foundations.domain_formation]);subst i;
 pose proof(pi_grade _ _ _ _ _ _ _ formed ha hb)as eqg;subst g;
 destruct(with_domain A ann)as [z [s [zj [sj [ez es]]]]];
 destruct(elaborate _ _ _ _ p empty wf (fun i=>match i with end) _ _ _ fn0 typedT formed)as [oj];
 constructor;refine(Port F B (Stock A z s (original _ _ _ _ ann)ez es zj sj) fn _ _ (original _ _ _ _ fn0) _ oj);
 eapply original;eassumption end.
Qed.
Definition finish F B A z s f v g (j:judgment empty z A 3)
 (q:judgment empty s(product 3 3 A(ren fsucc A))4)
 (p:judgment empty f(product 3 g A v)(rank 3 g)):option(port F B).
Proof.
 destruct(term_dec(forget A)Codes.Domain)as [ea|];[|exact None].
 destruct(term_dec(forget z)Codes.zero)as [ez|];[|exact None].
 destruct(term_dec(forget s)Codes.successor)as [es|];[|exact None].
 destruct(term_dec(forget f)F)as [ef|];[|exact None].
 destruct(term_dec(forget v)B)as [ev|];[|exact None].
 exact(Some(Port _ _ (Stock A z s ea ez es j q) f v g ef ev p)).
Defined.
Definition trial F B i:option(port F B):=
 w<-ProofBinaryCodec.ProofBinaryCodec.decode i;;
 match w with Pair(Pair A(Pair z s))(Pair(Pair f(Pair v g))(Pair j(Pair q p)))=>
 A<-FixedDegreeQuoteCodec.read A 0;;z<-FixedDegreeQuoteCodec.read z 0;;s<-FixedDegreeQuoteCodec.read s 0;;
 f<-FixedDegreeQuoteCodec.read f 0;;v<-FixedDegreeQuoteCodec.read v 1;;g<-decode_nat g;;
 j<-FixedDegreeQuoteCheck.check j 0 empty z A 3;;
 q<-FixedDegreeQuoteCheck.check q 0 empty s(product 3 3 A(ren fsucc A))4;;
 p<-FixedDegreeQuoteCheck.check p 0 empty f(product 3 g A v)(rank 3 g);;
 finish F B A z s f v g j q p | _=>None end.
Lemma total F B (p:ty 0 ε F(Π Codes.Domain B)):exists i,found(trial F B i).
Proof.
 destruct(available _ _ p)as [[[A z s ea ez es j q] f v g ef ev h]].
 exists(ProofBinaryCodec.ProofBinaryCodec.encode(Pair(Pair(write A)(Pair(write z)(write s)))
 (Pair(Pair(write f)(Pair(write v)(encode_nat g)))(Pair(tree j)(Pair(tree q)(tree h)))))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind].
 rewrite !FixedDegreeQuoteCodec.roundtrip,nat_roundtrip;cbn [bind].
 destruct(FixedDegreeQuoteCheck.complete _ _ _ _ _ j)as [j' ->],
 (FixedDegreeQuoteCheck.complete _ _ _ _ _ q)as [q' ->].
 change (judgment empty f(product 3 g A v)(rank 3 g)) in h.
 cbn [bind].
 change(found(p0<-FixedDegreeQuoteCheck.check(tree h)0 empty f(product 3 g A v)(rank 3 g);;finish F B A z s f v g j' q' p0)).
 destruct(FixedDegreeQuoteCheck.complete _ _ _ _ _ h)as [h' ->].
 cbn [bind];unfold finish;repeat(destruct term_dec;[|contradiction]);eexists;reflexivity.
Qed.
Definition select F B (p:ty 0 ε F(Π Codes.Domain B)):port F B:=
 let i:=constructive_indefinite_ground_description_nat _ (fun n=>found_dec(trial F B n))(total _ _ p) in
 value_of(trial F B(proj1_sig i))(proj2_sig i).
Print Assumptions select.
