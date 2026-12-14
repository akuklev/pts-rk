(** A field may be read in different rank-two algebras. Attach an
    independently constructible proof that any relation preserved by
    their constructors holds between the two readings of this field. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Retained.
From DirectAlgebra Require Import Algebra.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition alg i := [(i,NSort 2);(S i,v i);(S(S i),nArrow(v i)(nArrow(v i)(v i)))].
Definition R a b := napps(v 220)[a;b].
Definition pair_inputs := [(10,v 210);(11,v 210);(12,v 215);(13,v 215);
 (14,R(v 10)(v 12));(15,R(v 11)(v 13))].
Definition fields := alg 210++alg 215++[(220,nArrow(v 210)(nArrow(v 215)(NSort 1)));
 (221,R(v 211)(v 216));(222,npis pair_inputs(R(napps(v 212)[v 10;v 11])(napps(v 217)[v 12;v 13])))].
Definition read i x := napps x(map v[i;S i;S(S i)]).
Definition family := close(NLam 30 Algebra.C(npis fields(R(read 210(v 30))(read 215(v 30)))))eq_refl.
Definition cert {n}(x:Term nat n) := app(lift_closed family)x.
Theorem rank : Typed ε family(Arrow Algebra.cell(𝓤 4)).
Proof. Retained.check_term. Qed.
Definition empty := close(nlams fields(v 221))eq_refl.
Definition args := map(fun x=>v(fst x))fields.
Definition children := [(30,Algebra.C);(31,Algebra.C);(32,NApp(NClosed family)(v 30));(33,NApp(NClosed family)(v 31))].
Definition join := close(nlams(children++fields)(napps(v 222)
 [read 210(v 30);read 210(v 31);read 215(v 30);read 215(v 31);napps(v 32)args;napps(v 33)args]))eq_refl.
Lemma leaf : Typed ε empty(cert Algebra.empty). Proof. Retained.check_term. Qed.
Definition open_join := Run.compile_open(napps(NClosed join)[v 0;v 1]).
Lemma joined : Typed (Algebra.context 7) open_join
 (Arrow(cert(Run.variable 0))(Arrow(cert(Run.variable 1))(cert(Algebra.join(Run.variable 0)(Run.variable 1))))).
Proof. eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition provide t : {u:closed_term|Typed ε u(cert(Algebra.quote t))}.
Proof.
 induction t as [|l [a A] r [b B]].
 - exists empty;apply leaf.
 - pose proof(typing_replace _ _ _ joined 0 ε(fun i=>Algebra.values [l;r](Run.number i))) as H.
   specialize(H ltac:(intro i;rewrite Algebra.lookup,replace_lift_closed,lift_closed_zero;apply Algebra.quote_typed)).
   unfold cert,Algebra.join in H;repeat(rewrite replace_arrow in H||rewrite replace_application in H||rewrite replace_lift_closed in H).
   eexists;eapply arrow_application;[eapply arrow_application;[exact H|exact A]|exact B].
Defined.
Print Assumptions rank.
Print Assumptions provide.
