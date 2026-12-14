From Stdlib Require Import Logic.ConstructiveEpsilon.
From Pi1Limits Require Export FixedDegreeAdmitStock FixedDegreeEmitGround.
From Pi1Limits Require Import FixedDegreeQuoteCodec FixedDegreeQuoteCheck FixedDegreeQuoteCompiler.
From Interpretation_of_R.functional Require Import DirectRCodes.
Import StructuralCodes.
Definition finish (num:FixedDegreeEmitStock.stock) P i h
 (j:judgment empty i (application P(z num))12)
 (q:judgment empty h(product 3 13(dom num)(outer P(s num)))13):option FixedDegreeAdmitStock.stock.
Proof.
 destruct(term_dec(OriginalEndpoint.forget P)Codes.Good);[|exact None].
 destruct(term_dec(OriginalEndpoint.forget i)Codes.good_zero_proof);[|exact None].
 destruct(term_dec(OriginalEndpoint.forget h)Codes.good_succ_proof);[|exact None].
 exact(Some(FixedDegreeAdmitStock.Stock num P i h e e0 e1 j q)).
Defined.
Definition trial n:option FixedDegreeAdmitStock.stock :=
 w<-ProofBinaryCodec.ProofBinaryCodec.decode n;;
 match w with Pair (Pair A(Pair z s)) (Pair(Pair zj sj)(Pair(Pair P(Pair i h))(Pair ij hj))) =>
 A<-FixedDegreeQuoteCodec.read A 0;;z<-FixedDegreeQuoteCodec.read z 0;;s<-FixedDegreeQuoteCodec.read s 0;;P<-FixedDegreeQuoteCodec.read P 0;;i<-FixedDegreeQuoteCodec.read i 0;;h<-FixedDegreeQuoteCodec.read h 0;;
 zj<-FixedDegreeQuoteCheck.check zj 0 empty z A 3;;sj<-FixedDegreeQuoteCheck.check sj 0 empty s(product 3 3 A(ren fsucc A))4;;
 ij<-FixedDegreeQuoteCheck.check ij 0 empty i(application P z)12;;hj<-FixedDegreeQuoteCheck.check hj 0 empty h(product 3 13 A(outer P s))13;;
 match term_dec(OriginalEndpoint.forget A)Codes.Domain,term_dec(OriginalEndpoint.forget z)Codes.zero,term_dec(OriginalEndpoint.forget s)Codes.successor with
 |Specif.left a,Specif.left b,Specif.left c=>finish (FixedDegreeEmitStock.Stock A z s a b c zj sj) P i h ij hj
 |_,_,_=>None end | _=>None end.
Lemma represent (p:FixedDegreeAdmitStock.stock):exists n q, trial n=Some q /\
 dom(FixedDegreeAdmitStock.number q)=dom(FixedDegreeAdmitStock.number p) /\
 FixedDegreeAdmitStock.pred q=FixedDegreeAdmitStock.pred p.
Proof.
 destruct p as [[A z s ea ez es zj sj] P i h ep ei eh ij hj].
 exists(ProofBinaryCodec.ProofBinaryCodec.encode(Pair(Pair(FixedDegreeQuoteCodec.write A)(Pair(FixedDegreeQuoteCodec.write z)(FixedDegreeQuoteCodec.write s)))
 (Pair(Pair(tree zj)(tree sj))(Pair(Pair(FixedDegreeQuoteCodec.write P)(Pair(FixedDegreeQuoteCodec.write i)(FixedDegreeQuoteCodec.write h)))(Pair(tree ij)(tree hj)))))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind].
 rewrite !FixedDegreeQuoteCodec.roundtrip;cbn [bind].
 destruct(FixedDegreeQuoteCheck.complete _ _ _ _ _ zj)as [zj' ->],(FixedDegreeQuoteCheck.complete _ _ _ _ _ sj)as [sj' ->].
 cbn [bind FixedDegreeEmitStock.dom FixedDegreeEmitStock.z FixedDegreeEmitStock.s] in *.
 change(judgment empty i(application P z)12) in ij.
 change(judgment empty h(product 3 13 A(outer P s))13) in hj.
 destruct(FixedDegreeQuoteCheck.complete _ _ _ _ _ ij)as [ij' ->],(FixedDegreeQuoteCheck.complete _ _ _ _ _ hj)as [hj' ->].
 cbn [bind];repeat(destruct term_dec;[|contradiction]);unfold finish;repeat(destruct term_dec;[|contradiction]);eexists;split;[reflexivity|split;reflexivity].
Qed.
Lemma total:exists n,found(trial n).
Proof. destruct FixedDegreeAdmitStock.available as [q];destruct(represent q)as [n [v [eq _]]];exists n,v;exact eq. Qed.
Definition constants:FixedDegreeAdmitStock.stock :=
 let i:=constructive_indefinite_ground_description_nat _ (fun n=>found_dec(trial n)) total in
 value_of(trial(proj1_sig i))(proj2_sig i).
Print Assumptions constants.
