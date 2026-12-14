(** Select one simultaneous decoration of the two quantified domains, the
    open result family, the fixed operator and all numeral/admission seeds. *)
From Stdlib Require Import Logic.ConstructiveEpsilon.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Context.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations.
From Pi1Limits Require Import FixedDegreeAdmitSpecialize FixedDegreeQuoteTyping FixedDegreeQuoteRanks
 FixedDegreeQuoteCompiler FixedDegreeQuoteCheck FixedDegreeQuoteCodec.
Import StructuralCodes.
Definition all_type (B:Term nat 2):Term nat 0:=Π Codes.Domain (Π (Codes.GoodAt Codes.V0) B).
Record port (F:Term nat 0)(B:Term nat 2):Type:=Port {
 arithmetic:FixedDegreeAdmitStock.stock;
 body:expr 2; op:expr 0; grade:nat;
 original_op:OriginalEndpoint.forget op=F;
 original_body:OriginalEndpoint.forget body=B;
 typing:judgment empty op(FixedDegreeAdmitUse.classifier arithmetic grade body)(ScopedEvaluation.rank 3(ScopedEvaluation.rank 12 grade))
}.
Local Abbreviation stock:=FixedDegreeAdmitStock.stock.
Local Abbreviation select_stock:=FixedDegreeAdmitSelect.trial.
Lemma available F B (native:ty 0 ε F(all_type B)):exists i,exists z:port F B,select_stock i=Some(arithmetic _ _ z).
Proof.
 destruct FixedDegreeAdmitStock.tagged_stock as [p [ann good]].
 destruct(FixedDegreeAdmitSelect.represent p)as [i [q [eq [da dp]]]].
 assert(a:tagged ε Codes.Domain (FixedDegreeEmitStock.dom(FixedDegreeAdmitStock.number q)))by(now rewrite da).
 assert(t:tagged ε Codes.Good(FixedDegreeAdmitStock.pred q))by(now rewrite dp).
 pose proof(@wf_empty nat Ranks.RankSorts)as wf.
 destruct(type_is_correct _ _ native wf)as [r formation].
 destruct(Π_inversion Ranks.RankSorts _ _ _ formation)as [n [h [k [_ [dom [fam _]]]]]].
 destruct(Π_inversion Ranks.RankSorts _ _ _ fam)as [s [g [v [_ [oldg [cod _]]]]]].
 pose proof(same_rank _ _ _ _ _ dom Foundations.domain_formation)as eqn;subst n.
 pose proof(same_rank _ _ _ _ _ oldg FixedDegreeAdmitStock.guard_formed)as eqs;subst s.
 pose proof(pi_grade _ _ _ _ _ _ _ fam oldg cod)as eqh;subst h.
 pose proof(pi_grade _ _ _ _ _ _ _ formation dom fam)as eqr;subst r.
 destruct(choose _ _ _ _ cod)as [C c0],(choose _ _ _ _ native)as [f f0].
 assert(guard:tagged (ε & Codes.Domain) (Codes.GoodAt Codes.V0)
 (application(FixedDegreeAdmitStock.up(FixedDegreeAdmitStock.pred q))(variable fzero))).
 { constructor;[exact(FixedDegreeAdmitStock.once _ _ t)|constructor]. }
 assert(cls:tagged ε(all_type B)(FixedDegreeAdmitUse.classifier q g C)).
 { apply product_tag;[exact dom|exact fam|exact a|apply product_tag;assumption]. }
 destruct(elaborate _ _ _ _ native empty wf(fun i=>match i with end) _ _ _ f0 cls formation)as [j].
 exists i,(Port _ _ q C f g(original _ _ _ _ f0)(original _ _ _ _ c0)j);exact eq.
Qed.
Definition finish F B q C f g (j:judgment empty f(FixedDegreeAdmitUse.classifier q g C)(ScopedEvaluation.rank 3(ScopedEvaluation.rank 12 g))):option(port F B).
Proof. destruct(term_dec(OriginalEndpoint.forget f)F);[|exact None].
 destruct(term_dec(OriginalEndpoint.forget C)B);[|exact None]. exact(Some(Port _ _ q C f g e e0 j)). Defined.
Definition trial F B i:option(port F B):=
 w<-ProofBinaryCodec.ProofBinaryCodec.decode i;;
 match w with Pair k(Pair C(Pair f(Pair g j))) =>
 k<-decode_nat k;;q<-select_stock k;;C<-FixedDegreeQuoteCodec.read C 2;;f<-FixedDegreeQuoteCodec.read f 0;;g<-decode_nat g;;
 h<-FixedDegreeQuoteCheck.check j 0 empty f(FixedDegreeAdmitUse.classifier q g C)(ScopedEvaluation.rank 3(ScopedEvaluation.rank 12 g));;
 finish F B q C f g h | _=>None end.
Lemma total F B (native:ty 0 ε F(all_type B)):exists i,found(trial F B i).
Proof.
 destruct(available _ _ native)as [i [[q C f g eqf eqc j] idx]].
 exists(ProofBinaryCodec.ProofBinaryCodec.encode(Pair(encode_nat i)(Pair(FixedDegreeQuoteCodec.write C)(Pair(FixedDegreeQuoteCodec.write f)(Pair(encode_nat g)(tree j)))))).
 unfold trial;rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip;cbn [bind];rewrite nat_roundtrip;cbn [bind].
 cbn [arithmetic] in idx;rewrite idx;cbn [bind];rewrite !FixedDegreeQuoteCodec.roundtrip,nat_roundtrip;cbn [bind].
 destruct(FixedDegreeQuoteCheck.complete _ _ _ _ _ j)as [j' ->];cbn [bind];unfold finish;repeat(destruct term_dec;[|contradiction]);eexists;reflexivity.
Qed.
Definition select F B (native:ty 0 ε F(all_type B)):port F B:=
 let i:=constructive_indefinite_ground_description_nat _ (fun n=>found_dec(trial F B n))(total _ _ native) in
 value_of(trial F B(proj1_sig i))(proj2_sig i).
Definition compile F B (native:ty 0 ε F(all_type B)):=
 let z:=select F B native in FixedDegreeAdmitSpecialize.source (arithmetic _ _ z)(grade _ _ z)(body _ _ z)(op _ _ z)(typing _ _ z).
Print Assumptions compile.
