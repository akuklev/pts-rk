(** Constructive observation at the five calibration pairs. The output
    slots and the NAT margin are arbitrary. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics HSetoidSemantics
 HSetoidScopedSemantics HFullNatGraphs HNativeFullNatSyntax FullNATInterpretation HFiniteMarginSemantics.
From AppendixA Require FiniteModel.
From CutTransfer Require Ground Transfer.
From EqualityPatterns Require Ordinals Countertuple FiniteTruth.
From FiniteArithmetic Require Atoms GraphTable.
From Pi1Comparison Require Diagram.
From Pi1Limits Require ReverseNames ReverseGraphs ReverseSmallArithmetic.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Module F:=FiniteModel.

Section Named.
Variable k m:nat.
Local Abbreviation M := (F.model k).
Variable rho:hs_valuation M.
Variable v:nat->nat.
Hypothesis names:forall i,Atoms.names k (rho i)(v i).
Local Abbreviation standard := (fun i=>N.of_nat(v i)).
Lemma output l z : Atoms.names k(rho l)z <-> z=v l.
Proof.
 unfold Atoms.names;pose proof(names l)as given;unfold Atoms.names in given.
 rewrite given;split;[intro eq;apply Ordinals.ordinal_inj;now symmetry|intros ->;reflexivity].
Qed.
Lemma on_graph o i j l (first:v i<=2)(second:v j<=2):
 hs_formula_denote M rho(full_nat_translation m(GraphTable.field o i j l)) <->
 predicate_arithmetic_denote standard (GraphTable.field o i j l).
Proof.
 rewrite GraphTable.physical. destruct o.
 - change(hfg_add M(rho i)(rho j)(rho l) <-> (N.of_nat(v i)+N.of_nat(v j)=N.of_nat(v l))%N).
   rewrite (ReverseSmallArithmetic.add k (v i)(v j)(rho i)(rho j)(rho l) ltac:(lia) (names i)(names j)),output,<-Nat2N.inj_add;lia.
 - change(hfg_mul M(rho i)(rho j)(rho l) <-> (N.of_nat(v i)*N.of_nat(v j)=N.of_nat(v l))%N).
   unfold hfg_mul;rewrite hns_mul_exact_syntax.
   rewrite (ReverseSmallArithmetic.product k 5 (v i)(v j)(rho i)(rho j)(rho l) ltac:(lia) ltac:(lia) (names i)(names j)),
     output,<-Nat2N.inj_mul;lia.
 - change(hfg_exp M(rho i)(rho l) <-> (N.of_nat 2 ^ N.of_nat(v i)=N.of_nat(v l))%N).
   unfold hfg_exp;rewrite hns_exp_exact_syntax.
   rewrite (ReverseSmallArithmetic.power k 5 (v i)(rho i)(rho l) ltac:(lia) ltac:(lia) (names i)),
     output,<-Nat2N.inj_pow;lia.
Qed.
Lemma column n (c:ReverseGraphs.column n)(x:v 0<=2)(y:v 1<=2):
 hs_formula_denote M rho(full_nat_translation m(ReverseGraphs.atom c)) <->
 predicate_arithmetic_denote standard (ReverseGraphs.atom c).
Proof.
 destruct c as [[] [j hj]|[] [j hj]|[j hj]|[i hi] [j hj]].
 - exact(on_graph GraphTable.plus 1 0 (2+j) y x).
 - exact(on_graph GraphTable.plus 0 1 (2+j) x y).
 - exact(on_graph GraphTable.times 1 0 (2+j) y x).
 - exact(on_graph GraphTable.times 0 1 (2+j) x y).
 - exact(on_graph GraphTable.power 0 0 (2+j) x x).
 - change(rho(2+i)=rho(2+j) <-> N.of_nat(v(2+i))=N.of_nat(v(2+j))).
   rewrite (Atoms.eq_names k _ _ _ _ (names _)(names _));lia.
Qed.
Lemma matrix n (columns:nat->ReverseGraphs.column n) p (x:v 0<=2)(y:v 1<=2):
 let q:=Diagram.body (fun i=>ReverseGraphs.atom(columns i)) p in
 hs_formula_denote M rho (full_nat_translation m q) <-> predicate_arithmetic_denote standard q.
Proof.
 induction p as [i|p ih|p ih q jh];[apply column;assumption| |].
 - cbv zeta in *. set (body:=Diagram.body (fun i=>ReverseGraphs.atom(columns i))) in *.
   change (~hs_formula_denote M rho (full_nat_translation m (body p)) <-> ~predicate_arithmetic_denote standard (body p)).
   tauto.
 - cbv zeta in *. set (body:=Diagram.body (fun i=>ReverseGraphs.atom(columns i))) in *.
   change ((hs_formula_denote M rho (full_nat_translation m (body p)) ->
            hs_formula_denote M rho (full_nat_translation m (body q))) <->
           (predicate_arithmetic_denote standard (body p) -> predicate_arithmetic_denote standard (body q))).
   tauto.
Qed.
End Named.

Lemma pair_small x y : In(x,y)ReverseNames.samples -> x<=2 /\ y<=2.
Proof.
 unfold ReverseNames.samples;cbn [In];intros cases;repeat destruct cases as [pair|cases];
 try contradiction;injection pair;intros;lia.
Qed.

Theorem stage_assignment n (columns:nat->ReverseGraphs.column n) p m b xs
 (x:nth 0 xs 0<=2)(y:nth 1 xs 0<=2)
 (term:Transfer.closed_at(Transfer.classifier(ReverseGraphs.sentence n columns p)m b)):
 predicate_arithmetic_denote (Ground.assignment xs)(Diagram.body(fun i=>ReverseGraphs.atom(columns i))p).
Proof.
 pose(v:=fun i=>nth i xs 0);pose(k:=Ground.largest xs+m).
 assert(room:forall i,v i+m<=k) by (intro i;unfold v,k;pose proof(Ground.fits xs i);lia).
 pose(rho:=fun i=>GraphTable.slot k(v i)).
 assert(names:forall i,Atoms.names k(rho i)(v i)) by (intro i;apply GraphTable.named;specialize(room i);lia).
 apply(proj1(matrix k m rho v names n columns p x y)).
 set (q:=Diagram.body (fun i=>ReverseGraphs.atom(columns i)) p).
 apply (Countertuple.open_prefix k m q (2+n) (fun i=>rho(2+n+i)) rho).
 - reflexivity.
 - intros i _ env same. apply (Ordinals.ordinal_in_domain k m env (v i)
     ltac:(specialize(room i);lia) (room i)). rewrite same;apply F.ext,names.
 - assert(cl:scoped 0(full_nat_translation m (ReverseGraphs.sentence n columns p))=true).
   { apply full_nat_translation_scoped;unfold ReverseGraphs.sentence.
     rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r.
     apply Pi1Comparison.Reflection.scoped_body;intro;apply ReverseGraphs.scoped_atom. }
   exact(proj1(hfm_h_ext_scoped _ _ 0 _ _ cl ltac:(intros;lia))
      (@FiniteTruth.every_level _ m b term k)).
Qed.

Theorem stage_tuple n (columns:nat->ReverseGraphs.column n) p m b xs
 (len:length xs=2+n)(x:nth 0 xs 0<=2)(y:nth 1 xs 0<=2)
 (term:Transfer.closed_at(Transfer.classifier(ReverseGraphs.sentence n columns p)m b)):
 predicate_arithmetic_denote (Ground.assignment xs)(Diagram.body(fun i=>ReverseGraphs.atom(columns i))p).
Proof. exact(stage_assignment n columns p m b xs x y term). Qed.

Theorem stage_test n (columns:nat->ReverseGraphs.column n) p m b
 (term:Transfer.closed_at(Transfer.classifier(ReverseGraphs.sentence n columns p)m b)):
 ReverseGraphs.test n columns p=true.
Proof.
 apply ReverseGraphs.test_spec. intros xs small;pose proof (ReverseGraphs.arity _ _ small) as len.
 destruct small as (x & y & zs & pair & count & cap & ->).
 destruct(pair_small _ _ pair) as [first second].
 exact(stage_tuple n columns p m b _ len first second term).
Qed.
Print Assumptions column.
Print Assumptions stage_tuple.
Print Assumptions stage_test.
