(** The bound reported to EA uses the physical source term. The table stores
    the chosen proof at its actual numerical height. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitRuleCodes ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticNumeralDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticAdditionCancellation ArithmeticDigitBounds ExplicitProofChecker.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular.
From ManuscriptFormationDepth Require Import Transform Quoted Cut Lookup Parts Input.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma value G c:derives G(Eq(literal c)(numeral(encode c))).
Proof.
 induction c as [t|p hp q hq];[apply eq_reflexivity|].
 cbn[literal encode];unfold pair_term,pair.
 pose proof(transitivity _ _ _ _ (addition G _ _ _ _ hp hq)(ArithmeticNumeralDeductions.add _ _ G))as sum.
 pose proof(transitivity _ _ _ _ (multiplication G _ _ _ _ sum sum)(ArithmeticNumeralDeductions.multiply _ _ G)) as sq.
 pose proof(transitivity _ _ _ _ (addition_right G _ _ (numeral 32) sq)(ArithmeticNumeralDeductions.add _ _ G))as tag.
 exact(transitivity _ _ _ _ (addition G _ _ _ _ tag hp)(ArithmeticNumeralDeductions.add _ _ G)).
Qed.
Definition bound G h c (le:h<=encode c):derives G(Le(numeral h)(literal c)):=
 right_equality _ _ _ _ (symmetry _ _ _ (value G c))(ArithmeticTreeDeductions.numeral_order _ _ le G).
Local Abbreviation qt:=ExplicitProofChecker.quote_typing.
Definition base {n D t T}(p:@E.typ n D t T):=Add(literal(qt p))(numeral(ht p)).
Definition packet {n D t T}(p:@E.typ n D t T)c V H:=
 And(Depth.tree V H(literal(qt p))(numeral(ht p)))(Le(numeral(ht p))(literal c)).
Definition certify {n D t T}(p:@E.typ n D t T)c (le:ht p<=encode c) G V H
 (M:derives G(Depth.model V H))(room:derives G(Le(Workspace.price(base p))V)):derives G(packet p c V H).
Proof.
 apply and_intro;[|apply bound,le].
 eapply(fst(snd Quoted.certificate) _ _ _ _ p _ _ _ _ M room);
 [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition below {n D t T}(p:@E.typ n D t T)c:Type:=
 ((ExplicitProofChecker.check(qt p)=true)*
 (forall G V H,derives G(Depth.model V H)->derives G(Le(Workspace.price(base p))V)->derives G(packet p c V H)))%type.
Definition accepted {n D t T}(p:@E.typ n D t T)c(le:ht p<=encode c):below p c:=
 (proj2(ExplicitProofChecker.typing_quotation_checked _ _ _ _ p),certify p c le).
Definition lookup n D (w:@E.wf n D)i:
 sigT(fun f:formation D (D!!i)=>below(proof f)(qt(E.typ_variable D i w))).
Proof.
 destruct(Lookup.select _ _ w i)as [f le];exists f;apply accepted.
 pose proof(proj1 Input.input _ _ w)as price.
 pose(q:=ExplicitProofChecker.quote_context w).
 change(ht(proof f)<=encode(ExplicitProofChecker.node(ExplicitRuleCodes.RVariable D i)(q::nil))).
 eapply Nat.le_trans;[|apply Input.room]. pose proof(Input.children_paid (q::nil) q (or_introl eq_refl)).
 fold q in price. unfold Input.ceiling. set(x:=Input.maximum(q::nil))in *. change(ht(proof f)<=(4+x)*((4+x)*((4+x)*((4+x)*1))));nia.
Defined.
Print Assumptions certify.
Print Assumptions lookup.
