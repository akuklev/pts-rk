(** Compare an independently selected, measured formation to an original
    principal product in the same telescope. Either premise of the product
    and the independent selection can end in arbitrarily many conversions. *)
From Stdlib Require Import List.
From ManuscriptArithmeticElaboration Require LeafOccurrence SortOccurrence.
From ManuscriptSourceSix Require VariableSelection.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets TagInductionRules.
From ManuscriptFormationHeight Require Depth.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptComparisonCases Require Comparison PairLevel.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation pc := SubjectTags.product_case.
Local Abbreviation U := (unary TSort).
Local Abbreviation v := (unary TVar).
Local Abbreviation ready := TagPackets.ready_formula.
Local Abbreviation prod := TypingProgram.prod.

Lemma product G W H (a:nat->term) X l Y m
 (tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (fit:derives G(Le(SubjectTags.node pc a)W))
 (domain:derives G(ready W H(a 7)X l))(family:derives G(ready W H(a 8)Y m)):
 derives G(ready W H(SubjectTags.node pc a)(prod(a 5)(a 6)X Y)SubjectTags.zero_sort).
Proof.
 pose(b:=TagInductionRules.decorate pc a X l Y m).
 pose(prev:=(LeafOccurrence.evidence_of _ _ _ _ _ _ domain,LeafOccurrence.evidence_of _ _ _ _ _ _ family)
  : RuleStorage.previous G W H pc b).
 exact(LeafOccurrence.formula_of _ _ _ _ _ _ (RuleStorage.seal G W H pc b tags fit prev)).
Qed.

Theorem sort_domain G W R H (a:nat->term) d C i T Y m
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (fit:derives G(Le(SubjectTags.node pc a)W))
 (domain:derives G(row W R Tree[a 7;tj d C(U i)T]))(family:derives G(ready W H(a 8)Y m)):
 derives G(ready W H(SubjectTags.node pc a)(prod(a 5)(a 6)(U i)Y)SubjectTags.zero_sort).
Proof. apply(product G W H a _ SubjectTags.zero_sort _ m tags fit);[|exact family].
 exact(and_left _ _ _(SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw tags domain)). Qed.

Theorem sort_variable G W R H (a:nat->term) d C ds E i j T S
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (fit:derives G(Le(SubjectTags.node pc a)W))
 (domain:derives G(row W R Tree[a 7;tj d C(U i)T]))
 (family:derives G(row W R Tree[a 8;tj ds E(v j)S])):
 derives G(ready W H(SubjectTags.node pc a)(prod(a 5)(a 6)(U i)(v j))SubjectTags.zero_sort).
Proof. eapply sort_domain;[exact raw|exact tags|exact fit|exact domain|].
 exact(VariableSelection.from_tree _ _ _ _ _ _ _ _ _ raw tags family). Qed.

Record measured G (e:nat->term) H d C t p T F l h := {
 typing:derives G(row(e 0)(e 1)Tree[p;tj d C t T]);
 tag:derives G(ready(e 0)H p F l);
 height:derives G(Depth.tree(e 18)(e 19)p h)
}.
Arguments typing {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments tag {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments height {_ _ _ _ _ _ _ _ _ _ _} _.

Record window G (e:nat->term) H d n h k z := {
 models:derives G(PairLevel.resources e H);
 depth:derives G(row(e 0)(e 1)Natural[d;n]);
 span:derives G(Le(Conversion.index e(Add h k))(e 11));
 paid:derives G(Le z(e 12));
 digit:derives G(Conversion.target e(Add h k)z)
}.

Theorem compare G e H d C t p T F l h q S Y m k n z
 (left:measured G e H d C t p T F l h)(right:measured G e H d C t q S Y m k)
 (room:window G e H d n h k z):derives G(Eq F Y).
Proof.
 destruct room as [md num extent fit current].
 exact(and_left _ _ _(Comparison.from_trees G e H h k z p q d C t T S F l Y m n md extent fit current
  (height left)(height right)(typing left)(typing right)num(and_left _ _ _(tag left))(and_left _ _ _(tag right)))).
Qed.
Print Assumptions sort_variable.
Print Assumptions compare.

(** The comparison window is indexed by the two actual certificate heights. *)
Record occurrence G e H d C t p T F l h q S k n z := {
 selected : measured G e H d C t p T F l h;
 principal : derives G(row(e 0)(e 1)Tree[q;tj d C t S]);
 principal_height : derives G(Depth.tree(e 18)(e 19)q k);
 comparison : window G e H d n h k z
}.

Lemma at_selection G e H d C t p T F l h q S k n z Y m
 (site:occurrence G e H d C t p T F l h q S k n z)
 (canonical:derives G(ready(e 0)H q Y m)):derives G(Eq F Y).
Proof.
 destruct site as [old original measured0 room].
 eapply compare;[exact old|constructor;[exact original|exact canonical|exact measured0]|exact room].
Qed.

Theorem chosen_variable_family G e H d C i j p T F l h (a:nat->term) S k n z d0 C0 ds E A B
 (site:occurrence G e H d C(binary TPi(U i)(v j))p T F l h(SubjectTags.node pc a)S k n z)
 (domain:derives G(row(e 0)(e 1)Tree[a 7;tj d0 C0(U i)A]))
 (family:derives G(row(e 0)(e 1)Tree[a 8;tj ds E(v j)B])):
 derives G(Eq F(prod(a 5)(a 6)(U i)(v j))).
Proof.
 destruct site as [old original height0 room].
 destruct room as [md num extent fit current].
 pose(raw:=ManuscriptHeightEquality.Resources.original _ _(and_left _ _ _ md)).
 pose(tagger:=and_left _ _ _(and_right _ _ _ md)).
 pose(tags:=sort_variable _ _ _ _ _ _ _ _ _ _ _ _ _ raw tagger
   (Payment.within _ _ _ _ _ 0 original)domain family).
 eapply compare;[exact old|constructor;[exact original|exact tags|exact height0]|constructor;eassumption].
Qed.
Print Assumptions chosen_variable_family.

(** Two real formations at the same subject. The second can be built with
    [sort_variable] or [sort_domain], including at a nested product. *)
Record reference G t F canonical := {
 registers:nat->term;
 table:term;
 depth_code:term; context_code:term; picked_key:term; picked_type:term;
 mark:term; picked_height:term; root_key:term; root_type:term; root_height:term;
 level:term; slot:term; root_mark:term;
 proofs:occurrence G registers table depth_code context_code t picked_key picked_type F mark
          picked_height root_key root_type root_height level slot;
 tagged_root:derives G(ready(registers 0)table root_key canonical root_mark)
}.
Lemma identifies G t F canonical (ref:reference G t F canonical):derives G(Eq F canonical).
Proof. destruct ref. eapply at_selection;eassumption. Qed.
