(** Feed the tagger's actual output pair to the one-degree numerical pass. *)
From ManuscriptArithmeticElaboration Require Export PassScopes SortOccurrence Classifier.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets.
From ManuscriptArithmeticPass Require Import PassInduction TotalPass.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticScopeConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.

Definition layer p i a y s := And (Le a (ceiling p)) (And (Le y (ceiling p))
 (And (Le i (height p)) (And (Le (Succ s) i)
 (And (ArithmeticBoundedDigits.digitF (ledger p) (bits p) i a) (RawViews.old a y))))).

Theorem run G p i a y n s h (bg : derives G (TotalPass.background p))
 (funds : derives G (layer p i a y s))
 (scopes : derives G (PassScopes.pair (seed p) (source p) n s h)) :
 derives G (PassInduction.output p a y n s h).
Proof.
 eapply (TotalPass.pass_exists G p i); [exact bg|exact (and_left _ _ _ funds)|
 exact (and_left _ _ _ (and_right _ _ _ funds))|].
 pose (r := and_right _ _ _ (and_right _ _ _ funds)).
 apply and_intro; [exact (and_left _ _ _ r)|].
 apply and_intro; [exact (and_left _ _ _ (and_right _ _ _ r))|].
 pose (last := and_right _ _ _ (and_right _ _ _ r)).
 apply and_intro; [exact (and_left _ _ _ last)|apply and_intro; [exact (and_right _ _ _ last)|exact scopes]].
Qed.

Theorem at_sort G Q R H V S c d D i T n (src : derives G (model Q R (Succ Q)))
 (tags : derives G (SubjectTags.model (Storage.ceiling Q) H))
 (tree : derives G (fact R (Succ Q) Tree [c;tj d D (unary TSort i) T]))
 (raw : derives G (model V S (Succ V))) (lift : derives G (Le Q V))
 (room : derives G (Le (ArithmeticScopeCarrier.scope_limit (Storage.ceiling Q)) V))
 (depth : derives G (Le n (Storage.ceiling Q))) :
 derives G (And (TagPackets.ready_formula Q H c (unary TSort i) SubjectTags.zero_sort)
                (PassScopes.pair V S n (unary TSort i) SubjectTags.zero_sort)).
Proof.
 pose (both := SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ src tags tree).
 pose (tagged := and_left _ _ _ both).
 apply and_intro; [exact tagged|].
 pose (r := and_left _ _ _ tagged).
 pose (x := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 r)).
 pose (h := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 r)).
 pose (fx := ArithmeticScopeCarrier.head_bound _ _ _ _ _ room depth x).
 pose (fh := ArithmeticScopeCarrier.head_bound _ _ _ _ _ room depth h).
 apply and_intro.
 - eapply (Classifier.with_value G Q R i); [exact (and_right _ _ _ both)|].
   intros J f m v gv. unfold PassScopes.scoped; rewrite fact_rename.
   pose proof (m _ src) as src1; rewrite model_rename in src1.
   pose proof (m _ raw) as raw1; rewrite model_rename in raw1.
   eapply (ArithmeticScopeConstructors.leaf J false _ _ _ _ v); [exact raw1| |apply eq_reflexivity|].
   + eapply ArithmeticModelCarrier.original_fact; [exact (m _ lift)|exact src1|exact raw1|exact gv].
   + pose proof (m _ fx) as fit; cbn [rename_formula] in fit; rewrite ArithmeticCallSyntax.invoke_rename in fit;exact fit.
 - exact (ArithmeticScopeConstructors.leaf G false _ _ _ _ Zero raw (PassScopes.zero_row _ _ _ _ raw room) (eq_reflexivity _ _) fh).
Qed.

Theorem original_sort_pass G p i a y n Q R H c d D j T
 (src : derives G (model Q R (Succ Q))) (tags : derives G (SubjectTags.model (Storage.ceiling Q) H))
 (tree : derives G (fact R (Succ Q) Tree [c;tj d D (unary TSort j) T]))
 (bg : derives G (TotalPass.background p)) (lift : derives G (Le Q (seed p)))
 (room : derives G (Le (ArithmeticScopeCarrier.scope_limit (Storage.ceiling Q)) (seed p)))
 (depth : derives G (Le n (Storage.ceiling Q))) (funds : derives G (layer p i a y (unary TSort j))) :
 derives G (And (TagPackets.ready_formula Q H c (unary TSort j) SubjectTags.zero_sort)
  (PassInduction.output p a y n (unary TSort j) SubjectTags.zero_sort)).
Proof.
 pose (service := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bg))).
 pose (fields := at_sort _ _ _ _ _ _ _ _ _ _ _ _ src tags tree service lift room depth).
 apply and_intro; [exact (and_left _ _ _ fields)|].
 eapply run; [exact bg|exact funds|exact (and_right _ _ _ fields)].
Qed.
Print Assumptions at_sort.
Print Assumptions original_sort_pass.
