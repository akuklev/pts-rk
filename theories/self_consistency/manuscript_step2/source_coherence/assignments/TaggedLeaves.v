(** Physical variable leaves of beta_tags, including the untouched variable
    introduced below the cutoff. Both tagger outputs are the written
    variable, so the tag substitution also acts on the active variable mark. *)
From Stdlib Require Import List.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptObservationCost Require Payment.
From ManuscriptSourceAssignments Require LookupCut.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticSubstitutionConstructors ArithmeticSubstitutionVariableValues
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticEquality ArithmeticLogicalDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op args := (fact R (Succ W) op args).
Local Abbreviation var := (unary TVar).
Local Abbreviation ext := (binary GExtend).

Definition registers d D a X p i := nth i [tj d D (var a) X;d;D;a;p] Zero.
Definition proof d D a X p := SubjectTags.node SubjectTags.variable_case (registers d D a X p).
Definition tags Q H d D a X p := SubjectTags.row (Storage.ceiling Q) H (proof d D a X p) (var a) (var a).

Lemma physical G Q O H d D a X p (tagger : derives G (SubjectTags.model (Storage.ceiling Q) H))
 (tree : derives G (row Q O Tree [proof d D a X p;tj d D (var a) X])) :
 derives G (tags Q H d D a X p).
Proof.
 destruct (RuleStorage.seal G Q H SubjectTags.variable_case (registers d D a X p) tagger
   (Payment.within _ _ _ _ _ 0 tree) tt) as [written paid marks]. exact written.
Qed.

Theorem predecessor G Q O H W R d d' D B i a b h l C u tagged p q
 (raw : derives G (model Q O (Succ Q))) (dst : derives G (model W R (Succ W)))
 (tagger : derives G (SubjectTags.model (Storage.ceiling Q) H))
 (left : derives G (row Q O Tree [proof d (ext D B) a h p;tj d (ext D B) (var a) h]))
 (right : derives G (row Q O Tree [proof d' D b C q;tj d' D (var b) C]))
 (upper : derives G (row Q O Lookup [ext D B;Succ i;h])) (lower : derives G (row Q O Lookup [D;i;C]))
 (classifier : derives G (row W R Substitute [Zero;u;h;l]))
 (operand : derives G (row W R Code [tagged]))
 (incoming : derives G (row W R Natural [a;Succ i])) (outgoing : derives G (row W R Natural [b;i]))
 (space : derives G (Le (invoke Substitute [Zero;tagged;var a;var b]) W)) :
 derives G (And (tags Q H d (ext D B) a h p) (And (tags Q H d' D b C q)
   (And (row W R Substitute [Zero;tagged;var a;var b]) (Eq l C)))).
Proof.
 apply and_intro; [exact (physical _ _ _ _ _ _ _ _ _ tagger left)|].
 apply and_intro; [exact (physical _ _ _ _ _ _ _ _ _ tagger right)|].
 pose (written := ArithmeticSubstitutionConstructors.above G W R Zero tagged a i b dst operand incoming outgoing (zero _ _) space).
 apply and_intro; [exact written|].
 exact (LookupCut.older _ _ _ _ _ _ _ _ _ _ _ _ raw dst upper lower classifier).
Qed.
Print Assumptions physical.
Print Assumptions predecessor.
