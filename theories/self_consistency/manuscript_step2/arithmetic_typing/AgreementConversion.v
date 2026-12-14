(** The actual conversion slot of the six-rule table. Its equation branches
    share the ambient table with typing, erasure, context and grade facts. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateEqualityOperations CertificateSerialization ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes
 ArithmeticHornProofs ArithmeticRelativeHornSyntax.
From ManuscriptWeakHead Require Import TaggedSyntax.
From ManuscriptArithmeticEquations Require Import Agreement AgreementBounds AgreementNames
 AgreementReflection AgreementSemantics AgreementExtension.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows SixCode.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.

Theorem conversion_row J V R m H scope_budget B n (A C:expr n) (e:conv A C)
 (scope:n<=scope_budget) (bits:certificate_bits (encode_equality (proj1_sig e))<=B)
 (room:derives J (Le (limit scope_budget B) V)) (model:derives J (TypingProgram.model V R m H))
 (rows:original_rows J R m (ambient scope_budget B) B) :
 let q:=TypingProgram.raw_eq (numeral n) (literal (encode_equality (proj1_sig e))) (SixCode.erased A) (SixCode.erased C) in
 derives J (ArithmeticCheckerFacts.fact H (Succ V) (fst q) (snd q)).
Proof.
 exact (retained_conversion J V R m H scope_budget B n (erase A) (erase C) e scope bits room
   (fun k a=>TypingRows.equation J V R m H k a model) rows).
Defined.

Local Lemma separate_heads r : In r (map TypingProgram.clause TypingProgram.instructions) ->
 forall w,separate (term_value w (ArithmeticHornProofs.head (ArithmeticRelativeHornSyntax.body r))).
Proof.
 intros I w;apply in_map_iff in I as [k [<- _]].
 change (separate (term_value w (invoke (fst (TypingProgram.head_row k Var)) (snd (TypingProgram.head_row k Var))))).
 rewrite invoke_value;intros op xs P E;apply call_injective in E as [E _].
 destruct P as [-> | ->];destruct k;discriminate.
Qed.

(** From the combined model at any capacity, a hit with two proposed erased
    endpoints recovers the precise typed-by-scope native certificate. *)
Theorem read_conversion v V W R m H n c s t
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (model:holds v (TypingProgram.model V R m H)) :
 holds v (ArithmeticCheckerFacts.fact H (Succ V) Tree (args4 n c s t)) -> meaning Tree [n;c;s;t].
Proof.
 intro fact;pose proof (proj1 (fact_value v H (Succ V) Tree (args4 n c s t)) fact) as row.
 unfold args4 in row;cbn [map term_value] in row;rewrite !numeral_value in row.
 exact (reflect_extension v _ V W R m H separate_heads original model Tree n c s t (or_intror eq_refl) row).
Qed.
Print Assumptions conversion_row.
Print Assumptions read_conversion.

Theorem read_quotation v V W R m H n (A C:expr n) c
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (model:holds v (TypingProgram.model V R m H)) :
 holds v (ArithmeticCheckerFacts.fact H (Succ V) Tree
   [numeral n;literal c;SixCode.erased A;SixCode.erased C]) ->
 exists e:conv A C,encode_equality (proj1_sig e)=c.
Proof.
 intro fact;pose proof (proj1 (fact_value v H (Succ V) Tree [numeral n;literal c;SixCode.erased A;SixCode.erased C]) fact) as row.
 unfold SixCode.erased in row;
 cbn [map term_value] in row;rewrite numeral_value,!literal_value in row.
 destruct (reflect_extension v _ V W R m H separate_heads original model Tree n _ _ _
   (or_intror eq_refl) row) as [e [check [code [src dst]]]].
 apply ArithmeticTreeCodes.encode_injective in code.
 unfold tm in src,dst;apply ArithmeticTreeCodes.encode_injective in src,dst.
 apply encode_term_injective in src,dst.
 assert (w:CertificateEqualityOperations.witnessed e (erase A) (erase C)) by (repeat split;assumption).
 exists (exist _ e w);exact code.
Qed.

Theorem quotation_iff (em:forall P:Prop,P \/ ~P) J v V W R m H scope_budget B n (A C:expr n) c
 (scope:n<=scope_budget) (bits:certificate_bits c<=B)
 (truth:forall F,In F J->holds v F)
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (model:holds v (TypingProgram.model V R m H))
 (room:derives (TypingProgram.model V R m H::J) (Le (limit scope_budget B) V))
 (rows:original_rows (TypingProgram.model V R m H::J) R m (ambient scope_budget B) B) :
 holds v (ArithmeticCheckerFacts.fact H (Succ V) Tree [numeral n;literal c;SixCode.erased A;SixCode.erased C])
 <-> exists e:conv A C,encode_equality (proj1_sig e)=c.
Proof.
 split;[apply (read_quotation _ _ _ _ _ _ _ _ _ _ original model)|].
 intros [e <-]. set (G:=TypingProgram.model V R m H::J).
 pose (M:=assumption G (TypingProgram.model V R m H) (or_introl eq_refl)).
 assert (sat:forall F,In F G -> holds v F) by (intros F [<-|I];auto).
 exact (deduction_true em _ _ (conversion_row G V R m H scope_budget B n A C e scope bits room M rows) v sat).
Qed.
Print Assumptions read_quotation.
Print Assumptions quotation_iff.
