(** Any four independently chosen original formations of the bare terms.
    All output facts use their own physical proof keys and one raw/tagger pair. *)
From PTSrk Require Import -(notations) Syntax Context.
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticOrderDeductions.
From ManuscriptSourceDecoration Require SourceCut Coherence.
From ManuscriptWeakHead Require PassMachine.
From ManuscriptArithmeticDecoration Require OriginalRows Storage SubjectTags.
From ManuscriptWeakProduct Require Example Literal Formation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation wire p := (literal (OriginalRows.wire p)).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Lemma same_wire {n D s A B} (p : @SourceCut.E.typ n D s A) (q : SourceCut.E.typ D s B) :
  wire p = wire q.
Proof.
 unfold OriginalRows.wire; now rewrite (Coherence.unique_tags _ _ _ _ _ p q).
Qed.
Section Join.
Context {i k ga gb gx gy}
 (operand : SourceCut.E.typ Example.gamma (Example.operand k) (𝓤 ga))
 (body : SourceCut.E.typ (Context.cons Example.gamma (𝓤 2)) (Example.family i) (𝓤 gb))
 (raised : SourceCut.E.typ (Context.cons Example.gamma (𝓤 i)) (Example.raised k) (𝓤 gx))
 (result : SourceCut.E.typ Example.gamma (Example.result i k) (𝓤 gy)).
Definition price := Literal.sum [Literal.price i k;Formation.price operand;Formation.price body;
                                 Formation.price raised;Formation.price result].
Definition packet W R H :=
 And (Formation.packet operand W R H) (And (Formation.packet body W R H)
 (And (Formation.packet raised W R H) (And (Formation.packet result W R H)
 (And (row W R Shift [Zero;wire operand;wire raised])
      (row W R Substitute [Zero;wire operand;wire body;wire result]))))).
Theorem install J W R H (raw : derives J (model W R (Succ W)))
 (room : derives J (Le price W)) (tags : derives J (SubjectTags.model (Storage.ceiling W) H)) :
 derives J (packet W R H).
Proof.
 pose (fees := [Literal.price i k;Formation.price operand;Formation.price body;
                 Formation.price raised;Formation.price result]).
 pose (pay := fun j => transitive _ _ _ _ (Literal.field J fees j) room).
 apply and_intro; [exact (Formation.install operand J W R H raw (pay 1) tags)|].
 apply and_intro; [exact (Formation.install body J W R H raw (pay 2) tags)|].
 apply and_intro; [exact (Formation.install raised J W R H raw (pay 3) tags)|].
 apply and_intro; [exact (Formation.install result J W R H raw (pay 4) tags)|].
 rewrite (same_wire operand (Example.argument k)), (same_wire body (Example.body i)),
         (same_wire raised (Example.raised_proof i k)), (same_wire result (Example.independent i k)).
 exact (Literal.construct J W R i k raw (pay 0)).
Qed.
End Join.
Definition converted i k := @install i k _ _ _ _
 (Example.argument k) (Example.body i) (Example.raised_proof i k) (Example.independent i k).
Print Assumptions install.
Print Assumptions converted.
