(** Install a measured native representative in the comparison tables.
    Only this representative is quoted. The other proof being compared
    can be an arbitrary entry in the original checker. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ExplicitProofChecker
 ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptWeakProduct Require Typed Formation.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationDepth Require Quoted Transform.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceDecoration Require SourceCut.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require OriginalRows Storage SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation Etyp:=SourceCut.E.typ.
Definition term_wire {n}(s:Term nat n):=literal(encode_term s).
Definition ctx_wire {n}(C:Ctx nat n):=literal(ContextLookupCodes.encode_ctx C).
Definition full {n D s T}(p:@Etyp n D s T):=literal(OriginalRows.wire p).
Definition key {n D s T}(p:@Etyp n D s T):=literal(ExplicitProofChecker.quote_typing p).
Definition height {n D s T}(p:@Etyp n D s T):=numeral(Transform.ht p).
Definition base {n D s T}(p:@Etyp n D s T):=Add(key p)(height p).
Definition measured G (e:env) {n D s T}(p:@Etyp n D s T):=
 (derives G(Le(Workspace.price(base p))(e 18)) * derives G(Le(height p)(e 8)))%type.
Definition depth_at G (e:env) {n D s T}(p:@Etyp n D s T)
 (dim:derives G(Depth.model(e 18)(e 19)))(bill:measured G e p):
 derives G(Depth.tree(e 18)(e 19)(key p)(height p)):=
 fst(snd Quoted.certificate) _ _ _ _ p G(e 18)(e 19)(base p) dim (fst bill)
 (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _).
Theorem occurrence G e tags {n D s T}(p:@Etyp n D s T)
 (trace:Agreement.trace G e tags)(dim:derives G(Depth.model(e 18)(e 19)))
 (bill:measured G e p)(room:derives G(Le(Typed.price p)(e 0))):
 Agreement.occurrence G e tags(nc n)(ctx_wire D)(term_wire s)(full p).
Proof.
 destruct trace as [entry space tagger].
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(rows:=Typed.install p G _ _ tags raw room tagger).
 exact(Agreement.Occurrence _ _ _ _ _ _ _ (key p)(term_wire T)(literal(OriginalRows.labels_of p))(height p)
   (and_left _ _ _ rows)(and_left _ _ _(and_right _ _ _ rows))(depth_at _ _ p dim bill)(snd bill)).
Qed.
Print Assumptions occurrence.

From ManuscriptFormedBinder Require FormationChoice.
Theorem formation G e tags {n D s g}(p:@Etyp n D s (𝓤 g))
 (trace:Agreement.trace G e tags)(dim:derives G(Depth.model(e 18)(e 19)))
 (bill:measured G e p)(room:derives G(Le(Formation.price p)(e 0))):
 FormationChoice.selected G e tags(nc n)(ctx_wire D)(term_wire s)(full p)(numeral g).
Proof.
 destruct trace as [entry space tagger].
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ (key p)(nc g)(literal(OriginalRows.labels_of p))(height p)
   (Formation.install p G _ _ tags raw room tagger)(depth_at _ _ p dim bill)(snd bill)).
Qed.
Print Assumptions formation.
