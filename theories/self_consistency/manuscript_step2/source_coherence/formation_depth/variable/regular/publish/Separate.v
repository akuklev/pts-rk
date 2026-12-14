(** Allocate the common bank when both input formation proofs already have
    measurements. The original lookup can stay in the declaration's checker. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptFundedBoard Require Three.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptStandaloneWeak Require Input Lookup Site.
From ManuscriptLookupPublish Require Publish Cost.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Record donors G W R V H B S L K (a:env) t g :Type:=Donors {
 extension:Physical.guards G W R a;declaration:derives G(row W R Tree[a 7;Site.decl a]);
 declaration_height:derives G(Depth.tree V H(a 7)(a 8));
 chosen:derives G(row B S Tree[a 11;tj(a 0)(a 1)t(U g)]);
 chosen_height:derives G(Depth.tree L K(a 11)(a 12))
}.
Theorem prepare G W R V H B S L K a t g q Z (D:donors G W R V H B S L K a t g)
 (small:derives G(raw W R))(first:derives G(Depth.model V H))(other:derives G(raw B S))(second:derives G(Depth.model L K))
 (w:le G W q)(v:le G V q)(b:le G B q)(l:le G L q)
 (use:forall J f,mv G J f->forall O P,derives J(raw(rn f q)O)->derives J(Depth.model(rn f q)P)->
 Input.source J(rn f q)O(rn f q)P(Lookup.at_sort(act f a)(rn f t)(rn f g))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct D as [guards declaration dh chosen ch]. destruct guards as [num [ctx [sc [rank [next _]]]]].
 eapply(Three.open_tables G q q Zero);intros J f m O P dummy tabs.
 pose(dst:=and_left _ _ _ tabs);pose(md:=and_left _ _ _(and_right _ _ _ tabs)).
 pose proof(m _ small)as sm;rewrite model_rename in sm.
 pose proof(m _ other)as om;rewrite model_rename in om.
 pose proof(m _ first)as vf;rewrite Depth.model_ren in vf.
 pose proof(m _ second)as vs;rewrite Depth.model_ren in vs.
 assert(copy:forall op xs,derives G(row W R op xs)->derives J(row(rn f q)O op(map(rn f)xs))).
 { intros op xs p;pose proof(m _ p)as row0;rewrite fact_rename in row0;
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ w)sm dst row0). }
 pose proof(m _ chosen)as tr;rewrite fact_rename in tr.
 pose(pr:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ b)om dst tr).
 pose proof(m _ dh)as h;pose proof(m _ ch)as k;unfold Depth.tree,Depth.row in h,k;rewrite fact_rename in h,k.
 apply(use J f m O P dst md).
 exact(Input.Source _ _ _ _ _ (Lookup.at_sort(act f a)(rn f t)(rn f g))
 (copy _ _ num,(copy _ _ ctx,(copy _ _ sc,(copy _ _ rank,(copy _ _ next,tt)))))
 (copy _ _ declaration)(Carriers.height _ _ _ _ _ _ _ vf md(m _ v)h)pr(Carriers.height _ _ _ _ _ _ _ vs md(m _ l)k)).
Qed.

Theorem newest G W R V H B S L K a g Y parent q z (D:donors G W R V H B S L K a(a 4)g)
 (small:derives G(raw W R))(first:derives G(Depth.model V H))(other:derives G(raw B S))(second:derives G(Depth.model L K))
 (w:le G W q)(v:le G V q)(b:le G B q)(l:le G L q)(lookup:derives G(row W R Lookup[ext(a 1)(a 4);Zero;Y]))
 (height:le G(Site.height a)parent)(scheduled:le G(it Cost.levels q)z):derives G(Publish.result z a Y parent).
Proof.
 eapply(prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ D small first other second w v b l);intros J f m O P dst md both;rewrite Publish.moved.
 pose proof(m _ small)as src;rewrite model_rename in src.
 pose proof(m _ lookup)as row0;rewrite fact_rename in row0.
 exact(Publish.newest _ _ _ _ _ (act f a)(rn f g)(rn f Y)(rn f parent)(rn f q)(rn f z)both dst md
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ w)src dst row0)(m _ height)(reflexive _ _)(reflexive _ _)(m _ scheduled)).
Qed.
Theorem older G W R V H B S L K a i X Y g parent q z (D:donors G W R V H B S L K a X g)
 (small:derives G(raw W R))(first:derives G(Depth.model V H))(other:derives G(raw B S))(second:derives G(Depth.model L K))
 (w:le G W q)(v:le G V q)(b:le G B q)(l:le G L q)
 (prefix:derives G(row W R Lookup[a 1;i;X]))(extended:derives G(row W R Lookup[ext(a 1)(a 4);Succ i;Y]))
 (height:le G(Site.height a)parent)(scheduled:le G(it Cost.levels q)z):derives G(Publish.result z a Y parent).
Proof.
 eapply(prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ D small first other second w v b l);intros J f m O P dst md both;rewrite Publish.moved.
 pose proof(m _ small)as src;rewrite model_rename in src.
 pose proof(m _ prefix)as old;rewrite fact_rename in old.
 pose proof(m _ extended)as row0;rewrite fact_rename in row0.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (m _ w)src dst).
 exact(Publish.older _ _ _ _ _ (act f a)(rn f i)(rn f X)(rn f Y)(rn f g)(rn f parent)(rn f q)(rn f z)both dst md
 (copy _ _ old)(copy _ _ row0)(m _ height)(reflexive _ _)(reflexive _ _)(m _ scheduled)).
Qed.
Print Assumptions newest.
Print Assumptions older.
