(** The extension and lookup can be copied into a single digit-sized bank.
    The chosen formation keeps its own key when it crosses into that bank. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionOrder ArithmeticTermTowerBounds.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptStandaloneWeak Require Lookup Input Site.
From ManuscriptFormationOperator Require Carriers Reserve.
From ManuscriptFormationHeight Require Depth.
From ManuscriptLookupPublish Require Publish Cost.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem at_key G B S L K a c i X Y childCap parent q z W R V H g p k
 (fr:Physical.frame G B S L K a c)(dst:derives G(raw B S))(dim:derives G(Depth.model L K))
 (old:derives G(raw W R))(previous:derives G(Depth.model V H))(wb:le G W B)(vl:le G V L)
 (tr:derives G(row W R Tree[p;tj(a 0)(a 1)X(U g)]))(dep:derives G(Depth.tree V H p k))
 (prefix:derives G(row B S Lookup[a 1;i;X]))(extended:derives G(row B S Lookup[ext(a 1)(a 4);Succ i;Y]))
 (paid:le G k childCap)(allowance:le G(Add(Succ c)childCap)parent)
 (width:le G B q)(depth:le G L q)(fee:le G(it Cost.levels q)z):derives G(Publish.result z a Y parent).
Proof.
 pose(b:=Physical.layout a c X(U g)p k).
 pose(tree:=ArithmeticModelCarrier.original_fact G W B R S _ _ wb old dst tr).
 pose(ht:=Carriers.height G V H L K p k previous dim vl dep).
 pose(data:=Input.Source G B S L K (Lookup.at_sort b X g)(Physical.extension fr)(Physical.tree fr)(Physical.height fr)tree ht).
 exact(Publish.older G B S L K b i X Y g parent q z data dst dim prefix extended
 (transitive _ _ _ _ (ArithmeticAdditionOrder.monotone G _ _ _ _ (reflexive _ _)paid)allowance)width depth fee).
Qed.

Theorem head G B S L K a c Y parent q z (site:Physical.frame G B S L K a c)
 (src:derives G(raw B S))(md:derives G(Depth.model L K))
 (look:derives G(row B S Lookup[ext(a 1)(a 4);Zero;Y]))(paid:le G(Add(Succ c)c)parent)
 (width:le G B q)(height:le G L q)(fee:le G(it Cost.levels q)z):derives G(Publish.result z a Y parent).
Proof.
 pose(b:=Physical.layout a c(a 4)(U(a 5))c c).
 pose(data:=Input.Source G B S L K (Lookup.at_sort b(a 4)(a 5))(Physical.extension site)
  (Physical.tree site)(Physical.height site)(Physical.tree site)(Physical.height site)).
 exact(Publish.newest _ _ _ _ _ b (a 5) Y parent q z data src md look paid width height fee).
Qed.
Print Assumptions at_key.
Print Assumptions head.
