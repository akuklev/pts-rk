(** A compositional counterexample. An observer of the genuine two-child
    Then rule proves that Then Nil Id cannot return a fork. The first
    premise gives absence of a fork at the midpoint. The second uses it. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectAlgebra Require Import Algebra.
Import ListNotations Core CommonCodes Structural FiniteTables.
Local Abbreviation v := NVar.
Definition L := false.
Definition R := true.
Definition tag (p:list bool) i := p++[L]++repeat R i.
Definition root := [L].
Definition first := [L;R;L].
Definition second := [L;R;R].
Definition input := [R;L].
Definition output := [R;R].
Fixpoint suffixes (p:list bool) := p::match p with []=>[]|_::r=>suffixes r end.
Definition directions := nodup (list_eq_dec bool_dec)
 (flat_map suffixes ([tag root 0;tag root 1;tag root 4;tag root 5;
                       tag first 0;tag first 1;tag second 0;input;output])).
Fixpoint index (p:list bool) (ps:list(list bool)) := match ps with
 | []=>0 | t::ts=>if list_eq_dec bool_dec p t then 0 else S(index p ts) end.
Definition key p := NClosed(point(length directions)(index p directions)).
Definition index_type := NClosed (@selector_type(length directions)0).
Definition state : closed_term := Arrow(selector_type(length directions))(𝓤 1).
Definition probe x p := NApp x (key p).
Definition start := close(NLam 10 index_type (NClosed Bottom)) eq_refl.
Definition component (p:list bool) := match p with
 |[]=>NClosed Top|false::t=>probe(v 10)t|true::t=>probe(v 11)t end.
Definition branch := close(nlams [(10,NClosed state);(11,NClosed state);(12,index_type)]
 (napps(v 12)(map component directions))) eq_refl.
Local Abbreviation neg x := (nArrow x (NClosed Bottom)).
Inductive demand := for_nil | for_id | for_then.
Definition demands := [for_nil;for_id;for_then].
Definition tag_args s p k (yes no:nat) := match k with
 |0=>[(no,neg(probe s(tag p 0)))]
 |S n=>[(yes,probe s(tag p n));(no,neg(probe s(tag p k)))] end.
Definition binders s c := (match c with
 |for_nil=>tag_args s root 1 101 102
 |for_id=>tag_args s root 0 101 102 ++ [(107,neg(probe s input))]
 |for_then=>tag_args s root 5 101 102 ++ tag_args s first 1 103 104 ++ tag_args s second 0 105 106
 end) ++ [(108,probe s output)].
Definition condition s c := npis(binders s c)(NClosed Bottom).
Definition entries s := map (condition s) demands.
Definition packet s := NPi 90 (NSort 3)
 (nArrow (fold_right nArrow (v 90)(entries s)) (v 90)).
Definition test := close(NLam 10 (NClosed state)(packet(v 10))) eq_refl.
Definition chosen := map NClosed [state;start;branch;test].
Fixpoint image (p:Graph.pat) := match p with
 |lit x=>napps(NClosed(Algebra.quote x))(firstn 3 chosen)
 |Graph.arg i=>v i |node l r=>napps(NClosed branch)[image l;image r] end.
Definition premise p := NApp(NClosed test)(image p).
Definition fields r := map (fun i=>(i,NClosed state))(Run.args r) ++
 List.combine(Run.hypotheses r)(map premise(earlier(schema r))).
Definition select s proof c :=
 let id:=match c with for_nil=>110|for_id=>111|for_then=>112 end in
 napps proof [condition s c;nlams(List.combine [110;111;112](entries s))(v id)].
Definition composed :=
 let a:=image(nth 0 (earlier(schema compose)) Graph.zero) in
 let b:=image(nth 1 (earlier(schema compose)) Graph.zero) in
 let mid:=napps(select a(v 10)for_nil)[v 103;v 104] in
 napps(select b(v 11)for_id)[v 106;mid;v 108].
Definition opcode r := match r with identity=>0|constant=>1|head0|head2=>2|tail0|tail2=>3
 |both=>4|compose=>5|_=>6 end.
Definition mismatch actual wanted := if Nat.ltb actual wanted then v 101 else NApp(v 102)(NClosed top_proof).
Definition deliver r c := match c,r with
 |for_nil,constant=>v 108 |for_id,identity=>NApp(v 107)(v 108) |for_then,compose=>composed
 |for_nil,_=>mismatch(opcode r)1 |for_id,_=>mismatch(opcode r)0 |for_then,_=>mismatch(opcode r)5 end.
Definition law_body r := let s:=image(conclusion(schema r)) in
 nlams(fields r++[(90,NSort 3);(91,fold_right nArrow(v 90)(entries s))])
 (napps(v 91)(map(fun c=>nlams(binders s c)(deliver r c))demands)).
Definition law r := close(law_body r)(ltac:(destruct r;reflexivity)).
Definition law_type r := close(npis(fields r)(premise(conclusion(schema r))))(ltac:(destruct r;reflexivity)).
Lemma methods r : Typed ε (law r)(law_type r).
Proof. destruct r;Retained.check_term. Qed.

Definition example := Then Machine.Nil Id.
Definition bad {n} (x l r:Term nat n) := Algebra.join (lift_closed(Algebra.quote (code example)))
                           (Algebra.join x(Algebra.join l r)).
Definition data := map(fun i=>(i,Algebra.C))[0;1;2].
Definition nodeN l r := napps(NClosed Algebra.fork_term)[l;r].
Definition claimN := nodeN(NClosed(Algebra.quote(code example)))(nodeN(v 0)(nodeN(v 1)(v 2))).
Definition denied := NApp(NClosed(Algebra.relation implications))claimN.
Definition sink := napps claimN (firstn 3 chosen).
Definition impossible := NLam 100 (NClosed Bottom)(v 100).
Definition stop :=
 let packet:=napps(v 3)(chosen++map(fun r=>NClosed(law r))ops) in
 napps(select sink packet for_then)
 [NClosed top_proof;impossible;NClosed top_proof;impossible;impossible;NClosed top_proof].
Definition refuter := close(nlams(data++[(3,denied)])stop) eq_refl.
Definition target := close(npis(data++[(3,denied)])(NClosed Bottom)) eq_refl.
Theorem rejects_any_fork : Typed ε refuter target.
Proof. Retained.check_term. Qed.
Print Assumptions methods.
Print Assumptions rejects_any_fork.
