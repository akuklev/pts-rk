(** The original conversion used for the right endpoint of rule 13.
    p is the domain equality and q the codomain formation under A. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export CostProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Export ArithmeticGroundClauseConstruction ArithmeticTermTowerBounds ArithmeticCheckerRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Definition regs (xs:list term) i:=nth i xs Zero.
Definition key r args:=pair_term(nc r)(codes args).
Definition node j r args ps:=pair_term j(pair_term(key r args)(codes ps)).
(** Registers are d,D,n,ds,A,A',B,a,b,av,bv,m,mv,p,q,base. *)
Definition dom (v:env):=ej(v 0)(v 1)(v 4)(v 5)(U(v 7)).
Definition body (v:env):=tj(v 3)(ext(v 1)(v 4))(v 6)(U(v 8)).
Definition same (v:env):=ej(v 3)(ext(v 1)(v 4))(v 6)(v 6)(U(v 8)).
Definition forward (v:env):=ej(v 0)(v 1)(pi(v 4)(v 6))(pi(v 5)(v 6))(U(v 11)).
Definition back (v:env):=ej(v 0)(v 1)(pi(v 5)(v 6))(pi(v 4)(v 6))(U(v 11)).
Definition refl_args (v:env):=[v 3;ext(v 1)(v 4);v 6;U(v 8)].
Definition prod_args (v:env):=[v 0;v 1;v 4;v 5;v 6;v 6;v 7;v 8].
Definition sym_args (v:env):=[v 0;v 1;pi(v 4)(v 6);pi(v 5)(v 6);U(v 11)].
Definition reflexive_code (v:env):=node(same v)8(refl_args v)[v 14].
Definition product_code (v:env):=node(forward v)12(prod_args v)[v 13;reflexive_code v].
Definition proof (v:env):=node(back v)9(sym_args v)[product_code v].
Definition guards (v:env):list query:=[
 (Natural,[v 0;v 2]);(Context,[v 2;v 1]);(Scope,[v 2;v 4]);(Scope,[v 2;v 5]);
 (Scope,[Succ(v 2);v 6]);(Natural,[v 7;v 9]);(Natural,[v 8;v 10]);(Natural,[v 3;Succ(v 2)])].
Definition grade (v:env):list query:=[(Natural,[v 11;v 12]);(Maximum,[Succ(v 9);v 10;v 12])].
Definition proofs (v:env):list query:=[(Tree,[v 13;dom v]);(Tree,[v 14;body v])].
Inductive line:=extend|body_sort|left_pi|right_pi|max_sort|refl_rule|product_rule|sym_rule|
 empty|body_child|refl_tree|right_child|both_children|product_tree|product_child|reverse_tree.
Definition slot l:=match l with extend=>47|body_sort|max_sort=>41|left_pi|right_pi=>43|refl_rule=>73|
 product_rule=>77|sym_rule=>74|empty=>1|body_child|right_child|both_children|product_child=>2|_=>0 end.
Definition cons_fields t ts j js:=[t;codes ts;j;codes js].
Definition cons_result t ts j js:query:=(Children,[codes(t::ts);codes(j::js)]).
Definition tree_fields j r args ps js:=[j;key r args;codes ps;codes js].
Definition values l (v:env):list term:=match l with
 |extend=>[v 2;v 1;v 4]
 |body_sort=>[Succ(v 2);v 8;v 10]|max_sort=>[v 2;v 11;v 12]
 |left_pi=>[v 2;v 4;v 6]|right_pi=>[v 2;v 5;v 6]
 |refl_rule=>[v 3;ext(v 1)(v 4);Succ(v 2);Zero;v 6;U(v 8)]
 |product_rule=>[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 6;v 7;v 8;v 9;v 10;v 12;v 11]
 |sym_rule=>[v 0;v 1;v 2;Zero;pi(v 4)(v 6);pi(v 5)(v 6);U(v 11)]
 |empty=>[]|body_child=>cons_fields(v 14)[](body v)[]|right_child=>cons_fields(reflexive_code v)[](same v)[]
 |both_children=>cons_fields(v 13)[reflexive_code v](dom v)[same v]
 |product_child=>cons_fields(product_code v)[](forward v)[]
 |refl_tree=>tree_fields(same v)8(refl_args v)[v 14][body v]
 |product_tree=>tree_fields(forward v)12(prod_args v)[v 13;reflexive_code v][dom v;same v]
 |reverse_tree=>tree_fields(back v)9(sym_args v)[product_code v][forward v] end.
Definition out l (v:env):query:=match l with
 |extend=>(Context,[Succ(v 2);ext(v 1)(v 4)])|body_sort=>(Scope,[Succ(v 2);U(v 8)])
 |max_sort=>(Scope,[v 2;U(v 11)])|left_pi=>(Scope,[v 2;pi(v 4)(v 6)])|right_pi=>(Scope,[v 2;pi(v 5)(v 6)])
 |refl_rule=>(Rule,[key 8(refl_args v);same v;codes[body v]])
 |product_rule=>(Rule,[key 12(prod_args v);forward v;codes[dom v;same v]])
 |sym_rule=>(Rule,[key 9(sym_args v);back v;codes[forward v]])
 |empty=>(Children,[codes[];codes[]])|body_child=>cons_result(v 14)[](body v)[]
 |right_child=>cons_result(reflexive_code v)[](same v)[]|both_children=>cons_result(v 13)[reflexive_code v](dom v)[same v]
 |product_child=>cons_result(product_code v)[](forward v)[]|refl_tree=>(Tree,[reflexive_code v;same v])
 |product_tree=>(Tree,[product_code v;forward v])|reverse_tree=>(Tree,[proof v;back v]) end.
Definition needs l (v:env):list query:=match l with
 |extend=>[(Context,[v 2;v 1]);(Scope,[v 2;v 4])]
 |body_sort=>[(Natural,[v 8;v 10])]|max_sort=>[(Natural,[v 11;v 12])]
 |left_pi=>[(Scope,[v 2;v 4]);(Scope,[Succ(v 2);v 6])]
 |right_pi=>[(Scope,[v 2;v 5]);(Scope,[Succ(v 2);v 6])]
 |refl_rule=>[(Natural,[v 3;Succ(v 2)]);out extend v;(Scope,[Succ(v 2);v 6]);out body_sort v]
 |product_rule=>[(Natural,[v 0;v 2]);(Context,[v 2;v 1]);(Scope,[v 2;v 4]);(Scope,[v 2;v 5]);
   (Scope,[Succ(v 2);v 6]);(Scope,[Succ(v 2);v 6]);(Natural,[v 7;v 9]);(Natural,[v 8;v 10]);
   (Natural,[v 3;Succ(v 2)]);(Maximum,[Succ(v 9);v 10;v 12]);(Natural,[v 11;v 12])]
 |sym_rule=>[(Natural,[v 0;v 2]);(Context,[v 2;v 1]);out left_pi v;out right_pi v;out max_sort v]
 |empty=>[]|body_child=>[(Tree,[v 14;body v]);out empty v]|right_child=>[out refl_tree v;out empty v]
 |both_children=>[(Tree,[v 13;dom v]);out right_child v]|product_child=>[out product_tree v;out empty v]
 |refl_tree=>[out refl_rule v;out body_child v]|product_tree=>[out product_rule v;out both_children v]
 |reverse_tree=>[out sym_rule v;out product_child v] end.
Definition clause l:=nth(slot l)ArithmeticCheckerRules.program tree_node.
Local Abbreviation run l v:=(ArithmeticLocalAssignments.assign(ArithmeticClauseFormula.local_count(clause l))(regs(values l v))).
Lemma head l v:subst_term(run l v)(ArithmeticHornProofs.head(clause l))=request(out l v).
Proof. destruct l;reflexivity. Qed.
Lemma children l v:map(subst_term(run l v))(ArithmeticHornProofs.premises(clause l))=map request(needs l v).
Proof. destruct l;reflexivity. Qed.
