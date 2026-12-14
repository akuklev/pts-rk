(** One original PTS program, over the constructor algebra of a scoped
    syntax. Binder bodies use an open argument. Concrete.v interprets the signed comparison using actual
    capture-avoiding substitutions at all ambient depths. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
Import ListNotations CommonCodes Core.
Local Abbreviation v := NVar.
Definition at2 f x y := napps f [x;y].

Definition c := v 0.
Definition family := nArrow c c.
Definition binary := nArrow c family.
Definition binder := nArrow c (nArrow family c).
Definition syntax_fields := [(0,NSort 3);(1,binary);(2,binder);(3,binder);(12,family)].
Definition uni x := NApp (v 12) x.
Definition ap := at2 (v 1).
Definition abs := at2 (v 2).
Definition prod := at2 (v 3).
Definition row := nArrow c (nArrow c (NSort 1)).
Definition ty := at2 (v 4).
Definition eqn := at2 (v 5).
Definition a := v 20.
Definition b := v 21.
Definition u := v 22.
Definition w := v 23.
Definition f := v 24.
Definition image x := NApp b x.

(** The two equality endpoints are explicit in every premise. The reduct
    at beta is the image of the supplied body, never a proof argument. *)
Definition sym_rule := npis [(20,c);(22,c)] (nArrow (eqn a u) (eqn u a)).
Definition trans_rule := npis [(20,c);(22,c);(23,c)]
  (nArrow (eqn a u) (nArrow (eqn u w) (eqn a w))).
Definition right_rule := npis [(24,c);(22,c);(23,c)]
  (nArrow (eqn u w) (eqn (ap f u) (ap f w))).
Definition beta_rule := npis [(20,c);(21,family);(22,c)]
  (eqn (ap (abs a b) u) (image u)).
Definition app_rule := npis [(20,c);(21,family);(24,c);(22,c)]
  (nArrow (ty f (prod a b)) (nArrow (ty u a) (ty (ap f u) (image u)))).
Definition conv_rule := npis [(24,c);(20,c);(22,c);(23,c)]
  (nArrow (ty f a) (nArrow (ty u (uni w)) (nArrow (eqn a u) (ty f u)))).
Definition algebra := [(4,row);(5,row);(6,sym_rule);(7,trans_rule);
  (8,right_rule);(9,beta_rule);(10,app_rule);(11,conv_rule)].
Definition inputs := [(20,c);(21,family);(22,c);(23,c);(24,c);(25,c);
  (30,ty f (prod a b));(31,ty w a);(32,eqn u w);(33,ty (image u) (uni (v 25)))].

Definition forward head := napps (v 8) [head;u;w;v 32].
Definition beta_at x := napps (v 9) [a;b;x].
Definition back x y e := napps (v 6) [x;y;e].
Definition join x y z e e' := napps (v 7) [x;y;z;e;e'].
Definition family_forward :=
  let l := ap (abs a b) u in let r := ap (abs a b) w in
  join (image u) l (image w) (back l (image u) (beta_at u))
    (join l r (image w) (forward (abs a b)) (beta_at w)).
Definition principal := napps (v 10) [a;b;f;w;v 30;v 31].
Definition converted := napps (v 11) [ap f w;image w;image u;v 25;
  principal;v 33;back (image u) (image w) family_forward].
Definition deliver x x' typ :=
  [(40,NSort 3);(41,nArrow typ (nArrow (eqn x x') (v 40)))].
Definition finish x x' typ key edge :=
  nlams (deliver x x' typ) (napps (v 41) [key;edge]).
Definition result x x' typ := npis (deliver x x' typ) (v 40).
Definition one := close (nlams (syntax_fields ++ algebra ++ inputs)
  (finish (ap f u) (ap f w) (ty (ap f w) (image u)) converted (forward f))) eq_refl.
Definition one_type := close (npis (syntax_fields ++ algebra ++ inputs)
  (result (ap f u) (ap f w) (ty (ap f w) (image u)))) eq_refl.

(** Invoke the SAME program, using its chosen pair as the operand of the
    second call. The outer family can depend on that operand as well. *)
Definition outer := [(50,family);(51,c);(52,c);(53,ty (v 51) (prod (image u) (v 50)));
  (54,ty (NApp (v 50) (ap f u)) (uni (v 52)))].
Definition last_old := ap (v 51) (ap f u).
Definition last_new := ap (v 51) (ap f w).
Definition last_ty := ty last_new (NApp (v 50) (ap f u)).
Definition call := napps (NClosed one) (map v [0;1;2;3;12;4;5;6;7;8;9;10;11]).
Definition continue := nlams [(60,ty (ap f w) (image u));(61,eqn (ap f u) (ap f w))]
  (napps call [image u;v 50;ap f u;ap f w;v 51;v 52;v 53;v 60;v 61;v 54;v 40;v 41]).
Definition twice := close (nlams (syntax_fields ++ algebra ++ inputs ++ outer ++
  deliver last_old last_new last_ty)
  (napps call (map v [20;21;22;23;24;25;30;31;32;33;40] ++ [continue]))) eq_refl.
Definition twice_type := close (npis (syntax_fields ++ algebra ++ inputs ++ outer)
  (result last_old last_new last_ty)) eq_refl.
Theorem one_typed : Typed ε one one_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem twice_typed : Typed ε twice twice_type.
Proof. RkCheck.certify_with 4096. Qed.
Print Assumptions one_typed.
Print Assumptions twice_typed.


Theorem one_rank : Typed ε one_type (𝓤 6).
Proof. RkCheck.certify_with 2048. Qed.
Theorem twice_rank : Typed ε twice_type (𝓤 6).
Proof. RkCheck.certify_with 4096. Qed.
Print Assumptions one_rank.
Print Assumptions twice_rank.

(** A closed concrete use. The outer domain is the old redex itself.
    Both old and processed applications are observed at g's old result
    classifier f ((λX.X) U₀). *)
Definition id0 := NLam 70 (NSort 0) (v 70).
Definition old_arg := NApp id0 (NSort 0).
Definition bind_f := NPi 71 (NSort 0) (v 71).
Definition bind_g := NPi 71 old_arg (v 71).
Definition spec_fields := [(24,bind_f);(51,bind_g)].
Definition specimen x := close (nlams spec_fields (NApp (v 51) (NApp (v 24) x))).
Definition spec_old := specimen old_arg eq_refl.
Definition spec_new := specimen (NSort 0) eq_refl.
Definition spec_type := close (npis spec_fields (NApp (v 24) old_arg)) eq_refl.
Theorem specimen_before : Typed ε spec_old spec_type.
Proof. RkCheck.certify_with 512. Qed.
Theorem specimen_after : Typed ε spec_new spec_type.
Proof. RkCheck.certify_with 512. Qed.
Print Assumptions specimen_before.
Print Assumptions specimen_after.
