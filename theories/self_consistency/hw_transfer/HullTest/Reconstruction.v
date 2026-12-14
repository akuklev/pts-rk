(** Guarded reconstruction at cutoff one. A finite branch carries positive
    observation-domain evidence and global observational equality. Every
    branch also transports a rank-three test from the fold to its selector. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From ClassifierTest Require Observation Admission.
From HullTest Require Singleton Table.
Import ListNotations CommonCodes Core.
Module D := Observation.D.
Local Notation raw := Singleton.raw.
Local Notation eq_at := Singleton.eq_at.
Local Notation call := Singleton.call.
Local Notation laws := Singleton.laws.
Definition pos u := NApp (NClosed Observation.positive) u.
Definition pred3 := NArrow Table.F (NSort 3).
Definition classify u i := NPi 250 pred3
  (NArrow (NApp (NVar 250) (Table.eval u)) (NApp (NVar 250) (Table.pt i))).
Definition canonical i := if Nat.eqb i 0 then Singleton.empty else Singleton.one.
Definition continuation u i := if Nat.eqb i 2 then NArrow (classify u i) nBottom
  else NArrow (classify u i) (NArrow (pos u) (NArrow (eq_at u (canonical i)) nBottom)).
Definition states := [0;1;2].
Definition cases u := fold_right NArrow nBottom (map (continuation u) states).
Definition pad := Admission.pad.
Definition inv u := NArrow pad (cases u).
Definition receivers u := (269,pad) :: map (fun i => (270+i,continuation u i)) states.
Definition evidence u i start := (start,classify u i) ::
  (if Nat.eqb i 2 then [] else [(S start,pos u);(S(S start),eq_at u (canonical i))]).
Definition emit i local_state global_domain global_eq :=
  napps (NVar (270+i)) (local_state :: if Nat.eqb i 2 then [] else [global_domain;global_eq]).
Definition lift_test t := NLam 252 Table.F (NApp (NVar 250) t).
Definition law_at h := napps h laws.
Local Abbreviation u := (NVar 200).
Local Abbreviation v := (NVar 201).
Definition base_state := nlams [(250,pred3);(251,NApp (NVar 250) (Table.pt 0))] (NVar 251).
Definition initial := nlams (receivers Singleton.empty) (emit 0 base_state
  (nlams Observation.algebra Singleton.da)
  (nlams Observation.algebra (Singleton.refl Singleton.a Singleton.da))).

Definition sing_state u k :=
  nlams [(250,pred3);(251,NApp (NVar 250) (NApp Table.unary (Table.eval u)))]
    (napps k [lift_test (NApp Table.unary (NVar 252));NVar 251]).
Definition sing_domain := nlams Observation.algebra
  (call 101 [D.fold_at u;law_at (NVar 211)]).
Definition sing_eq := nlams Observation.algebra (call 106 [D.fold_at u;law_at (NVar 211);
  Singleton.a;Singleton.da;law_at (NVar 212)]).
Definition single_branch i := nlams (evidence u i 210)
  (emit (Table.suc i) (sing_state u (NVar 210)) sing_domain sing_eq).
Definition single := nlams ([(200,raw);(202,inv u)] ++ receivers (D.singleton_at u))
  (call 202 (NVar 269 :: map single_branch states)).

Definition join_state u v i :=
  nlams [(250,pred3);(251,NApp (NVar 250) (napps Table.binary [Table.eval u;Table.eval v]))]
    (call 220 [lift_test (napps Table.binary [Table.pt i;NVar 252]);
      call 210 [lift_test (napps Table.binary [NVar 252;Table.eval v]);NVar 251]]).
Local Abbreviation U := (D.fold_at u). Local Abbreviation V := (D.fold_at v).
Local Abbreviation gu := (law_at (NVar 211)). Local Abbreviation gv := (law_at (NVar 221)).
Definition admit_join s ds t dt := call 102 [s;ds;t;dt].
Definition join_domain := nlams Observation.algebra (admit_join U gu V gv).
Definition cp i := if Nat.eqb i 0 then Singleton.a else Singleton.fa.
Definition cg i := if Nat.eqb i 0 then Singleton.da else Singleton.df.
Definition trans s ds t dt r dr e f := call 105 [s;ds;t;dt;r;dr;e;f].
Definition normalized i j :=
  if Nat.eqb j 0 then call 110 [cp i;cg i]
  else trans (Observation.join (cp i) (cp j)) (admit_join (cp i) (cg i) (cp j) (cg j))
         (Observation.join (cp j) (cp i)) (admit_join (cp j) (cg j) (cp i) (cg i))
         (cp j) (cg j) (call 109 [cp i;cg i;cp j;cg j]) (call 110 [cp j;cg j]).
Definition join_eq i j := nlams Observation.algebra
  (trans (Observation.join U V) (admit_join U gu V gv)
    (Observation.join (cp i) (cp j)) (admit_join (cp i) (cg i) (cp j) (cg j))
    (cp (Table.add i j)) (cg (Table.add i j))
    (call 107 [U;gu;cp i;cg i;V;gv;cp j;cg j;law_at (NVar 212);law_at (NVar 222)])
    (normalized i j)).
Definition inner i j := nlams (evidence v j 220)
  (emit (Table.add i j) (join_state u v i) join_domain (join_eq i j)).
Definition outer i := nlams (evidence u i 210) (call 203 (NVar 269 :: map (inner i) states)).
Definition binary := nlams ([(200,raw);(201,raw);(202,inv u);(203,inv v)] ++
  receivers (D.union_at u v)) (call 202 (NVar 269 :: map outer states)).
Definition choose := close (nlams Singleton.variables (call 32
  [NLam 200 raw (inv u);initial;single;binary;Admission.point])) eq_refl.
Definition choice_type := close (npis Singleton.variables (cases Singleton.x)) eq_refl.
Theorem choose_typed : Typed ε choose choice_type.
Proof. RkCheck.certify_with 256. Qed.
Print Assumptions choose_typed.
