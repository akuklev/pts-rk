(** Executable inverse on the actual body and contractum certificate. At each selected
    variable stop immediately and transfer its entire incoming subproof to the bank. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
Import ListNotations.
Definition entry := (token * code)%type.
Record result := pack { entries : list entry; body_proof : code }.
Definition tokens (xs:list entry) := map (@fst token code) xs.
Definition proofs (xs:list entry) := fold_right (fun e ds=>Pair (snd e) ds) (Atom GEmpty) xs.
Definition join (f:code->code->code) l r :=
 pack (entries l ++ entries r) (f (body_proof l) (body_proof r)).
Definition leaf (select:bool) q d := if select then pack [(q,d)] (Atom CVar) else pack [] d.
Fixpoint walk_args (walk:token->code->option result) (qs:list token) (d:code):option result:=
 match qs,d with
 | [],Atom GEmpty=>Some (pack [] (Atom GEmpty))
 | q::qs,Pair h t=>match walk q h,walk_args walk qs t with Some l,Some r=>Some(join Pair l r)|_,_=>None end
 | _,_=>None end.
Fixpoint walk {n} (b:Term nat n) (mark:Fin n->bool) (q:token) (d:code):option result:=
 match b with
 | 𝓤 _ =>Some(pack [] d)
 | Π _ _ =>None
 | var i=>Some(leaf (mark i) q d)
 | lam _ b=>match q,d with
   | arrow xs q,Pair (Atom CAbstraction) h=>option_map (fun r=>pack (entries r) (Pair (Atom CAbstraction) (body_proof r)))
        (walk b (fin_match false mark) q h)
   | _,_=>None end
 | app f u=>match d with
   | Pair dom (Pair h t)=>match read_domain dom with
     | Some xs=>match walk f mark (arrow xs q) h,walk_args (walk u mark) xs t with
       |Some l,Some r=>Some(join (fun a b=>Pair dom (Pair a b)) l r)|_,_=>None end
     |None=>None end
   | _=>None end
 end.
Definition collect {n} (b:Term nat (S n)) q d:=walk b (fin_match true (fun _=>false)) q d.

Lemma check_args_ext r s qs ds (E:forall q d,r q d=s q d):check_args r qs ds=check_args s qs ds.
Proof. revert ds;induction qs as [|q qs ih];intros [t|h ds];cbn;try reflexivity;rewrite E,ih;reflexivity. Qed.
Lemma rename_check a {m} (t:Term nat m):forall n (f:Fin m->Fin n) E F,
 (forall i q,E i q=F (f i) q)->forall q d,check a (rename f t) F q d=check a t E q d.
Proof. induction t as [m r|m A ia b ib|m i|m A ia b ib|m t it u iu];intros n f E F agree q d;cbn [rename check].
 - reflexivity.
 - reflexivity.
 - destruct d as [g|];try reflexivity;destruct g;try reflexivity;rewrite agree;reflexivity.
 - destruct q as [|xs q],d as [g|[g|] db];try reflexivity;destruct g;try reflexivity.
   f_equal;apply ib;intros i t;dependent elimination i;cbn;auto.
 - destruct d as [|dom [|h ds]];try reflexivity;destruct (read_domain dom) as [xs|];try reflexivity.
   rewrite (it _ f E F agree);rewrite (check_args_ext (check a (rename f u) F) (check a u E) xs ds (iu _ f E F agree));reflexivity.
Qed.

Definition accurate (read:token->code->option nat) xs j:=check_args read (tokens xs) (proofs xs)=Some j.
Lemma append_paid read xs ys j k (X:accurate read xs j) (Y:accurate read ys k):accurate read (xs++ys) (j+k).
Proof. revert j X;induction xs as [|[q d] xs ih];intros j X;cbn [accurate tokens proofs check_args map fold_right List.app] in X |- *.
 - inversion X;subst;exact Y.
 - change (match read q d,check_args read (tokens xs) (proofs xs) with Some x,Some y=>Some(x+y)|_,_=>None end=Some j) in X.
   destruct (read q d) as [v|] eqn:H;try discriminate;destruct (check_args read (tokens xs) (proofs xs)) as [c|] eqn:T;try discriminate.
   inversion X;subst. change (match read q d,check_args read (tokens (xs++ys)) (proofs (xs++ys)) with
   |Some a,Some b=>Some(a+b)|_,_=>None end = Some(v+c+k)).
   pose proof (ih c T) as value;unfold accurate in value;rewrite H,value;f_equal;lia.
Qed.
Definition correct read (body:list token->code->option nat) c r:=
 exists h j, accurate read (entries r) j /\
 (forall bank,incl (tokens (entries r)) bank->body bank (body_proof r)=Some h) /\ h<=c /\ j<=c.
Lemma contains_l xs ys bank (H:incl (tokens(xs++ys)) bank):incl (tokens xs) bank.
Proof. unfold tokens in *;rewrite map_app in H;intros x hx;apply H,in_or_app;auto. Qed.
Lemma contains_r xs ys bank (H:incl (tokens(xs++ys)) bank):incl (tokens ys) bank.
Proof. unfold tokens in *;rewrite map_app in H;intros x hx;apply H,in_or_app;auto. Qed.
Lemma args_correct read old new walk_one
 (child:forall q d c,old q d=Some c->exists r,walk_one q d=Some r /\ correct read (fun bank=>new bank q) c r):
 forall qs ds k,check_args old qs ds=Some k -> exists r,walk_args walk_one qs ds=Some r /\
 correct read (fun bank=>check_args (new bank) qs) k r.
Proof. induction qs as [|q qs ih];intros [tag|d ds] k chk;cbn [check_args] in chk;try discriminate.
 - destruct tag;try discriminate;inversion chk;subst. eexists;split;[reflexivity|exists 0,0;repeat split;auto].
 - destruct (old q d) as [h|] eqn:D;try discriminate;destruct (check_args old qs ds) as [j|] eqn:L;try discriminate;inversion chk;subst.
   destruct (child _ _ _ D) as [r [R [hr [jr [Pr [Br [Ch Cj]]]]]]].
   destruct (ih _ _ L) as [s [S0 [hs [js [Ps [Bs [Dh Dj]]]]]]].
   exists (join Pair r s);split;[cbn [walk_args];now rewrite R,S0|].
   exists (hr+hs),(jr+js);split;[apply append_paid;assumption|split;[|lia]].
   intros bank incl0;cbn [join body_proof check_args]. rewrite (Br bank (contains_l _ _ _ incl0)),(Bs bank (contains_r _ _ _ incl0));reflexivity.
Qed.

Definition unchanged read (body:list token->code->option nat) d k
 (row:forall bank,body bank d=Some k):correct read body k (pack [] d).
Proof. exists k,0;split;[reflexivity|split;[intros;apply row|lia]]. Qed.
Theorem walk_correct a read {m} (b:Term nat m):forall n (s:Fin m->Term nat n) E
 (D:list token->Fin m->token->bool) mark
 (vars:forall i q d k,check a (s i) E q d=Some k->
 correct read (fun bank=>check a (var i) (D bank) q) k (leaf (mark i) q d)),
 forall q d k,check a (replace s b) E q d=Some k->exists r,walk b mark q d=Some r /\
 correct read (fun bank=>check a b (D bank) q) k r.
Proof.
 induction b as [m r|m A ia b ib|m i|m A ia b ib|m b ib u iu];intros n s E D mark vars q d k chk.
 - eexists;split;[reflexivity|apply unchanged;intros;exact chk].
 - discriminate.
 - eexists;split;[reflexivity|apply vars,chk].
 - cbn [replace check] in chk;destruct q as [|xs q],d as [g|[g|] h];try discriminate;destruct g;try discriminate.
   destruct (check a (replace (transpose s) b) (fin_match (member xs) E) q h) as [v|] eqn:H;inversion chk;subst.
   pose (D':=fun bank=>fin_match (member xs) (D bank)).
   assert (bound:forall i t d c,check a (transpose s i) (fin_match (member xs) E) t d=Some c->
    correct read (fun bank=>check a (var i) (D' bank) t) c (leaf (fin_match false mark i) t d)).
   { intros i t dd c obs;dependent elimination i.
     - apply unchanged;intro bank;exact obs.
     - apply vars. change (check a (rename fsucc (s f)) (fin_match (member xs) E) t dd=Some c) in obs.
       rewrite (rename_check a _ _ fsucc E _ (fun i t=>eq_refl)) in obs;exact obs. }
   destruct (ib _ (transpose s) _ D' _ bound q h v H) as [r [R [hr [jr [P [T [L J]]]]]]].
   eexists;split;[cbn [walk];rewrite R;reflexivity|].
   exists (mass (arrow xs q)+hr),jr;split;[exact P|split;[|cbn [mass];lia]].
   intros bank inc;cbn [check body_proof]. change (option_map (Nat.add (mass (arrow xs q))) (check a b (D' bank) q (body_proof r))=Some (mass (arrow xs q)+hr)).
   rewrite (T bank inc);reflexivity.
 - cbn [replace check] in chk;destruct d as [|dom [|h ds]];try discriminate.
   destruct (read_domain dom) as [xs|] eqn:X;try discriminate.
   destruct (check a (replace s b) E (arrow xs q) h) as [v|] eqn:F;try discriminate.
   destruct (check_args (check a (replace s u) E) xs ds) as [j|] eqn:U;inversion chk;subst.
   destruct (ib _ s E D _ vars _ _ _ F) as [r [R [hr [jr [P [T [L J]]]]]]].
   destruct (args_correct read _ (fun bank=>check a u (D bank)) _ (iu _ s E D _ vars) xs ds _ U) as [z [Z [hz [jz [Pz [Tz [Lz Jz]]]]]]].
   eexists;split;[cbn [walk];rewrite X,R,Z;reflexivity|]. exists (mass q+hr+hz),(jr+jz).
   split;[apply append_paid;assumption|split;[|lia]]. intros bank inc;cbn [check join body_proof];rewrite X.
   rewrite (T bank (contains_l _ _ _ inc)),(Tz bank (contains_r _ _ _ inc));reflexivity.
Qed.
Definition funded_check a n (t:Term nat n) E q d k (H:check a t E q d=Some k):mass q<=k.
Proof. pose (R:=fun i t c=>E i t=true /\ c=mass t).
 apply (observation_funded a t R q k);[intros i u c [_ ->];lia|eapply read_observation;[unfold reflects,R;intros;reflexivity|exact H]].
Qed.
Theorem computed a n (A:Term nat n) b u E q d k (chk:check a (subst b u) E q d=Some k):
 exists r h j,collect b q d=Some r /\ accurate (check a u E) (entries r) j /\
 check a b (fin_match (member (tokens (entries r))) E) q (body_proof r)=Some h /\
 h<=k /\ j<=k /\
 let full:=Pair (encode_domain (tokens (entries r))) (Pair (Pair (Atom CAbstraction) (body_proof r)) (proofs (entries r))) in
 let total:=mass q + (mass (arrow (tokens (entries r)) q) + h) + j in
 check a (app (lam A b) u) E q full=Some total /\ total<=5*k+1.
Proof.
 pose (D:=fun bank=>fin_match (member bank) E).
 assert (vars:forall (i:Fin(S n)) t e c,check a (fin_match u (fun x=>var x) i) E t e=Some c->
 correct (check a u E) (fun bank=>check a (var i) (D bank) t) c (leaf (fin_match true (fun _=>false) i) t e)).
 { intros i t e c H;dependent elimination i.
   - exists (mass t),c;split.
     + change (match check a u E t e with Some v=>Some(v+0)|None=>None end=Some c).
       cbn in H;rewrite H,Nat.add_0_r;reflexivity.
     + split;[|split;[exact(funded_check _ _ _ _ _ _ _ H)|lia]].
       intros bank inc;cbn [leaf body_proof check D];change ((if member bank t then Some (mass t) else None)=Some (mass t)).
       assert (hit:member bank t=true) by (apply member_exact,inc;left;reflexivity). now rewrite hit.
   - apply unchanged;intro bank;exact H. }
 destruct (walk_correct a (check a u E) b _ _ E D _ vars _ _ _ chk) as [r [R [h [j [Arg [Body [L J]]]]]]].
 pose (xs:=tokens(entries r)). pose proof (Body xs (incl_refl xs)) as B.
 assert (fund:list_sum (map mass xs)<=j).
 { pose (sem:=fun i t c=>E i t=true /\ c=mass t).
   eapply (pay_mass a u sem);[intros i t c [_ ->];lia|].
   eapply read_args_sound;[intros; eapply read_observation;[unfold reflects,sem;intros;reflexivity|eassumption]|exact Arg]. }
 exists r,h,j;split;[exact R|split;[exact Arg|split;[exact B|split;[exact L|split;[exact J|]]]]].
 cbn [check];rewrite domain_inverse_all;change (check a b (D xs) q (body_proof r)=Some h) in B.
 fold xs;unfold D in B;rewrite B. unfold accurate in Arg;fold xs in Arg;rewrite Arg.
 split;[reflexivity|cbn [mass];pose proof (funded_check _ _ _ _ _ _ _ chk);lia].
Qed.
Print Assumptions computed.
