(** A semantic substitution step consumes its child's four bounded table
    fields and allocates the two final tables independently of both results.
    Slots of the argument vector are named by the literal premises below. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceAssignments Require CutFamily Raising.
From ManuscriptLookupCoherence Require ContextLookup.
From ManuscriptUntaggedEquality Require Sites Family Midpoint StagePacket StageAllocation StageModels Occurrence ProductStep.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation sites := Raising.sites_of.
Local Abbreviation moved := Raising.moved.

Definition arguments n k u l r x y ut lt rt w b c i:=nth i[n;k;u;l;r;x;y;ut;lt;rt;w;b;c]Zero.
Record inputs G (p a:nat->term):={
 original:derives G(raw(p 0)(p 1));
 models:derives G(Sites.tables(sites p));
 fee:derives G(Le(Midpoint.fee(p 0))(p 3));
 site_raw:derives G(Le(p 3)(p 7));
 site_six:derives G(Le(p 5)(p 7));
 cutoff:derives G(Le(a 1)(a 0));
 scoped:derives G(row(p 0)(p 1)Scope[a 0;a 2]);
 left:derives G(row(p 0)(p 1)Substitute[a 1;a 2;a 3;a 5]);
 right:derives G(row(p 0)(p 1)Substitute[a 1;a 2;a 4;a 6]);
 operand_site:derives G(Sites.site(sites p)(a 0)(a 2)(a 7)(a 10));
 left_site:derives G(Sites.site(sites p)(Succ(a 0))(a 3)(a 8)(a 11));
 right_site:derives G(Sites.site(sites p)(Succ(a 0))(a 4)(a 9)(a 12))
}.

Lemma move_inputs G J f p a (m:mv G J f)(data:inputs G p a):inputs J (moved f p)(moved f a).
Proof.
 destruct data as [o t bill rw sw k sc l r arg ls rs]. constructor.
 - pose proof(m _ o)as A;rewrite model_rename in A;exact A.
 - pose proof(m _ t)as A;rewrite Sites.tables_ren in A;unfold Sites.tables in A;rewrite !Raising.sites_moved in A;exact A.
 - pose proof(m _ bill)as A;cbn[rename_formula]in A;rewrite Midpoint.fee_ren in A;exact A.
 - exact(m _ rw).
 - exact(m _ sw).
 - exact(m _ k).
 - pose proof(m _ sc)as A;rewrite fact_rename in A;exact A.
 - pose proof(m _ l)as A;rewrite fact_rename in A;exact A.
 - pose proof(m _ r)as A;rewrite fact_rename in A;exact A.
 - pose proof(m _ arg)as A;rewrite Raising.site_move in A;exact A.
 - pose proof(m _ ls)as A;rewrite Raising.site_move in A;exact A.
 - pose proof(m _ rs)as A;rewrite Raising.site_move in A;exact A.
Qed.

Definition frame (p:nat->term) U P T L S K B D i:=
 match i with 8=>U|9=>P|10=>T|11=>L|12=>S|13=>K|14=>B|15=>D|_=>p i end.
Lemma packet_move p z n x y f:rename_formula f(StagePacket.packet(sites p)z n x y)=
 StagePacket.packet(sites(moved f p))(rn f z)(rn f n)(rn f x)(rn f y).
Proof. rewrite StagePacket.packet_ren. apply Occurrence.packet_ext,Raising.sites_moved. Qed.

Lemma in_tables G p a U P T L (data:inputs G p a)
 (dst:derives G(raw U P))(new:derives G(six T L U P))
 (uf:derives G(Le(it 2112(p 7))U))(tf:derives G(Le(it 1536(p 7))T))
 (child:derives G(StagePacket.packet(sites p)(p 7)(Succ(a 0))(a 3)(a 4))) :
 derives G(Family.family(sites p)T L T(a 0)(a 5)(a 6)).
Proof.
 eapply StagePacket.take;[exact child|]. intros J f m h fit state;rewrite Raising.family_move.
 destruct(move_inputs _ _ _ _ _ m data)as [o tbl pay rw sw kn sc l r arg ls rs].
 pose proof(m _ dst)as endraw;rewrite model_rename in endraw.
 pose proof(m _ new)as endsix;rewrite TypingViews.model_ren in endsix.
 pose proof(m _ uf)as u;pose proof(m _ tf)as t;cbn[rename_formula]in u,t;rewrite ArithmeticTermTowerBounds.iterate_rename in u,t.
 pose proof(and_right _ _ _ (and_right _ _ _ state))as prior.
 change(derives J(Family.family(act f(sites p))(h 2)(h 3)(h 2)(Succ(rn f(a 0)))(rn f(a 3))(rn f(a 4))))in prior.
 rewrite(ContextLookup.family_tables _ _ _ _ _ _ _ _ (Raising.sites_moved f p))in prior.
 pose(q:=frame(moved f p)(rn f U)(rn f P)(rn f T)(rn f L)(h 2)(h 3)(h 0)(h 1)).
 pose(b:=moved f a).
 apply(ProductStep.own _ _ _ _ (it 1120(q 7))).
 exact(CutFamily.substituted J q (b 0)(b 1)(b 2)(b 3)(b 4)(b 5)(b 6)(b 7)(b 8)(b 9)(b 10)(b 11)(b 12)(h 2)
   o tbl (and_left _ _ _ state)(and_left _ _ _ (and_right _ _ _ state)) endraw endsix
   pay sw rw (fit 2 ltac:(lia))(fit 0 ltac:(lia)) u t kn sc l r arg ls rs prior).
Qed.

Lemma table_price G z i (ok:i<=2112):
 derives G(Le(ArithmeticFiniteSetActions.capacity(Succ(it i z)))(it 2120 z)).
Proof.
 pose(priced:=ArithmeticTermTowerBounds.expression_bound (ArithmeticFiniteSetActions.capacity(Succ(Var 0))) G
   (fun _=>it i z)(it 2112 z)(fun _=>ArithmeticTermTowerBounds.height_monotone _ _ ok G z)).
 eapply transitive;[exact priced|]. rewrite <-ArithmeticTermTowerBounds.iterate_add;
   apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.

Theorem from_rows G p a (data:inputs G p a)
 (child:derives G(StagePacket.packet(sites p)(p 7)(Succ(a 0))(a 3)(a 4))):
 derives G(StagePacket.packet(sites p)(it 2120(p 7))(a 0)(a 5)(a 6)).
Proof.
 eapply(StageAllocation.open_at G (p 7) 2112 1 (fun _=>1536));intros J f m R H bank.
 rewrite packet_move,ArithmeticTermTowerBounds.iterate_rename.
 pose(z:=rn f(p 7)). pose(q:=fun i=>nth i[it 2112 z;R;it 1536 z;H 0]Zero).
 destruct(StageModels.members _ _ _ _ _ _ bank 0 ltac:(lia))as [paid new].
 pose(dst:=StageModels.raw_model _ _ _ _ _ _ bank).
 apply(StagePacket.put J _ q).
 - intros [|[|[|[|j]]]] ok;try lia;cbn[q nth].
   + apply ArithmeticTermTowerBounds.height_monotone;lia.
   + eapply transitive;[exact(StageModels.raw_bound _ _ _ _ _ _ bank)|apply table_price;lia].
   + apply ArithmeticTermTowerBounds.height_monotone;lia.
   + eapply transitive;[exact paid|apply table_price;lia].
 - apply and_intro;[exact dst|apply and_intro;[exact new|]].
   pose proof(m _ child)as old;rewrite packet_move in old.
   exact(in_tables J (moved f p)(moved f a)(it 2112 z)R(it 1536 z)(H 0)
     (move_inputs _ _ _ _ _ m data)dst new (reflexive _ _)(reflexive _ _)old).
Qed.
Print Assumptions from_rows.
