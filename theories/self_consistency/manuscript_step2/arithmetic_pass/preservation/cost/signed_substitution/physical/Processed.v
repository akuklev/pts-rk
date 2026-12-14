(** Paid signed transformation of a concrete conversion in the processed
    operator of an application. All input numbers are physical. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptRoundPropagation Require Room.
From ManuscriptSignedSubstitution Require Fold.
From ManuscriptPassCertificateCost Require Hit Conversion Composition.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptObservationCost Require Payment.
From ManuscriptPhysicalSigned Require PassPrice Site LocalWindow ConversionRead WalkRoom.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R:=(model W R(Succ W)). Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition params a O H W R W' R' V K Wz Rz Wl Rl Wr Rr n k z d s t x y B i:=
 nth i[a;O;H;W;R;W';R';V;K;Wz;Rz;Wl;Rl;Wr;Rr;n;k;z;d;s;t;x;y;B]Zero.
Theorem conversion G v R H P K Wl Rl Wr Rr n k z d s t x y i j C F f u p q B proc A T child D E tm grade
 (src:derives G(raw(Room.raw v)R))(typing:derives G(six(Room.six v)H(Room.raw v)R))
 (dst:derives G(raw(PassPrice.raw_out v)P))(target:derives G(six(PassPrice.six_out v)K(PassPrice.raw_out v)P))
 (left_model:derives G(raw Wl Rl))(right_model:derives G(raw Wr Rr))
 (at_cut:derives G(Le k n))(sc:derives G(fact R(Succ(Room.raw v))Scope[n;z]))
 (parent:derives G(fact H(Succ(Room.six v))Rule[Succ n;D;E;Conversion.cert A T child d;tm;T;grade]))
 (ls:derives G(erases(Room.six v)H(Succ n)A s))(rs:derives G(erases(Room.six v)H(Succ n)T t))
 (left:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(right:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y]))
 (old:derives G(Le(Hit.whole i j C F f u p q)v))(bill:derives G(Le B(Room.raw v)))
 (operator:derives G(Composition.ticket B p proc))(inside:derives G(Le(Conversion.cert A T child d)proc)):
 derives G(PaidStep.ticket Tree(PassPrice.six_out v)K(WalkRoom.charge(PassPrice.local_base v))d n x y).
Proof.
 pose(a:=PassPrice.local_base v).
 pose(e:=params a(Room.six v)H(Room.raw v)R(PassPrice.raw_out v)P(PassPrice.six_out v)K(Room.raw v)R Wl Rl Wr Rr n k z d s t x y a).
 apply(LocalWindow.from_rows G true e).
 pose(grow:=ArithmeticTermTowerBounds.height_monotone 1280 1314 ltac:(lia) G v).
 constructor;[exact src|exact typing|exact dst|exact target|exact src|exact left_model|exact right_model|exact at_cut|exact sc|
 exact(ConversionRead.signed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ typing src parent ls rs)|exact left|exact right|
 exact(PassPrice.physical G v B i j C F f u p q proc A T child d n old bill operator inside(Payment.within _ _ _ _ _ 0 sc))|
 apply reflexive|apply or_left,grow|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 sc)grow)|
 exact(PassPrice.slot_raw G v)|exact(PassPrice.slot_six G v)].
Qed.
(** For smaller physical occurrences the same algorithm writes straight
    into the original 1280/1536 raw and six receiver pair. *)
Theorem canonical G b v O H W R R' K Wz Rz Wl Rl Wr Rr n k z d s t x y B
 (src:derives G(raw W R))(old:derives G(six O H W R))
 (dst:derives G(raw(Room.raw v)R'))(target:derives G(six(Room.six v)K(Room.raw v)R'))
 (mz:derives G(raw Wz Rz))(ml:derives G(raw Wl Rl))(mr:derives G(raw Wr Rr))
 (at_cut:derives G(Le k n))(sc:derives G(fact Rz(Succ Wz)Scope[n;z]))
 (row:derives G(fact H(Succ O)(Fold.opcode_of b)[Succ n;d;s;t]))
 (left:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(right:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y]))
 (phys:derives G(Le(Add(Succ n)d)B))(local:derives G(Le B(it 670 v)))(operand:derives G(Le z(it 823 v))):
 derives G(PaidStep.ticket(Fold.opcode_of b)(Room.six v)K(WalkRoom.charge(it 823 v))d n x y).
Proof. pose(a:=it 823 v).
 pose(e:=params a O H W R(Room.raw v)R'(Room.six v)K Wz Rz Wl Rl Wr Rr n k z d s t x y B).
 apply(LocalWindow.from_rows G b e).
 constructor;[exact src|exact old|exact dst|exact target|exact mz|exact ml|exact mr|exact at_cut|exact sc|exact row|exact left|exact right|exact phys|
 exact(transitive _ _ _ _ local(ArithmeticTermTowerBounds.height_monotone 670 823 ltac:(lia) G v))|
 apply or_right;exact(ArithmeticTermTowerBounds.monotone 153 _ _ _ local)|exact operand|
 exact(ArithmeticTermTowerBounds.height_monotone 1135 1280 ltac:(lia) G v)|apply reflexive].
Qed.
Print Assumptions conversion.
Print Assumptions canonical.
