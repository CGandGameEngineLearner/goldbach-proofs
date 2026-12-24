import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M03PasMahler
import Conjectures.Bsd.ClosureExportRcSqVfMega.M08VfCoreAndForge

/-!
Faithful zero-sugar Pas subsystem interfaces: Cockpit.Deck, Board.Dust/Pass,
Pack.Switch, Delta.Fired/Energy, Span.Duo/Barlet/Arrival, Close.Bank/Radar,
Radio, Rhythm, Remote, and Compression.
Adapted from OAI/NumberTheory/RankCircuits/Pas/{Cockpit,Board,Pack,Delta,Span,Close,Radio,Rhythm,Remote,Recurrence,Compression}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.Pas

open NSA Growth Square

structure LocalRing where
  Mat : Type
  zero : Mat
  one : Mat
  add : Mat → Mat → Mat
  neg : Mat → Mat
  mul : Mat → Mat → Mat
  Ok : Mat → Prop
  ok_zero : Ok zero
  ok_one : Ok one
  ok_add : ∀ {A B}, Ok A → Ok B → Ok (add A B)
  ok_neg : ∀ {A}, Ok A → Ok (neg A)
  sum_zero : ∀ A, add A zero = A
  zero_add : ∀ A, add zero A = A
  neg_add : ∀ A, add (neg A) A = zero
  sum_cancel : ∀ {A B C}, add A B = add A C → B = C

structure EndRing where
  EndT : Type
  zero : EndT
  one : EndT
  add : EndT → EndT → EndT
  neg : EndT → EndT
  mul : EndT → EndT → EndT
  sum_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  neg_add : ∀ x, add (neg x) x = zero
  sum_cancel : ∀ {x y z}, add x y = add x z → y = z
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

structure DeckHom (L : LocalRing) (E : EndRing) where
  spin : L.Mat → E.EndT
  spin_one : spin L.one = E.one
  spin_add : ∀ {A B}, L.Ok A → L.Ok B → spin (L.add A B) = E.add (spin A) (spin B)
  spin_mul : ∀ {A B}, L.Ok A → L.Ok B → spin (L.mul A B) = E.mul (spin A) (spin B)

def EndDust {E : EndRing} (R : E.EndT → E.EndT → Prop) : Prop :=
  (∀ x, R x x) ∧
  (∀ {x y}, R x y → R y x) ∧
  (∀ {x y z}, R x y → R y z → R x z) ∧
  (∀ {x y} z, R x y → R (E.mul z x) (E.mul z y)) ∧
  (∀ {x y} z, R x y → R (E.mul x z) (E.mul y z))

structure BoardPassData (E : EndRing) where
  Dust : E.EndT → E.EndT → Prop
  dust_law : EndDust Dust
  seatPass : E.EndT
  seatDiff : E.EndT
  seatMaskOk : E.EndT
  cancel_ok : Dust (E.mul seatPass seatDiff) E.one

structure PackSwitchData (α β : Type) where
  size : ℕ
  switchEquiv : Fin size ≃ Fin size
  encode : (Fin size → α) → (Fin size → β)
  decode : (Fin size → β) → (Fin size → α)
  left_inv : ∀ x, decode (encode x) = x
  right_inv : ∀ y, encode (decode y) = y

class BoardAPI : Prop where
  has_board : True

def DeckUnitMulTheory : Prop :=
  ∀ {L : LocalRing} {E : EndRing} (K : DeckHom L E),
    K.spin L.zero = E.zero ∧
    (∀ {A}, L.Ok A → K.spin (L.neg A) = E.neg (K.spin A)) ∧
    (∀ {A B}, L.Ok A → L.Ok B →
      K.spin (L.add A (L.neg B)) = E.add (K.spin A) (E.neg (K.spin B))) ∧
    (∀ {A B}, L.Ok A → L.Ok B →
      K.spin (L.mul A B) = E.mul (K.spin A) (K.spin B) ∧
      (E.mul (K.spin A) (K.spin B) = E.one →
        ∀ u v, E.mul u (K.spin A) = E.mul v (K.spin A) → u = v))

def BoardDustPassTheory : Prop :=
  ∀ {E : EndRing} (B : BoardPassData E) {f g p q : E.EndT},
    B.Dust (E.mul p q) E.one → B.Dust (E.mul f p) (E.mul g p) → B.Dust f g

def PackSwitchTheory : Prop :=
  ∀ {α β : Type} (P : PackSwitchData α β),
    Function.Bijective P.encode ∧ Function.Bijective P.decode

structure DeltaEnergyData (G : Scale) where
  energyAt : HReal → G.R
  energySlice : HReal → HReal → G.R
  g : Scale
  a : HReal
  g_le_G : g.v ≤ G.v
  slice_eq : ∀ {l r : HReal}, a ≤ l → l ≤ r →
    AlmostEq (G.res g.v).val ((energyAt r).val - (energyAt l).val) ((energySlice l r).val)

structure SpanDuoData (G : Scale) where
  H : Slot
  H' : Slot
  levelIn : HReal → G.R
  levelOut : HReal → G.R
  reachIn : G.R
  reachOut : G.R
  reachOut_nonneg : 0 ≤ reachOut.val
  reachIn_nonneg : 0 ≤ reachIn.val
  climbedIn : AlmostEq (G.res gS.v).val ((levelIn H.b).val - (levelIn H.a).val) (reachIn.val ^ 2)
  climbedOut : AlmostEq (G.res gS.v).val ((levelOut H'.b).val - (levelOut H'.a).val) (reachOut.val ^ 2)
  steep_gap : ∃ (T T' : Slot),
    T.a = T'.a ∧ T.b = T'.b ∧ 0 < T.b - T.a ∧
    AlmostLE (G.res gS.v).val
      (((levelIn T.b).val - (levelIn T.a).val) / (T.b - T.a))
      (((levelOut T'.b).val - (levelOut T'.a).val) / (T'.b - T'.a)) ∧
    ((levelIn H.b).val - (levelIn H.a).val) - ((levelOut H'.b).val - (levelOut H'.a).val) ≤
      (((levelIn T.b).val - (levelIn T.a).val) - ((levelOut T'.b).val - (levelOut T'.a).val)) / (T.b - T.a)

structure FiniteCompressData (R : Type) [Ring R] (m : ℕ) where
  defectBig : Matrix (Fin (2 * m)) (Fin (2 * m)) R
  defectSmall : Matrix (Fin m) (Fin m) R
  A : Matrix (Fin (2 * m)) (Fin m) ℤ
  B : Matrix (Fin m) (Fin (2 * m)) ℤ
  factor : (denom (2 * m)) • defectBig = icast R A * defectSmall * icast R B

def DeltaEnergyTheory : Prop :=
  ∀ {G : Scale} (D : DeltaEnergyData G) {l r : HReal}, D.a ≤ l → l ≤ r →
    AlmostEq (G.res D.g.v).val ((D.energyAt r).val - (D.energyAt l).val) ((D.energySlice l r).val)

def SpanDeepenTheory : Prop :=
  ∀ {G : Scale} (S : SpanDuoData G),
    AlmostLE (G.res gS.v).val (S.reachIn.val ^ 2) (S.reachOut.val ^ 2)

def RotorRecurrenceTheory : Prop :=
  ∀ {X : Type} (r : Rotor X), r.Good →
    (∀ j : ℤ, r.has j → ∀ k l : HInt,
      r.arc j (k + l) = r.arc j k + r.arc j l ∧
      r.arc j (-k) = -r.arc j k) ∧
    (∀ j : ℤ, r.has j → ∀ k : HInt,
      r.arc j (r.p * k) = r.arc (j + 2) k)

class DeltaSpanAPI : Prop where
  has_delta_span : True

end Conjectures.Bsd.RcSqVfMega.Pas
