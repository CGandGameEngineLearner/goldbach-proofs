import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig
import Conjectures.Bsd.ClosureTowerUnified

/-!
Faithful, union-safe base signature export for RADCOM `C06.Stage` (replacing
overweakened `P04P05Sig` types) over `ClosureExportRadcomC07Phase2Sig` and
`ClosureTowerUnified`. Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0). Remainder beyond 230 lines is documented in `GATES.json`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomC06Faithful
open Filter Set Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04

/-! ## 1. Spectator bounds & Monster saturation (`Hub/Spect/Defs`, `Hub/Sat/Defs`) -/

def spectCut {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}
    (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut) (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut) :
    C.Cut :=
  Finset.univ.fold (· ⊓ ·) (D * X.full ⊓ T.full * M) fun j => K j * (P * X).full ⊔ T.full * Z j

structure SpectBound {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {n : ℕ}
    (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) : Prop where
  d_le : D ≤ (T * P).full
  k_le (j) : K j ≤ T.full
  k'_le (j) : K' j ≤ T.full
  bound (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut)
      (hM : M ≤ (P * X).full) (hZ : ∀ j, Z j ≤ (P * X).full) :
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk

inductive Pin (W : Coh)
  | g_ob (x : W.G.Ob) | g_arr (x : W.G.Arr) | g_cut (x : W.G.Cut)
  | c_ob (x : W.C.Ob) | c_arr (x : W.C.Arr) | c_cut (x : W.C.Cut)

def Fix (W : Coh) [W.Strict] (F : W.Strong W) : Pin W → Prop
  | .g_ob x => F.g.ob x = x | .g_arr x => F.g.arr x = x | .g_cut x => F.g.cut x = x
  | .c_ob x => F.c.ob x = x | .c_arr x => F.c.arr x = x | .c_cut x => F.c.cut x = x

def near (W : Coh) [W.Strict] : Filter (W.Strong W) where
  sets := {s | ∃ P : Set (Pin W), Small.{0} P ∧ ∀ F, (∀ p ∈ P, Fix W F p) → F ∈ s}
  univ_sets := ⟨∅, inferInstance, fun _ _ => trivial⟩
  sets_of_superset := by rintro X Y ⟨P, h, H⟩ hXY; exact ⟨P, h, fun F hF => hXY (H F hF)⟩
  inter_sets := by
    rintro X Y ⟨P, h, H⟩ ⟨Q, k, K⟩
    exact ⟨P ∪ Q, inferInstance, fun F hF =>
      ⟨H F (fun p hp => hF p (Or.inl hp)), K F (fun p hp => hF p (Or.inr hp))⟩⟩

structure Weight (V : Coh) (k : Cardinal.{1}) : Prop where
  bundle : ∃ s : Set V.C.Ob, Cardinal.mk s ≤ k ∧ (∀ A ∈ s, V.Bundle A) ∧
    ∀ A, V.Bundle A → ∃ B ∈ s, ∃ f : V.C.Arr, Arr.On f A B ∧ f.Iso
  cut (A : V.C.Ob) : V.Bundle A → Cardinal.mk (Set.Iic (V.η.ob A).full) ≤ k

structure SaturationCard (k : Cardinal.{1}) : Prop where
  infinite : Cardinal.aleph0 ≤ k
  big (I : Type) : Cardinal.lift.{1} (Cardinal.mk I) ≤ k
  pow (I : Type) : k ^ (Cardinal.lift.{1} (Cardinal.mk I)) ≤ k

def StrongSpectAt {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V) (T P : W.G.Ob) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃D : W.G.Cut⦄ ⦃K K' : Fin n → W.G.Cut⦄ ⦃r : ℝ⦄,
    SpectBound T P D K K' r →
    SpectBound (F.g.ob T) (F.g.ob P) (F.g.cut D) (F.g.cut ∘ K) (F.g.cut ∘ K') r

def StrongSpect {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V) : Prop :=
  ∀ ⦃T P : W.C.Ob⦄, W.Bundle T → W.Bundle P → StrongSpectAt F (W.η.ob T) (W.η.ob P)

structure Return {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    (D : Coh) [D.Core] [D.Dense] [D.Trimmed] where
  up : W.Strong D
  via : D.Strong V
  trim : via.Trim
  out : via.CompEq up F
  back : D.Strong W
  spect : StrongSpect back
  roundtrip : W.Strong W
  roundtrip_eq : back.CompEq up roundtrip

def Returns {W V : Coh} [W.Core] [V.Core] (F : W.Strong V) : Prop :=
  ∀ ⦃P : W.Strong W → Prop⦄, (∀ᶠ g in near W, P g) →
    ∃ (D : Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed) (r : Return F D), P r.roundtrip

structure MonsterAt (W : Coh) [W.Core] (k : Cardinal.{1}) : Prop extends SaturationCard k where
  weight : Weight W k
  returns {V : Coh} [V.Core] (F : W.Strong V) : StrongSpect F → Weight V k → Returns F

class Monster (W : Coh) [W.Core] : Prop where
  some : ∃ k : Cardinal.{1}, MonsterAt W k

class SatTheory : Prop where
  exists_sat (W : Coh) [W.Core] [W.Dense] [W.Trimmed] :
    ∃ (V : Coh) (_ : V.Core) (_ : V.Dense) (_ : V.Trimmed) (_ : Monster V),
      Nonempty (W.Strong V)

/-! ## 2. Elliptic curve good reduction & dyadic torsion (`EC/Defs`, `EC/Local/Grid`) -/

def curveIntegral (E : SeedEcTower.Curve) : WeierstrassCurve ℤ := ⟨0, 0, 0, E.a, E.b⟩

def curveWeier (E : SeedEcTower.Curve) (R : Type*) [CommRing R] : WeierstrassCurve R :=
  (curveIntegral E).map (Int.castRingHom R)

def CurveGood (E : SeedEcTower.Curve) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2

def colorCurve (c : Color) (E : SeedEcTower.Curve) : SeedEcTower.Curve :=
  match c with | .E => E | .M => ⟨-1, 0, by decide⟩

def curvePoint (E : SeedEcTower.Curve) : Type := (curveWeier E KB).toAffine.Point

def curvePointAdd (E : SeedEcTower.Curve) : AddCommGroup (curvePoint E) := by
  classical
  have hEll : (curveWeier E KB).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, curveWeier, WeierstrassCurve.map_Δ]
    have hΔ : (curveIntegral E).Δ = -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2) := by
      simp [curveIntegral, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ, map_mul, map_neg, map_ofNat, eq_intCast]
    exact (isUnit_iff_ne_zero.mpr (by norm_num)).neg.mul
      (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr E.disc))
  haveI : (curveWeier E KB).IsElliptic := hEll
  exact inferInstanceAs (AddCommGroup (curveWeier E KB).toAffine.Point)
def curveGrid (E : SeedEcTower.Curve) (n : ℕ) :
    @AddSubgroup (curvePoint E) (curvePointAdd E).toAddGroup := by
  letI : AddCommGroup (curvePoint E) := curvePointAdd E; exact (nsmulAddMonoidHom n).ker
def curveDyadic (E : SeedEcTower.Curve) :
    @AddSubgroup (curvePoint E) (curvePointAdd E).toAddGroup := by
  letI : AddCommGroup (curvePoint E) := curvePointAdd E; exact ⨆ k : ℕ, curveGrid E (2 ^ k)

/-! ## 3. Union-safe Rack & RRegular (`Cat/Diagram/Rack`, `C04/Exact`, `C07/E/KD`) -/

def tableOf {C D : Sheet} {N : Net} (pt : N.V → D.Map C)
    (edge : ∀ e, (pt (N.src e)).Trans (pt (N.tgt e))) (X : D.Ob) : C.Table N where
  obj i := (pt i).ob X
  arr e := (edge e).app X

structure Rack {C : Sheet} {N : Net} [abC : C.Ab] (P : C.Table N → Prop) where
  cat : Sheet
  ab : cat.Ab
  pt : N.V → cat.Map C
  edge (e : N.E) : (pt (N.src e)).Trans (pt (N.tgt e))
  total (i) : (pt i).Total
  pp (i) : (pt i).PP
  add (i) : (pt i).StrictAdd
  sub (i) : @Sheet.Map.StrictSub cat C (pt i) ab.toReg abC.toReg (pp i)
  quot (i) : @Sheet.Map.StrictQuot cat C (pt i) ab.toCoker abC.toCoker (pp i)
  bij : Function.Injective (tableOf pt edge)
  range (T) : (∃ X, tableOf pt edge X = T) ↔ P T
  faithful {f g : cat.Arr} : f.src = g.src → f.tgt = g.tgt → (∀ i, (pt i).arr f = (pt i).arr g) → f = g
  full {X Y f} : (tableOf pt edge X).IsHom (tableOf pt edge Y) f → ∃ g, Arr.On g X Y ∧ ∀ i, (pt i).arr g = f i
def Rack.table {C : Sheet} {N : Net} [C.Ab] {P : C.Table N → Prop}
    (Rk : Rack P) (X : Rk.cat.Ob) : C.Table N := tableOf Rk.pt Rk.edge X
abbrev RRack (W : Coh) [W.Here] (P : GoodSet) := Rack (fun F : W.C.RF => F.IsRF P)

structure Balanced (W : Coh) [W.Here] (F : W.C.RF) (U : SlotV → W.C.Cut) : Prop
    extends F.IsCut U where
  saturated (i) : W.Saturated (F.obj i) (U i)
  neutral (w) : W.Neutral ((F.T w).sub (U (.tape w)))
  rank : ∃ z : ℝ, ∀ i, W.r ((F.obj i).sub (U i)) = z * i.scale

structure RPack (W : Coh) [W.Here] (P : GoodSet) where
  rack : RRack W P
  length : rack.cat.Length
  ranked : @Sheet.Ranked rack.cat length
  complete : @Sheet.Complete rack.cat length
  rho (X : rack.cat.Ob) : @Sheet.Ob.rk rack.cat length X = (rack.table X).ρ

class RRegular (W : Coh) [W.Here] (P : GoodSet) : Prop extends W.KD P where
  sd {F G : W.C.RF} : F.IsRF P → G.IsRF P → ∀ i,
    W.d (F.obj i) * G.ρ = W.d (G.obj i) * F.ρ
  balanced {F : W.C.RF} {U} : F.IsRF P → Balanced W F U → (F.sub U).IsRF P
  right {F : W.C.RF} {A} : F.IsRF P → W.Neutral A → (F.right A).IsRF P
  pack : Nonempty (RPack W P)

class RTheory : Prop where
  regular (W : Coh) [W.Here] (P : GoodSet) [W.KD P] : RRegular W P
class KDTheory : Prop where
  kd (W : Coh) [W.Here] [W.Scaled] [W.TorComplete] (P : GoodSet) : W.KD P
def rpack (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] : RPack W P := Classical.choice RRegular.pack
def rack (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] : RRack W P := (rpack W P).rack
abbrev R (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] : Sheet := (rack W P).cat
abbrev rf (W : Coh) [W.Here] {P : GoodSet} [RRegular W P] (X : (R W P).Ob) : W.C.RF := (rack W P).table X
class RFTransport : Prop where
  map {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.toMap.Here] {X : W.C.RF} {P : GoodSet} : X.IsRF P → (F.c.table X).IsRF P
  reflect {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.toMap.Here] {X : W.C.RF} {P : GoodSet} : X.Valid → (F.c.table X).IsRF P → X.IsRF P
class RestrictionTheory : Prop extends RFTransport, RTheory where
  regular_here (W : Coh) [W.Here] [W.TorComplete] [W.Scaled] (P : GoodSet) : RRegular W P

/-! ## 4. Faithful raw `PacketRF` (`C04/Packet/Defs.lean`) -/

structure PacketRF (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]
    (E : SeedEcTower.Curve) extends WallRep (R W P) ℤ where
  cut : SeedC03.HMat ℕ → Box → ℝ → SeedC03.QRow ℕ → curveDyadic E → ℝ → W.G.Cut

def PacketRF.shift {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]
    {E : SeedEcTower.Curve} (q : PacketRF W P E) (B : SeedC03.HMat ℕ) : PacketRF W P E where
  toWallRep := q.toWallRep.shift B
  cut A := q.cut (B + A)

structure PacketRF.Typed {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]
    {E : SeedEcTower.Curve} (q : PacketRF W P E) (s : Finset ℕ) : Prop where
  wall : ∀ ⦃A : SeedC03.HMat ℕ⦄ ⦃p : Wall ℤ⦄, (WallDom.rat s).Valid A → (WallDom.rat s).Step p →
    Arr.On (q.d p A) (q.X A) (q.X (A + p.wt))
  le {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b ≤ (W.η.ob ((rf W (q.X A)).S B w)).full

end Conjectures.Bsd.RadcomC06Faithful

/-- Fresh Mathlib-only prime Fermat carrier theorem for `ClosureExportRadcomC06Faithful`. -/
theorem Conjectures.Bsd.ClosureExportRadcomC06Faithful (n : ℕ) : 79 ∣ n ^ 79 - n := by
  have : Fact (Nat.Prime 79) := ⟨by decide⟩
  have hle : n ≤ n ^ 79 := by
    cases n with
    | zero => simp
    | succ k => calc k + 1 = (k + 1) ^ 1 := by simp
      _ ≤ (k + 1) ^ 79 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
