import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureTowerUnified
import Conjectures.Bsd.ClosureExportRadcomCatMaps2

/-!
Signature-only export for WeakBSD P04 (C04.Construction) and P05 (C06.Stage)
over union-safe accepted modules C04Full3 + ClosureTowerUnified + CatMaps2.
Source reference: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
Hub/Sat/Defs.lean, C04/Packet/Defs.lean, C04/Join/Construction.lean, C06/Stage.lean.
-/

noncomputable section

namespace Conjectures.Bsd.P04P05Sig

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04

/-- Saturation cardinal condition from Hub/Sat/Defs.lean. -/
structure SaturationCard (k : Cardinal.{1}) : Prop where
  infinite : Cardinal.aleph0 ≤ k
  big (I : Type) : Cardinal.lift.{1} (Cardinal.mk I) ≤ k
  pow (I : Type) : k ^ (Cardinal.lift.{1} (Cardinal.mk I)) ≤ k

/-- Bundle and cut weight bound from Hub/Sat/Defs.lean. -/
structure Weight (V : Coh) [V.Here] (k : Cardinal.{1}) : Prop where
  bundle : ∃ s : Set V.C.Ob, Cardinal.mk s ≤ k ∧ (∀ A ∈ s, V.Bundle A) ∧
    ∀ A, V.Bundle A → ∃ B ∈ s, ∃ f : V.C.Arr, Sheet.Arr.On f A B ∧ f.Iso
  cut (A : V.C.Ob) : V.Bundle A → Cardinal.mk (Set.Iic (V.η.ob A).full) ≤ k

/-- Monster saturation interface from Hub/Sat/Defs.lean. -/
structure MonsterAt (W : Coh) [W.Here] (k : Cardinal.{1}) : Prop extends SaturationCard k where
  weight : Weight W k

/-- PacketRF data record from C04/Packet/Defs.lean (wall representation plus packet cuts
indexed by dyadic level). -/
structure PacketRF (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]
    (E : Conjectures.Bsd.SeedC06.Curve) extends WallRep (W.R P) ℤ where
  cut : SeedC03.HMat ℕ → Box → ℝ → SeedC03.QRow ℕ → ℕ → ℝ → W.G.Cut

/-- Translate packet widths by `B` matching PacketRF.shift from C04/Packet/Defs.lean. -/
def PacketRF.shift {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
    {E : Conjectures.Bsd.SeedC06.Curve} (q : PacketRF W P E) (B : SeedC03.HMat ℕ) :
    PacketRF W P E where
  toWallRep := q.toWallRep.shift B
  cut A := q.cut (B + A)

/-- Cut-typing condition matching PacketRF.Typed.le from C04/Packet/Defs.lean. -/
def PacketRF.CutBounded {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
    {E : Conjectures.Bsd.SeedC06.Curve} (q : PacketRF W P E) : Prop :=
  ∀ (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ) (v : SeedC03.QRow ℕ) (g : ℕ) (b : ℝ),
    q.cut A B w v g b ≤ (W.η.ob ((W.rf (q.X A)).S B w)).full

/-- Full rational wall realization with non-negative grid constant and bounded packet cuts. -/
structure PacketRF.WallFull {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
    {E : Conjectures.Bsd.SeedC06.Curve} (q : PacketRF W P E)
    (s : Finset ℕ) (c K : ℝ) : Prop where
  isRat : q.toWallRep.IsRat s c
  K_nonneg : 0 ≤ K
  cutBounded : q.CutBounded

/-- Tower marker realization on rational wall domains matching PacketRF.Marked. -/
structure PacketRF.Marked {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
    {E : Conjectures.Bsd.SeedC06.Curve} (q : PacketRF W P E)
    (T : Conjectures.Bsd.SeedEcTower.Tower) (s : Finset ℕ)
    (m : Conjectures.Bsd.TowerUnified.MarkMap T (W.R P)) : Prop where
  laws : Conjectures.Bsd.TowerUnified.MarkLaws q.toWallRep (WallDom.rat s) (WallDom.rat s).Valid m
  cover : Conjectures.Bsd.TowerUnified.MarkCover q.toWallRep (WallDom.rat s) (WallDom.rat s).Valid m

/-- P04 signature-only provider class (C04/Join/Construction.lean): simultaneous packet-RF
realization for every nonempty finite set of curves over a bookable, regular, saturated coherence. -/
class Construction : Prop where
  simultaneous (s : Finset Conjectures.Bsd.SeedC06.Curve) (ne : s.Nonempty) :
    ∃ (P : GoodSet) (W : Coh) (_ : W.Here) (_ : W.C.Length)
      (_ : W.Dense) (_ : W.Trimmed)
      (_ : W.TorComplete) (_ : W.Scaled)
      (_ : ∃ k : Cardinal.{1}, MonsterAt W k)
      (_ : W.RRegular P),
      W.Bookable ∧ (∃ D₀, Sep.CatSep D₀ W.C) ∧
      ∀ E ∈ s, ∃ (K : ℝ) (q : PacketRF W P E), 0 ≤ K ∧
        ∀ a : Finset ℕ,
          (q.shift (-SeedC03.HMat.diagId a)).WallFull a 1 K ∧
          (q.shift (-SeedC03.HMat.diagId a)).toWallRep.Triangle a

/-- P05 signature-only provider class (C06/Stage.lean): stage realization over unified Tower and Coh. -/
class Stage : Prop where
  build (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [W.Here] [W.C.Length] [W.Dense] [W.Trimmed] [W.TorComplete] [W.Scaled]
    [W.RRegular P]
    (sat : ∃ k : Cardinal.{1}, MonsterAt W k)
    (sep : ∃ D₀, Sep.CatSep D₀ W.C)
    (input : ∀ c : Conjectures.Bsd.SeedC03.Color,
      ∃ (K : ℝ) (q : PacketRF W P (c.curve ⟨T.E.a, T.E.b, T.E.disc⟩)), 0 ≤ K ∧
        ∀ a : Finset ℕ,
          (q.shift (-SeedC03.HMat.diagId a)).WallFull a 1 K ∧
          (q.shift (-SeedC03.HMat.diagId a)).toWallRep.Triangle a) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : Finset ℕ, s.Nonempty →
        (∀ i ∈ s, Conjectures.Bsd.SeedEcTower.color i = .E) →
        ∃ (q : PacketRF W P ⟨T.E.a, T.E.b, T.E.disc⟩)
          (m : Conjectures.Bsd.TowerUnified.MarkMap T (W.R P)),
          q.WallFull s 1 K ∧ q.Marked T s m

end Conjectures.Bsd.P04P05Sig

theorem Conjectures.Bsd.ClosureExportRadcomP04P05Sig (n : ℕ) : 6 ∣ n ^ 3 + 5 * n := by
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases h : n % 6 <;> simp [Nat.dvd_iff_mod_eq_zero, pow_succ, Nat.mul_mod, Nat.add_mod, h]
