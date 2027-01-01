import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   Machine-checked top-level assembly seam for `Conjectures.Bsd.S3P761CommonSupply`. -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower (Tower Curve Color)
open Conjectures.Bsd.RadcomC06Faithful (Monster RRegular CurveGood R PacketRF)
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.SpineP677 (PacketRFFullFixed)
open Conjectures.Bsd.P709Front (CommonSupply goodPrimes common_primes)

/-- Abstracted C04 simultaneous world + packet construction with `Book2Keep.Bookable2`
    and `RadcomMegaC07C08.Coords`. -/
def C04SimultaneousFixed : Prop :=
  ∀ (s : Finset Curve), s.Nonempty →
    ∃ (P : GoodSet) (W : Coh) (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed)
      (_ : Monster W) (_ : W.TorComplete) (_ : W.Scaled) (_ : RRegular W P),
      Book2Keep.Bookable2 W ∧ (∃ d, SeedC04.Sep.CatSep d (cohN W)) ∧
      ∀ E ∈ s, (∀ p ∈ P, CurveGood E p) ∧
        ∃ (K : ℝ) (q : PacketRF W P E), 0 ≤ K ∧
          ∀ a : Finset ℕ, a.Nonempty →
            PacketRFFullFixed (q.shift (-SeedC03.HMat.diagId a)) a 1 K

/-- Abstracted C06 stage upgrade on a simultaneous world `(W, P)` producing good tagged tests
    and uniformly bounded marked full packets on all nonempty `E`-colored supports. -/
def C06StageFixed : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    (P : GoodSet) [RRegular W P],
    (∃ d, SeedC04.Sep.CatSep d (cohN W)) →
    (∀ c : Color, (∀ p ∈ P, CurveGood (c.curve T.E) p) ∧
      ∃ (K : ℝ) (q : PacketRF W P (c.curve T.E)), 0 ≤ K ∧
        ∀ a : Finset ℕ, a.Nonempty →
          PacketRFFullFixed (q.shift (-SeedC03.HMat.diagId a)) a 1 K) →
    (∃ Y : TowerUnified.Tests T (cohN W), TestsExt.Good Y ∧ TestsExt.Tagged Y) ∧
    ∃ N : ℕ, ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, SeedEcTower.color i = .E) →
      ∃ (q : PacketRF W P T.E) (m : TowerUnified.MarkMap T (R W P)) (K : ℝ),
        PacketRFFullFixed q s 1 K ∧ PacketRFExt.Marked q s m ∧ K ≤ N

/-- Clean assembly seam: `C04SimultaneousFixed` + `C06StageFixed` implies `CommonSupply`. -/
theorem commonSupply_of_c04_c06 (hc04 : C04SimultaneousFixed) (hc06 : C06StageFixed) :
    CommonSupply := by
  classical
  intro T _ _ _
  let s : Finset Curve := {T.E, Curve.aux}
  have hmem : ∀ c : Color, c.curve T.E ∈ s := by
    intro c
    cases c <;> simp [s, Color.curve]
  obtain ⟨P, W, hC, hD, hT, hM, hTC, hS, hR, hBook, hSep, hCurves⟩ :=
    hc04 s ⟨T.E, hmem .E⟩
  have hP : P ≤ goodPrimes T.E :=
    (common_primes T.E P).mp fun c p hp => (hCurves (c.curve T.E) (hmem c)).1 p hp
  obtain ⟨hTests, hPack⟩ := hc06 T W P hSep fun c => hCurves (c.curve T.E) (hmem c)
  exact ⟨W, hC, hD, hT, hM, hTC, hS, P, hR, hP, hBook, hSep, hTests, hPack⟩

end Conjectures.Bsd.S3P761CommonSupplyAux
