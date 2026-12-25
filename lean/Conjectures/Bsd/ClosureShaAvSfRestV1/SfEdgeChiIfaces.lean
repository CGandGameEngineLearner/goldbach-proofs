import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
Pure signature-only interfaces for `ShaAV/SF/Edge` and `ShaAV/SF/Chi`
(excluding `SF/Jets`, owned separately).

Reuses verbatim already-merged `ClosureShaAvImpossibleV1` / `ClosureShaAvArenaV2`
(`ParamV`, `pBox`, `pΓ`, `IsEdgeV`, `tagV`, `PacketV`, `AR.prob`, `AR.Balanced`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvSfRestV1.EdgeChi

open scoped BigOperators
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-- Direction-cube vertices `Fin u.d → Fin 2` (OAI ShaAV/SF/Edge/Shift.lean). -/
abbrev Vertex (u : ParamV) := Fin u.d → Fin 2

/-- Integer direction embedding of a cube vertex (OAI ShaAV/SF/Edge/Shift.lean). -/
def dir {u : ParamV} (i : Vertex u) : Fin u.d → ℤ := fun k => (i k : ℤ)

/-- Boundary step vector inside `pBox u` (OAI ShaAV/SF/Edge/Shift.lean). -/
def stepVec {u : ParamV} (hr : u.r < u.W) (i : Vertex u) (b : Fin u.r) : pBox u :=
  fun k => ⟨(b : ℕ) * (i k : ℕ),
    lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (i k).isLt))
      (by simpa only [mul_one] using lt_trans b.isLt hr)⟩

/-- Marker multiplier `scale * P * L` (OAI ShaAV/SF/Chi/Score.lean). -/
def chiMult (sc P L : ℝ) : ℝ := sc * P * L

/-- Marker cash shift `mult * P` (OAI ShaAV/SF/Chi/Score.lean). -/
def chiCash (sc P L : ℝ) : ℝ := chiMult sc P L * P

/-- Pullback coordinate `(t + cash) / mult` (OAI ShaAV/SF/Chi/Score.lean). -/
def chiPull (sc P L t : ℝ) : ℝ := (t + chiCash sc P L) / chiMult sc P L

/-- Public task 4 (OAI ShaAV/SF/Edge/Shift.lean): direction cube edge validity,
tag translation identity `tag_sub`, cube permutation `rotate`, and boundary
probability bound over merged `ParamV`, `tagV`, `IsEdgeV`, `PacketV`. -/
def SfEdgeShiftBoundary : Prop :=
  (∀ (u : ParamV) (i j : Vertex u), i ≠ j → IsEdgeV (dir i - dir j)) ∧
  (∀ (u : ParamV) (hr : u.r < u.W) (q : Fin u.d → pΓ u) (i : Vertex u)
    (e : Fin u.d → ℤ) (x : pBox u) (z : pΓ u) (b : Fin u.r),
    (∀ k : Fin u.d, u.r ≤ (x k : ℕ)) →
    tagV q e (x - stepVec hr i b) z b = tagV q (e - dir i) x z b) ∧
  (∀ (u : ParamV) (hr : u.r < u.W) (i : Vertex u),
    ∃ σ : Equiv.Perm ((pBox u × pΓ u) × Fin u.r),
      ∀ w, σ w = ((w.1.1 - stepVec hr i w.2, w.1.2), w.2)) ∧
  (∀ (u : ParamV) (hr : u.r < u.W) (p : PacketV u),
    Balanced (p.m.apply) →
    prob (fun w => ∃ k : Fin u.d, ((p.m w).1 k : ℕ) < u.r) ≤
      (u.d : ℝ) * ((u.r : ℝ) / (u.W : ℝ)))

/-- Public task 5 (OAI ShaAV/SF/Edge/Packing.lean): thermal-packing arithmetic
allowance inequality, convex combination bound for `θ = 1 - 2 * δ`, and
`exp`-moment witness inequality for finite stars. -/
def SfEdgeThermalAllowance : Prop :=
  (∀ (P δ θ g N B : ℝ),
    0 < P → 0 < δ → 0 < θ → θ = 1 - 2 * δ → 1 / 2 ≤ θ → θ ≤ 1 →
    0 ≤ g → g ≤ P → 0 ≤ N → N ≤ P ^ 105 → 0 ≤ B → B ≤ P ^ 2000 →
    4 * (δ * P ^ 2000) + δ * P ^ 105 + P ≤ P ^ 2 →
    δ * B + (B / (2 * θ) + θ * g) + (δ * B + δ * N) ≤ B / 2 + P ^ 2) ∧
  (∀ (δ θ B : ℝ), 0 < δ → 0 < θ → θ = 1 - 2 * δ → 1 / 2 ≤ θ → 0 ≤ B →
    B / (2 * θ) ≤ B / 2 + 2 * δ * B) ∧
  (∀ {ι : Type*} (s : Finset ι) (hs : s.Nonempty),
    ∀ (f : ι → ℝ) (B : ℝ),
      (∀ i ∈ s, f i ≤ B) → s.sup' hs f ≤ B) ∧
  (∀ {P δ : ℝ}, 0 < P → δ ≤ 1 / (2 * P ^ 6) → δ + δ ≤ 1 / P ^ 6)

/-- Public task 6 (OAI ShaAV/SF/Chi/{Score,Dose,Cover}.lean): marker-charge scaling
algebra, pullback cancellation, Gaussian-clip rounding triangle bound, and
shield/leakage length-gap inequality. -/
def SfChiScoreCover : Prop :=
  (∀ (sc P L : ℝ), 0 < sc → 0 < P → 0 < L →
    0 < chiMult sc P L ∧ 0 < chiCash sc P L ∧
    chiMult sc P L * (-P) + (-chiCash sc P L) = -(2 * chiCash sc P L) ∧
    chiMult sc P L * P + (-chiCash sc P L) = 0 ∧
    ∀ t : ℝ, chiPull sc P L (chiMult sc P L * t - chiCash sc P L) = t) ∧
  (∀ (sc P L : ℝ), 0 < sc → 0 < P → 0 < L →
    ∀ (d₀ d₁ d₂ mesh g : ℝ),
      d₀ ≤ d₁ + d₂ → d₁ ≤ mesh → d₂ ≤ g →
      mesh + g ≤ sc / P →
      d₀ ≤ sc / P) ∧
  (∀ (q P L : ℝ), 0 < q → 0 < P → 0 < L →
    (10 / L) * chiMult q P L = 10 * q * P) ∧
  (∀ (u : ParamV) (q : ℚ), 0 < scale q →
    0 < u.P → 0 < u.L →
    ∃ glo ghi mesh : ℝ,
      glo = -(2 * chiCash (scale q) u.P u.L) ∧
      ghi = 0 ∧ 0 < mesh ∧ mesh ≤ scale q / u.P ^ 2)

end Conjectures.Bsd.ShaAvSfRestV1.EdgeChi
