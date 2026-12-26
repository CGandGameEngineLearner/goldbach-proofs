import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part081
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part091
import Conjectures.Erdos.P99.Part095
import Conjectures.Erdos.P99.Part097
import Conjectures.Erdos.P99.Part100
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part102
import Conjectures.Erdos.P99.Part103
import Conjectures.Erdos.P99.Part104
import Conjectures.Erdos.P99.Part105

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Block.RimOtherScale
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ro
open Price
theorem pos_shift (o x z : R2d) (R φ : ℝ) : pos o φ z = pos (o + R • x) φ z + R * pos 0 φ x := by
  have h : z - o = (z - (o + R • x)) + R • (x - 0) := by
    rw [sub_zero]
    abel
  rw [pos, pos, pos, h, inner_add_left, real_inner_smul_left]
theorem lvl_shift (o x z : R2d) (R φ : ℝ) : lvl o φ z = lvl (o + R • x) φ z + R * lvl 0 φ x := by
  have h : z - o = (z - (o + R • x)) + R • (x - 0) := by
    rw [sub_zero]
    abel
  rw [lvl, lvl, lvl, h, inner_add_left, real_inner_smul_left]
theorem exists_zeta {R d dir β : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hfar : Tendsto (fun n => R n * tiltDist (dir n) (β n)) atTop atTop)
    (hd : Limit.Near R d dir) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ ζ : ℝ, 0 < ζ ∧ 1 / ζ ≤ η * R n ∧ ∀ γ : ℝ, R n * tiltDist γ (β n) ≤ K → ζ ≤ tiltDist γ (d n) := by
  obtain ⟨C, hC⟩ := hd
  filter_upwards [hC, hR.eventually_gt_atTop 0, hfar.eventually_ge_atTop (K + C + 1 / η)] with n h1 h2 h3
  have h4 : 0 < 1 / η := by positivity
  refine ⟨1 / η / R n, by positivity, le_of_eq (by field_simp), fun γ hγ => ?_⟩
  rw [div_le_iff₀ h2]
  have t1 := mul_le_mul_of_nonneg_left (tiltDist_triangle (dir n) (d n) (β n)) h2.le
  have t2 := mul_le_mul_of_nonneg_left (tiltDist_triangle (d n) γ (β n)) h2.le
  rw [tiltDist_comm (dir n) (d n)] at t1
  rw [tiltDist_comm (d n) γ] at t2
  linarith
variable {S : Runs} {x : R2d}
theorem hull_slab (hx0 : 0 < pos 0 S.φ x) (hx1 : pos 0 S.φ x < S.lam) (hx : lvl 0 S.φ x = 0) (hR : Tendsto S.R atTop atTop) {h ρ : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᶠ n in atTop, slab (S.o n + S.R n • x) S.φ (S.R n * ρ / 2 + 10) (-(3 * h * (S.R n * ρ)) - 10) (-(h * (S.R n * ρ) / 8)) ⊆ hull (S.A n) ∧
      ∀ z ∈ hull (S.A n), |(inner ℝ (z - (S.o n + S.R n • x)) (e S.φ) : ℝ)| ≤ S.R n * ρ / 2 + 10 →
        (inner ℝ (z - (S.o n + S.R n • x)) (e (S.φ + π / 2)) : ℝ) ≤ h * (S.R n * ρ) / 8 := by
  have hM : 0 < S.lam + 1 := by linarith [S.lam_pos]
  filter_upwards [hullLocal S (S.lam + 1) (h * ρ / 8) hM (by positivity), hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / ρ)] with n h1 h2 h3
  rw [div_le_iff₀ hρ] at h3
  have h4 : S.R n * ρ ≤ S.R n * 1 := mul_le_mul_of_nonneg_left hρ1 h2.le
  have h5 : h * (S.R n * ρ) ≤ 1 / 8 * (S.R n * ρ) := mul_le_mul_of_nonneg_right hh8 (by positivity)
  have h6 : S.R n * pos 0 S.φ x ≤ S.R n * S.lam := mul_le_mul_of_nonneg_left hx1.le h2.le
  have h7 : 0 ≤ S.R n * pos 0 S.φ x := by positivity
  have h8 : 0 ≤ S.R n * S.lam := mul_nonneg h2.le S.lam_pos.le
  have hp : ∀ z, |pos (S.o n + S.R n • x) S.φ z| ≤ S.R n * ρ / 2 + 10 → |pos (S.o n) S.φ z| ≤ (S.lam + 1) * S.R n := by
    intro z hz
    rw [pos_shift (S.o n) x z (S.R n) S.φ]
    obtain ⟨h9, h10⟩ := abs_le.1 hz
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hl : ∀ z, lvl (S.o n) S.φ z = lvl (S.o n + S.R n • x) S.φ z := by
    intro z
    rw [lvl_shift (S.o n) x z (S.R n) S.φ, hx, mul_zero, add_zero]
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := mem_slab.1 hz
    refine (h1 z (hp z g1)).1 ?_ ?_
    · rw [hl]
      linarith
    · rw [hl]
      linarith
  · have g1 := (h1 z (hp z hz1)).2 hz
    rw [hl] at g1
    exact g1.trans (le_of_eq (by ring))
theorem side_far (hx0 : 0 < pos 0 S.φ x) (hx1 : pos 0 S.φ x < S.lam) (hx : lvl 0 S.φ x = 0) (hR : Tendsto S.R atTop atTop) : ∃ K : ℝ, ∀ (h ρ : ℝ), 0 < h → h ≤ 1 / 8 →
    0 < ρ → ρ ≤ 1 → ρ ≤ pos 0 S.φ x / 2 → ρ ≤ (S.lam - pos 0 S.φ x) / 2 →
    ∀ᶠ n in atTop, ∀ q ∈ S.A n, ∀ γ : ℝ, q + e γ ∈ S.A n →
      q ∈ slab (S.o n + S.R n • x) S.φ (S.R n * ρ / 2 + 10) (-(h * (S.R n * ρ) / 8)) (h * (S.R n * ρ) / 8) → S.R n * tiltDist γ (S.β n) ≤ K := by
  obtain ⟨K, _, hK⟩ := sideDir S
  refine ⟨K, fun h ρ hh hh8 hρ hρ1 hρ2 hρ3 => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (pos 0 S.φ x) (S.lam - pos 0 S.φ x) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos (lt_min hx0 (sub_pos.2 hx1))
  have hε1 : ε ≤ pos 0 S.φ x / 2 := by
    rw [hε]
    linarith [min_le_left (pos 0 S.φ x) (S.lam - pos 0 S.φ x)]
  have hε2 : ε ≤ (S.lam - pos 0 S.φ x) / 2 := by
    rw [hε]
    linarith [min_le_right (pos 0 S.φ x) (S.lam - pos 0 S.φ x)]
  filter_upwards [hK 1 ε one_pos hε0, hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / ρ)] with n h1 h2 h3 q hq γ hγ hs
  rw [div_le_iff₀ hρ] at h3
  obtain ⟨g1, g2, g3⟩ := mem_slab.1 hs
  obtain ⟨g4, g5⟩ := abs_le.1 g1
  have h4 : S.R n * ρ ≤ S.R n * 1 := mul_le_mul_of_nonneg_left hρ1 h2.le
  have h5 : h * (S.R n * ρ) ≤ 1 / 8 * (S.R n * ρ) := mul_le_mul_of_nonneg_right hh8 (by positivity)
  have h6 : S.R n * ρ ≤ S.R n * (pos 0 S.φ x / 2) := mul_le_mul_of_nonneg_left hρ2 h2.le
  have h7 : S.R n * ρ ≤ S.R n * ((S.lam - pos 0 S.φ x) / 2) := mul_le_mul_of_nonneg_left hρ3 h2.le
  have h8 : S.R n * ε ≤ S.R n * (pos 0 S.φ x / 2) := mul_le_mul_of_nonneg_left hε1 h2.le
  have h9 : S.R n * ε ≤ S.R n * ((S.lam - pos 0 S.φ x) / 2) := mul_le_mul_of_nonneg_left hε2 h2.le
  refine h1 q hq γ hγ ?_ ?_ ?_
  · rw [pos_shift (S.o n) x q (S.R n) S.φ]
    linarith
  · rw [pos_shift (S.o n) x q (S.R n) S.φ]
    linarith
  · rw [lvl_shift (S.o n) x q (S.R n) S.φ, hx]
    linarith
def PriceAt (b σ₀ C : ℝ) : Prop :=
  ∀ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
    ∀ (z₀ : R2d) (φ ℓ h σ m ζ θ : ℝ) (o : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
      slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
      (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
      Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
      (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
        p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
      b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8))
theorem rim_scale {b σ₀ C : ℝ} (hW : PriceAt b σ₀ C) (hx0 : 0 < pos 0 S.φ x) (hx1 : pos 0 S.φ x < S.lam) (hx : lvl 0 S.φ x = 0) (hR : Tendsto S.R atTop atTop)
    {dir d : ℕ → ℝ} (hfar : Tendsto (fun n => S.R n * tiltDist (dir n) (S.β n)) atTop atTop) (hd : Limit.Near S.R d dir)
    {h ρ σ M : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ h)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ2 : ρ ≤ pos 0 S.φ x / 2) (hρ3 : ρ ≤ (S.lam - pos 0 S.φ x) / 2)
    (hfit : Box.FitsSlab S.R S.A S.o σ (h ^ 2) d x S.φ (3 / 5) (-(3 * h)) (-(h / 2)) ρ)
    (hM : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      exIn (S.tri n) (slab (S.o n + S.R n • x) S.φ (S.R n * ρ / 2) (-(3 * h * (S.R n * ρ))) (h * (S.R n * ρ) / 8)) ≤ (M + η) * S.R n) :
    (b - 3 * |C| * h) * ρ ≤ M := by
  obtain ⟨K, hK⟩ := side_far hx0 hx1 hx hR
  refine mass_ge hR hh hρ hσ0 hσ2 fun η hη => ?_
  filter_upwards [hfit, hM η hη, hull_slab hx0 hx1 hx hR hh hh8 hρ hρ1, hK h ρ hh hh8 hρ hρ1 hρ2 hρ3, exists_zeta hR hfar hd K hη, hR.eventually_gt_atTop 0,
    hR.eventually_ge_atTop (100 / (h * ρ))] with n f1 g3 g4 g7 g9 g5 g6
  obtain ⟨o₁, f1⟩ := f1
  obtain ⟨ζ, hζ, hζ1, hζ2⟩ := g9
  rw [div_le_iff₀ (by positivity)] at g6
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = S.R n * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : S.R n * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : S.R n * (-(3 * h) * ρ) = -(3 * h * ℓ) := by rw [hℓ]; ring
  have r3 : S.R n * (-(h / 2) * ρ) = -(h * ℓ / 2) := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [← hℓ] at g3 g4 g7 ⊢
  exact ⟨1 / ζ, by positivity, hζ1, (hW (S.A n) (S.tri n) (isBareHoop_iff.2 ⟨_, _, (S.H n).hoop⟩) (S.H n).del (S.H n).adm (S.o n + S.R n • x) S.φ ℓ h σ (h ^ 2 * ℓ ^ 2) ζ (d n) o₁
    (by linarith) hh hh8 hhℓ hσ0 hσ1 (by positivity) hζ g4.1 g4.2 (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl)
    fun p hp γ hγ _ hs => hζ2 γ (g7 p hp γ hγ hs)).trans g3⟩
end Ro
end
end E99Hoop.Block
end

section -- E99Hoop.Box.BoxLimitMass
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Cl
theorem exists_test {S U : Set R2d} (hS : IsCompact S) (hU : IsOpen U) (h : S ⊆ U) : ∃ f : R2d → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
    (∀ x ∈ S, f x = 1) ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨k, hk, hSk, hkU⟩ := exists_compact_between hS hU h
  obtain ⟨f, h1, h0, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hS (isOpen_interior (s := k)).isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hSk)
  refine ⟨f, f.continuous, hc, (closure_minimal (fun x hx => ?_) hk.isClosed).trans hkU, fun x hx => h1 hx, fun x => h01 x⟩
  by_contra hcon
  exact hx (h0 fun hi => hcon (interior_subset hi))
theorem measure_le_of_test {μ : Measure R2d} [IsFiniteMeasure μ] {U : Set R2d} (hU : IsOpen U) {c : ℝ}
    (h : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ x, f x ∂μ ≤ c) : μ U ≤ ENNReal.ofReal c := by
  by_contra hcon
  obtain ⟨S, hSU, hS, hlt⟩ := hU.exists_lt_isCompact (not_le.1 hcon)
  obtain ⟨f, hf, hfc, hfU, hf1, hf01⟩ := exists_test hS hU hSU
  refine absurd hlt (not_lt.2 ?_)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h f hf hfc hfU hf01))
  rw [← MeasureTheory.integral_indicator_one hS.measurableSet]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hS.measurableSet) (hf.integrable_of_hasCompactSupport hfc) fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, hf1 x hx]
    rfl
  · rw [Set.indicator_of_notMem hx]
    exact (hf01 x).1
theorem exWith_le {𝒯 : Finset (Finset R2d)} {U V : Set R2d} {g : Finset R2d → ℝ} (hg : ∀ T, 0 ≤ g T ∧ g T ≤ 1)
    (hV : ∀ T ∈ 𝒯, centroid T ∈ U → g T ≠ 0 → centroid T ∈ V) (hex : ∀ T ∈ 𝒯, centroid T ∈ V → 0 ≤ exF T) : exWith 𝒯 U g ≤ exIn 𝒯 V := by
  classical
  rw [exWith, exIn, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases h1 : centroid T ∈ U
  · by_cases h2 : g T = 0
    · rw [if_pos h1, h2, mul_zero]
      split_ifs with h3
      · exact hex T hT h3
      · exact le_rfl
    · have h3 := hV T hT h1 h2
      rw [if_pos h1, if_pos h3]
      exact mul_le_of_le_one_right (hex T hT h3) (hg T).2
  · rw [if_neg h1]
    split_ifs with h3
    · exact hex T hT h3
    · exact le_rfl
namespace Pre
variable {κ b M η η₂ Hb : ℝ} {Y : ℕ → Finset R2d} {tri : ℕ → Finset (Finset R2d)} {a : ℕ → R2d} {ℓ H x : ℕ → ℝ} {μ : Measure R2d}
theorem mass [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hM : 0 ≤ M) : μ.real Set.univ ≤ M := by
  refine ENNReal.toReal_le_of_le_ofReal hM (measure_le_of_test isOpen_univ fun f hf hfc _ hf01 => ?_)
  refine le_of_tendsto' (h.weakBox f hf hfc) fun n => ?_
  rw [inv_mul_le_iff₀ (h.boxes.pos n), mul_comm]
  exact (exWith_le (fun T => hf01 _) (fun T _ h1 _ => h1) fun T hT h1 => (h.boxes.adm hT h1).exF_nonneg).trans (h.boxes.ex n)
theorem mass_band [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) {y₁ y₂ c : ℝ} (hc : 0 ≤ c) {α β : ℕ → ℝ}
    (hα : Tendsto (fun n => α n / ℓ n) atTop (𝓝 y₁)) (hβ : Tendsto (fun n => β n / ℓ n) atTop (𝓝 y₂)) (hα0 : ∀ n, 0 ≤ α n) (hβH : ∀ n, β n ≤ H n)
    (hex : ∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) (α n) (β n)) ≤ c * ℓ n) : μ.real (band y₁ y₂) ≤ c := by
  refine ENNReal.toReal_le_of_le_ofReal hc (measure_le_of_test (isOpen_band _ _) fun f hf hfc hfU hf01 => ?_)
  refine le_of_tendsto (h.weakBox f hf hfc) ?_
  filter_upwards [compact_band hfc hfU hα hβ] with n hn
  rw [inv_mul_le_iff₀ (h.boxes.pos n), mul_comm]
  refine (exWith_le (fun T => hf01 _) (fun T _ _ h2 => ?_) fun T hT h1 => ?_).trans (hex n)
  · exact (mem_boxPart (h.boxes.pos n)).2 (hn (subset_tsupport f h2))
  · exact (h.boxes.adm hT ⟨h1.1, h1.2.1, (hα0 n).trans h1.2.2.1, h1.2.2.2.trans_le (hβH n)⟩).exF_nonneg
theorem tendsto_top (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Tendsto (fun n => (H n - κ * ℓ n) / ℓ n) atTop (𝓝 (Hb - κ)) :=
  (h.height.sub_const κ).congr fun n => by rw [sub_div, mul_div_cancel_right₀ _ (h.boxes.pos n).ne']
theorem tendsto_low (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Tendsto (fun n => κ * ℓ n / ℓ n) atTop (𝓝 κ) :=
  tendsto_const_nhds.congr fun n => by rw [mul_div_cancel_right₀ _ (h.boxes.pos n).ne']
theorem kappa_le (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (n : ℕ) : κ * ℓ n ≤ H n := by
  have h1 := (h.boxes.good n).low
  have h2 := mul_pos hκ (h.boxes.pos n)
  linarith
theorem massP [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (hb : 0 < b) : μ.real (band (Hb - κ) Hb) ≤ κ * b / 16 :=
  h.mass_band (by positivity) h.tendsto_top h.height (fun n => sub_nonneg.2 (h.kappa_le hκ n)) (fun _ => le_rfl) fun n => (h.boxes.good n).exTop
theorem massL [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (hb : 0 < b) : μ.real (band 0 κ) ≤ κ * b / 16 :=
  h.mass_band (α := fun _ => 0) (by positivity) (by simp only [zero_div]; exact tendsto_const_nhds) h.tendsto_low (fun _ => le_rfl) (h.kappa_le hκ)
    fun n => (h.boxes.good n).exBot
theorem supp [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : μ {z | ¬ (0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ Hb)} = 0 := by
  have hcl : IsClosed {z : R2d | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ Hb} :=
    (isClosed_le continuous_const (continuous_coord 0)).inter ((isClosed_le (continuous_coord 0) continuous_const).inter
      ((isClosed_le continuous_const (continuous_coord 1)).inter (isClosed_le (continuous_coord 1) continuous_const)))
  have hcl' : IsClosed {z : R2d | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1} :=
    (isClosed_le continuous_const (continuous_coord 0)).inter ((isClosed_le (continuous_coord 0) continuous_const).inter
      (isClosed_le continuous_const (continuous_coord 1)))
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  refine measure_le_of_test hcl.isOpen_compl fun f hf hfc hfU _ => ?_
  refine le_of_tendsto (h.weakBox f hf hfc) ?_
  have h1 := compact_gap (IsCompact.inter_right hfc hcl') (continuous_coord 1) (c := Hb)
    (fun w hw => lt_of_not_ge fun hcon => hfU hw.1 ⟨hw.2.1, hw.2.2.1, hw.2.2.2, hcon⟩) h.height
  filter_upwards [h1] with n hn
  refine le_of_eq (mul_eq_zero_of_right _ ?_)
  classical
  rw [exWith]
  refine Finset.sum_eq_zero fun T hT => ?_
  have h2 := (mem_boxPart (h.boxes.pos n)).1 (Finset.mem_filter.1 hT).2
  rw [zero_div] at h2
  by_cases h3 : f ((ℓ n)⁻¹ • (centroid T - a n)) = 0
  · rw [h3, mul_zero]
  · exact absurd (hn _ ⟨subset_tsupport f h3, h2.1, h2.2.1.le, h2.2.2.1⟩) (not_lt.2 h2.2.2.2.le)
end Pre
end Cl
end
end E99Hoop.Box
end

section -- E99Hoop.Block.Supply
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Su
open Box Box.Mo
def move (z₀ : R2d) (δ : ℝ) : R2d ≃ᵃⁱ[ℝ] R2d := (shift (-z₀)).trans (Mo.turn δ)
theorem image_move (z₀ : R2d) (δ : ℝ) (U : Set R2d) : move z₀ δ '' U = Mo.turn δ '' (shift (-z₀) '' U) := by
  rw [move, AffineIsometryEquiv.coe_trans, Set.image_comp]
theorem move_slab (z₀ : R2d) (δ φ l a c : ℝ) : move z₀ δ '' slab z₀ φ l a c = slab 0 (φ + δ) l a c := by
  have h : rot δ 0 = 0 := by simp [rot]
  rw [image_move, shift_slab, turn_slab, neg_add_cancel, h]
theorem move_lattice (z₀ : R2d) (δ θ : ℝ) (o : R2d) : move z₀ δ '' unitLattice θ o = unitLattice (θ + δ) (rot δ (-z₀ + o)) := by
  rw [image_move, shift_lattice, turn_lattice]
theorem isWindow_move {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (hs : Sep (Y : Set R2d)) (hd : IsDelaunay Y 𝒯) {z₀ : R2d} {γ δ ℓ h η τ θ θ' : ℝ} {o o' : R2d}
    (hcl : CleanOn 𝒯 (slab z₀ γ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10))) (h1 : tiltDist (θ + δ) 0 ≤ η / ℓ)
    (h2 : Fits (unitLattice θ o) Y (slab z₀ γ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) η (η * h * ℓ ^ 2)) (h3 : tiltDist (θ' + δ) τ ≤ η / ℓ)
    (h4 : Fits (unitLattice θ' o') Y (slab z₀ γ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) η (η * h * ℓ ^ 2)) :
    IsWindow (mv (move z₀ δ) Y) (mvT (move z₀ δ) 𝒯) (γ + δ) ℓ h η τ where
  sep := sep_mv hs
  del := isDelaunay_mv hd
  clean := by
    rw [← move_slab z₀]
    exact cleanOn_mv hcl
  up := by
    refine ⟨_, rot δ (-z₀ + o), h1, ?_⟩
    rw [← move_slab z₀, ← move_lattice z₀ δ θ o]
    exact fits_mv h2
  low := by
    refine ⟨_, rot δ (-z₀ + o'), h3, ?_⟩
    rw [← move_slab z₀, ← move_lattice z₀ δ θ' o']
    exact fits_mv h4
theorem windowEx_move {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (hd : IsDelaunay Y 𝒯) (z₀ : R2d) (γ δ ℓ h : ℝ) :
    windowEx (mvT (move z₀ δ) 𝒯) (γ + δ) ℓ h = exIn 𝒯 (slab z₀ γ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ)) := by
  rw [windowEx, ← move_slab z₀, exIn_mv hd]
theorem tilt_move (a b β : ℝ) : tiltDist (a + -(β + π)) b = tiltDist a (b + β) := by
  rw [← tiltDist_add_int _ b 3, ← tiltDist_add_right a (b + β) (-β)]
  congr 1 <;> (push_cast; ring)
theorem dist_e_sub (a x y : ℝ) : dist (e (a - x)) (e (a - y)) = dist (e x) (e y) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_e_e, inner_e_e, norm_e, norm_e, norm_e, norm_e,
    show a - x - (a - y) = -(x - y) by ring, Real.cos_neg]
theorem tilt_le {R ρ η C a b d : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (h1 : R * ρ * tiltDist d a ≤ η / 2) (h2 : R * tiltDist a b ≤ C) (hC : ρ * (|C| + 1) ≤ η / 2) :
    tiltDist d b ≤ η / (R * ρ) := by
  rw [le_div_iff₀ (mul_pos hR hρ)]
  have h3 := mul_le_mul_of_nonneg_left (tiltDist_triangle d a b) (mul_pos hR hρ).le
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self C)) hρ.le
  have h5 : R * ρ * (tiltDist d a + tiltDist a b) = R * ρ * tiltDist d a + ρ * (R * tiltDist a b) := by ring
  linarith
theorem flat_mass {m : Measure R2d} {x c : R2d} (h : Dens.FlatAt m x c) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), m.real (Metric.closedBall x (k * ρ)) ≤ (1 / ‖c‖ + ε) * (2 * k * ρ) := by
  filter_upwards [(h.dens.comp (Price.tendsto_mul_nhdsGT (k := k) hk)).eventually_lt_const (lt_add_of_pos_right (1 / ‖c‖) hε), self_mem_nhdsWithin] with ρ h1 hρ
  have hρ : 0 < ρ := hρ
  rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h1
  linarith
end Su
open Su Box Box.Mo
theorem pairSupply_of (h : Box.SideFits) : PairSupply := by
  intro S ι θ B Z j x c γ hι hj hx hpj hc hν hflat hfp hfj hη hh hh8 hB hU hH ht ε hε
  have hlim := B.lim
  obtain ⟨C₁, hC₁⟩ := hj
  obtain ⟨C₂, hC₂⟩ := B.near
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hlim.isOpen x hx
  have hk : 0 < 1 / 2 + 4 * Z.h := by linarith
  have small : ∀ u v : ℝ, 0 < u → 0 < v → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * u ≤ v := fun u v hu hv =>
    nhdsWithin_le_nhds ((eventually_lt_nhds (show (0 : ℝ) < v / u by positivity)).mono fun ρ h1 => ((lt_div_iff₀ hu).1 h1).le)
  have E1 := h hlim B.K j x c γ hx hc hν hflat hfj (3 / 5) Z.h (4 * Z.h) Z.η (Z.η * Z.h) (Z.η / 2) (by norm_num) hh (by linarith) hη (by positivity) (by positivity)
  have E2 := sideFits_below h hlim B.K B.p hx hc hν hflat hfp (l := 3 / 5) (a := Z.h) (c' := 4 * Z.h) (σ := Z.η) (ε := Z.η * Z.h) (η := Z.η / 2) (by norm_num) hh
    (by linarith) hη (by positivity) (by positivity)
  obtain ⟨ρ, ⟨d, hd, hfit⟩, ⟨d', hd', hfit'⟩, hmass, s1, s2, s3, s4, hρ⟩ := (E1.and (E2.and ((flat_mass hflat hk (show 0 < ε / 4 by positivity)).and
    ((small (1 + Z.B) Z.η (by linarith) hη).and ((small (|C₁| + 1) (Z.η / 2) (by positivity) (by positivity)).and
      ((small (|C₂| + 1) (Z.η / 2) (by positivity) (by positivity)).and ((small 4 r₀ (by norm_num) hr₀).and self_mem_nhdsWithin))))))).exists
  have hρ : 0 < ρ := hρ
  have hG : Metric.closedBall x (2 * ρ) ⊆ S.G ι := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hhρ : Z.h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hG' : Metric.closedBall x ((1 / 2 + 4 * Z.h) * ρ) ⊆ S.G ι := (Metric.closedBall_subset_closedBall (by linarith)).trans hG
  have hex := hlim.exIn_lt (y := x) (s := (1 / 2 + 4 * Z.h) * ρ) (η := ε / 2 * ρ) (by positivity) (by positivity) hG'
    (U := fun n => slab (S.o n + S.R n • x) γ (S.R n * ρ / 2) (-(4 * Z.h * (S.R n * ρ))) (4 * Z.h * (S.R n * ρ)))
    (Eventually.of_forall fun n z hz => Price.mem_ball_of_slab hz (k := 4 * Z.h * (S.R n * ρ)) le_rfl le_rfl (le_of_eq (by ring)))
  refine Filter.Eventually.filter_mono hU ?_
  filter_upwards [hd, hd', hfit, hfit', hC₁, hC₂, hex, hlim.clean x (2 * ρ) (by positivity) hG, hlim.top.eventually_gt_atTop 0,
    hlim.top.eventually_ge_atTop (100 / ρ), hlim.top.eventually_ge_atTop (Z.L / Z.h / ρ), Metric.tendsto_nhds.1 S.dir ε hε]
    with n h1 h2 ⟨oL, h3⟩ ⟨oL', h4⟩ h5 h6 h7 h8 hR h9 h10 h11
  rw [div_le_iff₀ hρ] at h9 h10
  rw [div_le_iff₀ hh] at h10
  have hℓ : 0 < S.R n * ρ := mul_pos hR hρ
  have hhℓ : Z.h * (S.R n * ρ) ≤ 1 / 8 * (S.R n * ρ) := mul_le_mul_of_nonneg_right hh8 hℓ.le
  have hT : tiltDist (θ n) (Z.t n + S.β n) = 0 := by
    rw [← ht n, tiltDist_comm (Z.t n), ← tiltDist_add_right (θ n - S.β n) (Z.t n) (S.β n), sub_add_cancel]
  refine ⟨γ + -(S.β n + π), ?_, mv (move (S.o n + S.R n • x) (-(S.β n + π))) (S.A n), mvT (move (S.o n + S.R n • x) (-(S.β n + π))) (S.tri n), S.R n * ρ,
    by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [show γ + -(S.β n + π) + π / 2 = γ + π / 2 - (S.β n + π) by ring, show γ - S.φ + π / 2 = γ + π / 2 - S.φ by ring, dist_e_sub]
    exact h11.le
  · rw [hH n]
    calc S.R n * ρ * (1 + Z.B) = S.R n * (ρ * (1 + Z.B)) := by ring
      _ ≤ S.R n * Z.η := mul_le_mul_of_nonneg_left s1 hR.le
      _ = Z.η * S.R n := mul_comm _ _
  · refine isWindow_move (hlim.sep n) (hlim.del n) (θ := d n) (θ' := d' n) (o := oL) (o' := oL') ?_ ?_ ?_ ?_ ?_
    · refine h8.hp_mono fun z hz => Price.mem_ball_of_slab hz (k := 4 * Z.h * (S.R n * ρ) + 10) (by linarith) le_rfl ?_
      linarith
    · rw [tilt_move, zero_add]
      exact tilt_le hR hρ h1 h5 s2
    · exact h3.mono (Price.slab_mono (by linarith) (le_of_eq (by ring)) (le_of_eq (by ring))) le_rfl le_rfl
    · rw [tilt_move]
      have h12 := tiltDist_triangle (d' n) (θ n) (Z.t n + S.β n)
      rw [hT, add_zero] at h12
      exact h12.trans (tilt_le hR hρ h2 h6 s3)
    · exact h4.mono (Price.slab_mono (by linarith) (le_of_eq (by ring)) (le_of_eq (by ring))) le_rfl le_rfl
  · rw [windowEx_move (hlim.del n)]
    refine h7.le.trans ?_
    have h13 : (B.μ.restrict (S.G ι)).real (Metric.closedBall x ((1 / 2 + 4 * Z.h) * ρ)) + ε / 2 * ρ ≤ ((1 + 8 * Z.h) / ‖c‖ + ε) * ρ := by
      have h14 : (1 / ‖c‖ + ε / 4) * (2 * (1 / 2 + 4 * Z.h) * ρ) = (1 + 8 * Z.h) / ‖c‖ * ρ + ε / 4 * ρ + 2 * ε * (Z.h * ρ) := by ring
      have h15 := mul_le_mul_of_nonneg_left hhρ (show 0 ≤ 2 * ε by positivity)
      rw [h14] at hmass
      linarith
    calc _ ≤ ((1 + 8 * Z.h) / ‖c‖ + ε) * ρ * S.R n := mul_le_mul_of_nonneg_right h13 hR.le
      _ = _ := by ring
theorem pairSupply : PairSupply := pairSupply_of Box.sideFits
end
end E99Hoop.Block
end

section -- E99Hoop.Box.PairFloor
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
open Price
namespace Co
theorem slab_subset_disk {R : ℝ} {o x : R2d} {φ l a c k s : ℝ} (ha : -k ≤ a) (hc : c ≤ k) (hs : l + k ≤ R * s) : slab (o + R • x) φ l a c ⊆ disk R o x s :=
  fun _ hz => mem_ball_of_slab hz ha hc hs
theorem near_of_scaled {R : ℕ → ℝ} {d d' : ℕ → ℝ} {ρ η : ℝ} (hρ : 0 < ρ) (h : ∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (d' n) ≤ η) : Limit.Near R d d' := by
  refine ⟨η / ρ, h.mono fun n hn => ?_⟩
  rw [le_div_iff₀ hρ]
  linarith
theorem pair_scale (hside : SideFits) {b σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hW : ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
      ∀ (z₀ : R2d) (φ ℓ h σ m θ θ' : ℝ) (o o' : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
        CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ) - 10) (5 * h * ℓ + 10)) →
        Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (5 * h * ℓ)) σ m →
        Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ)) (-(h * ℓ))) σ m →
        b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * h * ℓ)) (5 * h * ℓ)))
    {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (hD : Lim G R Y o tri μ) (K : Classes G R Y o μ) {x c : R2d} (hx : x ∈ G) {i j : K.ι} (hij : i ≠ j) (hc : c ≠ 0)
    (hflat : Dens.FlatAt μ x c) (hi : Dens.FillsHalf (K.E i) x (-c)) (hj : Dens.FillsHalf (K.E j) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - 3 * |C| * h) * ρ ≤ μ.real (Metric.closedBall x ((1 / 2 + 5 * h) * ρ)) := by
  have hR := hD.top
  set σ := min σ₀ h with hσ
  have hσ0 : 0 < σ := lt_min hσ₀ hh
  have s1 := hside hD K j x c φ hx hc hν hflat hj (3 / 5) h (5 * h) σ (h ^ 2) 1 (by norm_num) hh (by linarith) hσ0 (by positivity) one_pos
  have s2 := sideFits_below hside hD K i hx hc hν hflat hi (l := 3 / 5) (a := h) (c' := 5 * h) (σ := σ) (ε := h ^ 2) (η := 1) (by norm_num) hh (by linarith) hσ0
    (by positivity) one_pos
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.1 hD.isOpen x hx
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < s / 2 := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [s1, s2, s3, self_mem_nhdsWithin] with ρ s1 s2 s3 hρ
  have hρ : 0 < ρ := hρ
  have hball : Metric.closedBall x (2 * ρ) ⊆ G := (Metric.closedBall_subset_ball (by linarith)).trans hsG
  obtain ⟨d₁, n1, f1⟩ := s1
  obtain ⟨d₂, n2, f2⟩ := s2
  have hfar := far_of_near hR (near_of_scaled hρ n1) (near_of_scaled hρ n2) (K.far j i hij.symm)
  refine mass_ge hR hh hρ hσ0.le (min_le_right _ _) fun η hη => ?_
  have hsub : Metric.closedBall x ((1 / 2 + 5 * h) * ρ) ⊆ G :=
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hρ.le)).trans hball
  have hex := hD.exIn_lt (y := x) (s := (1 / 2 + 5 * h) * ρ) (by positivity) hη hsub
    (U := fun n => slab (o n + R n • x) φ (R n * ρ / 2) (-(5 * h * (R n * ρ))) (5 * h * (R n * ρ)))
    (Eventually.of_forall fun n => slab_subset_disk le_rfl le_rfl (le_of_eq (by ring)))
  filter_upwards [f1, f2, hfar.eventually_ge_atTop (1 / η), hfar.eventually_gt_atTop 0, hex, hD.clean x (2 * ρ) (by positivity) hball,
    hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / (h * ρ))] with n f1 f2 g1 g2 g3 g4 g5 g6
  obtain ⟨o₁, f1⟩ := f1
  obtain ⟨o₂, f2⟩ := f2
  have hω : 0 < tiltDist (d₁ n) (d₂ n) := pos_of_mul_pos_right g2 g5.le
  rw [div_le_iff₀ (by positivity)] at g6
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = R n * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : R n * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : R n * (h * ρ) = h * ℓ := by rw [hℓ]; ring
  have r3 : R n * (5 * h * ρ) = 5 * h * ℓ := by rw [hℓ]; ring
  have r4 : R n * (-(5 * h) * ρ) = -(5 * h * ℓ) := by rw [hℓ]; ring
  have r5 : R n * (-h * ρ) = -(h * ℓ) := by rw [hℓ]; ring
  have r6 : R n * (2 * ρ) = 2 * ℓ := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [r1, r4, r5, ← hℓ] at f2
  rw [← hℓ] at g3 ⊢
  refine ⟨1 / tiltDist (d₁ n) (d₂ n), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hη] at g1
    rw [div_le_iff₀ hω]
    linarith
  · refine (hW (Y n) (tri n) (hD.sep n) (hD.del n) (o n + R n • x) φ ℓ h σ (h ^ 2 * ℓ ^ 2) (d₁ n) (d₂ n) o₁ o₂ (by linarith) hh hh8 hhℓ
      hσ0.le (min_le_left _ _) (by positivity) hω (cleanOn_mono g4 (slab_subset_disk (k := 5 * h * ℓ + 10) (by linarith) le_rfl (by rw [r6]; linarith)))
      (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl) (f2.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl)).trans g3.le
end Co
theorem pairFloor_of (hside : SideFits) {b : ℝ} (hwin : WindowPrice b) : PairFloor b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := hwin
  intro G R Y o tri μ _ hD K i j x c hx hij hc hflat hi hj
  have hc0 := norm_pos_iff.2 hc
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  have hν : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
  have h1 := density_ge (by norm_num) hflat.dens fun h hh hh8 => Co.pair_scale hside hσ₀ hW hD K hx hij hc hflat hi hj hν hh hh8
  rwa [le_div_iff₀ hc0] at h1
theorem pairFloor {b : ℝ} (_hb : 0 < b) (hw : ExistsWave b) : PairFloor b := pairFloor_of sideFits (windowPrice hw)
end
end E99Hoop.Box
end

section -- E99Hoop.Exchange.Free
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop
noncomputable section
namespace Exchange
theorem err_small (C₁ C₂ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℝ in atTop, C₁ * (D / √√D) + C₂ ≤ ε * (D / 2) := by
  have h1 : Tendsto (fun D : ℝ => √√D) atTop atTop := Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  filter_upwards [h1.eventually_ge_atTop (4 * |C₁| / ε + 1), eventually_ge_atTop (4 * |C₂| / ε), eventually_gt_atTop 0] with D h2 h3 h4
  have h5 : 0 < √√D := lt_of_lt_of_le (by positivity) h2
  have h6 : |C₁| * (D / √√D) ≤ ε * D / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ h5]
    have h7 : 4 * |C₁| / ε ≤ √√D := by linarith
    rw [div_le_iff₀ hε] at h7
    nlinarith
  have h8 : |C₂| ≤ ε * D / 4 := by
    rw [div_le_iff₀ hε] at h3
    linarith
  have h9 : C₁ * (D / √√D) ≤ |C₁| * (D / √√D) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  linarith [le_abs_self C₂]
theorem w_bound (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
  obtain ⟨h1, h2⟩ := wallBasics_holds.2 x
  refine ⟨h1, h2.trans ?_⟩
  have : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith
theorem intervalIntegrable_w (f : ℝ → ℝ) (hf : Measurable f) (a b : ℝ) : IntervalIntegrable (fun x => w (f x)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ((wallBasics_holds.1.comp hf).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  change ‖w (f x)‖ ≤ ‖(1 : ℝ)‖
  rw [Real.norm_of_nonneg (w_bound _).1, norm_one]
  exact (w_bound _).2
theorem w_two_pi : Function.Periodic w (2 * π) := by
  intro x
  have := w_add_int x 6
  rwa [show x + ((6 : ℤ) : ℝ) * (π / 3) = x + 2 * π by push_cast; ring] at this
theorem round_integral (θ a : ℝ) : ∫ x in Set.Ioc a (a + 2 * π), w (θ - (x + π)) = ∫ x in turn, w x := by
  have hpi := Real.pi_pos
  rw [turn, ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : (fun x => w (θ - (x + π))) = fun x => w ((θ - π) - x) := by
    funext x
    congr 1
    ring
  rw [h1, intervalIntegral.integral_comp_sub_left (fun x => w x)]
  have h2 := w_two_pi.intervalIntegral_add_eq (θ - π - (a + 2 * π)) 0
  rw [zero_add] at h2
  rw [← h2]
  congr 1
  ring
theorem sum_cells (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) (a : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∑ q ∈ Finset.range Q, ∫ x in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), f x = ∫ x in Set.Ioc a (a + 2 * π), f x := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 < 2 * π / Q := by positivity
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := fun q : ℕ => a + q * (2 * π / Q)) (n := Q) fun q _ => hf _ _
  have h2 : a + (Q : ℝ) * (2 * π / Q) = a + 2 * π := by field_simp
  simp only [Nat.cast_zero, zero_mul, add_zero, h2] at h1
  rw [← intervalIntegral.integral_of_le (by linarith), ← h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← intervalIntegral.integral_of_le (by nlinarith)]
  push_cast
  rfl
theorem exists_blocks {N : ℕ} {B η : ℝ} (hN : 4 ≤ N) (hB : 0 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1 / 8) : ∃ β > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (o : R2d), Hoop A k v → RoundAt A o → D₀ ≤ Metric.diam (A : Set R2d) →
      ∃ α φ : ℤ → ℝ, IsAngles k v α ∧ IsPolar A v α o φ ∧ 0 ≤ α 0 ∧ α 0 ≤ 2 * π ∧ Blocks A v α N B η β := by
  obtain ⟨β, hβ, D₀, hD₀, H⟩ := blockGeometry N B η hN hB hη hη1
  refine ⟨β, hβ, D₀, hD₀, fun A k v o h ho hD => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ := h.exists_angles
  obtain ⟨φ, hφ⟩ := ho.exists_polar h hα (hD₀.trans hD)
  set m := -⌊α 0 / (2 * π)⌋ with hm
  have e1 : α 0 / (2 * π) * (2 * π) = α 0 := div_mul_cancel₀ _ (by positivity)
  have e2 := mul_le_mul_of_nonneg_right (Int.floor_le (α 0 / (2 * π))) (show 0 ≤ 2 * π by positivity)
  have e3 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (α 0 / (2 * π))) (show 0 < 2 * π by positivity)
  obtain ⟨h1, h2, h3, h4⟩ := H A k v _ o _ h (hα.shift m) ho (hφ.shift m) hD
  refine ⟨_, _, hα.shift m, hφ.shift m, ?_, ?_, ⟨h1, h2, h3, h4⟩⟩
  · rw [hm]
    push_cast
    linarith
  · rw [hm]
    push_cast
    linarith
end Exchange
open Exchange
theorem exchangeFree_holds : ExchangeFree := by
  intro A hA 𝒯 h𝒯 ε hε
  have hpi := Real.pi_pos
  set ε₁ := ε / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨N, B, ρ, hN, hB, hρ, H⟩ := tiltRates4 0 ε₁ hε₁0
  set η := min ε₁ (1 / 4) / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 8 := by
    have := min_le_right ε₁ (1 / 4)
    linarith
  obtain ⟨β, hβ, D₀, hD₀, hgeo⟩ := exists_blocks hN hB hη0 hη1
  obtain ⟨Q, hQ1⟩ := exists_nat_gt (2 * π / ρ)
  have hQ' : (0 : ℝ) < Q := lt_trans (by positivity) hQ1
  have hQ : 0 < Q := by exact_mod_cast hQ'
  have hQρ : 2 * π / Q ≤ ρ := by
    rw [div_lt_iff₀ hρ] at hQ1
    rw [div_le_iff₀ hQ']
    linarith
  obtain ⟨P, hP⟩ := exists_tile 0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  filter_upwards [hA.diam.eventually_ge_atTop D₀,
    hA.diam.eventually (err_small (90 * Q) (9 * Q * N + 5 * (N + 8) ^ 2 * (2 * π / β + 1) + 1) (show 0 < ε / 2 by positivity))] with n hn herr
  obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
  obtain ⟨o, ho⟩ := h.exists_roundAt_opt (hA.opt n).1 (hD₀.trans hn)
  obtain ⟨α, φ, hα, hφ, ha0, ha1, hBl⟩ := hgeo _ k v o h ho hn
  obtain ⟨c, g, hc, hc9, hw, hsum⟩ := H (α 0) ha0 ha1 Q hQ hQρ
  have hb := rim_bound h (hA.opt n).1 (h𝒯 n) hα hφ (hD₀.trans hn) hP 0 hN hB hη0 hη1 hβ hBl hQ hc hc9
    (fun q hq hg x h1 h2 o' P' hP' => by
      obtain ⟨V, h3, h4, h5⟩ := hw q hq hg x h1 h2 0 (by simpa using hρ.le) o' P' hP'
      exact ⟨V, ⟨h3, h4⟩, h5⟩)
    (U := Finset.range Q) (M := ∅) (In := ∅) (fun j hj => Or.inr (Or.inl (Finset.mem_range.2 (cellOf_spec hα hQ hj).1)))
    (K := ∅) (by simp [Sep]) (by simp) (by simp) (Kb := ∅) (by simp) (by simp) (by simp)
  have hs := hsum _ subset_rfl
  rw [sum_cells _ (intervalIntegrable_w _ (by fun_prop)) _ hQ, round_integral, ← Finset.mul_sum] at hs
  have hsc : ∑ q ∈ Finset.range Q, c q ≤ 9 * Q := by
    refine (Finset.sum_le_sum fun q _ => (hc q).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsc0 : 0 ≤ ∑ q ∈ Finset.range Q, c q := Finset.sum_nonneg fun q _ => (hc q).1
  simp only [measureReal_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero] at hb
  set D := Metric.diam (A n : Set R2d) with hD
  have hD4 : 400 ≤ D := hD₀.trans hn
  set I := ∫ x in turn, w x with hI
  set s := ∑ q ∈ Finset.range Q, c q with hs'
  set y := D / √√D with hy
  have hy0 : 0 ≤ y := by positivity
  have e1 : N * perCell D N Q * s = D / 2 * (2 * π / Q * s) + (10 * y + N) * s := by
    have e0 : N * perCell D N Q = D / 2 * (2 * π / Q) + 10 * y + N := by
      rw [perCell, ← hy, mul_add, mul_div_cancel₀ _ hN0.ne', mul_one]
    rw [e0]
    ring
  have e2 : D / 2 * (2 * π / Q * s) ≤ D / 2 * (I + 4 * ε₁) := mul_le_mul_of_nonneg_left hs (by linarith)
  have e3 : (10 * y + N) * s ≤ (10 * y + N) * (9 * Q) := mul_le_mul_of_nonneg_left hsc (by positivity)
  rw [e1] at hb
  rw [radius, ← hD]
  have e4 : D / 2 * (I + 4 * ε₁) = (I + ε / 2) * (D / 2) := by rw [hε₁]; ring
  have e5 : (I + ε) * (D / 2) = (I + ε / 2) * (D / 2) + ε / 2 * (D / 2) := by ring
  rw [e5]
  linarith
end
end E99Hoop
end

section -- E99Hoop.Corner.Rebuild
open scoped EuclideanGeometry
open scoped Classical
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace Rebuild
open Corner.Count Rows
theorem block_sum {p B K : ℕ} {r : ℕ → ℕ} (hr : ∀ i, r i ≤ K) (hB : 6 ≤ B) {T Top : Finset ℕ} {c : ℕ → ℕ} {g : ℝ}
    (hT : T ⊆ Finset.range (p / B)) (hconst : ∀ t ∈ T, ∀ j < B, r (t * B + j) = r (t * B))
    (hc : ∀ t ∈ T, (r (t * B) : ℝ) * ((B : ℝ) - 6) + (if t ∈ Top then g else 0) ≤ c t) :
    ((∑ i ∈ Finset.range p, r i : ℕ) : ℝ) + g * (T ∩ Top).card ≤
      ((∑ t ∈ T, c t : ℕ) : ℝ) + 6 * K * (p / B : ℕ) + ((Finset.range (p / B) \ T).card * (B * K) : ℝ) + B * K := by
  have h1 : ∑ i ∈ Finset.range p, r i ≤ ∑ t ∈ Finset.range (p / B), ∑ j ∈ Finset.range B, r (t * B + j) + B * K := by
    conv_lhs => rw [← Nat.div_add_mod' p B, Finset.sum_range_add, sum_blocks]
    refine Nat.add_le_add_left ?_ _
    calc ∑ x ∈ Finset.range (p % B), r (p / B * B + x) ≤ ∑ _x ∈ Finset.range (p % B), K := Finset.sum_le_sum fun x _ => hr _
      _ = p % B * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ B * K := Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega)).le
  have h2 : ∑ t ∈ Finset.range (p / B), ∑ j ∈ Finset.range B, r (t * B + j) =
      ∑ t ∈ Finset.range (p / B) \ T, ∑ j ∈ Finset.range B, r (t * B + j) + ∑ t ∈ T, ∑ j ∈ Finset.range B, r (t * B + j) :=
    (Finset.sum_sdiff hT).symm
  have h3 : ∑ t ∈ Finset.range (p / B) \ T, ∑ j ∈ Finset.range B, r (t * B + j) ≤ (Finset.range (p / B) \ T).card * (B * K) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t _ => ?_
    calc ∑ j ∈ Finset.range B, r (t * B + j) ≤ ∑ _j ∈ Finset.range B, K := Finset.sum_le_sum fun x _ => hr _
      _ = B * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h4 : ∑ t ∈ T, ∑ j ∈ Finset.range B, r (t * B + j) = ∑ t ∈ T, B * r (t * B) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_congr rfl (fun j hj => hconst t ht j (Finset.mem_range.1 hj)), Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h5 : ((∑ i ∈ Finset.range p, r i : ℕ) : ℝ) ≤ ((Finset.range (p / B) \ T).card * (B * K) : ℝ) + ∑ t ∈ T, (B : ℝ) * r (t * B) + B * K := by
    have h6 : ∑ i ∈ Finset.range p, r i ≤ (Finset.range (p / B) \ T).card * (B * K) + ∑ t ∈ T, B * r (t * B) + B * K := by omega
    exact_mod_cast h6
  have h7 : ∑ t ∈ T, (B : ℝ) * r (t * B) + g * (T ∩ Top).card ≤ ((∑ t ∈ T, c t : ℕ) : ℝ) + 6 * K * (p / B : ℕ) := by
    have e1 : g * (T ∩ Top).card = ∑ t ∈ T, (if t ∈ Top then g else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, mul_comm]
    have e2 : ∑ t ∈ T, (6 : ℝ) * K ≤ 6 * K * (p / B : ℕ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h8 : T.card ≤ p / B := (Finset.card_le_card hT).trans (Finset.card_range _).le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h8) (by positivity)
    refine le_trans ?_ (add_le_add_right e2 _)
    rw [e1, ← Finset.sum_add_distrib]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have h8 := hc t ht
    have h9 : (r (t * B) : ℝ) ≤ K := by exact_mod_cast hr (t * B)
    linarith
  linarith
theorem final_numbers {K B z g₀ ω η R b t N : ℝ} (hK : 1 ≤ K) (hB : 12 ≤ B) (hz : 0 ≤ z) (hg0 : 0 < g₀) (hg1 : g₀ ≤ 1) (hω : 0 < ω) (hR : 0 < R)
    (hB1 : 1344 * K ≤ g₀ * ω * B) (hη0 : 0 ≤ η) (hη : 128 * (z + 1) * B * (K + 1) * η ≤ g₀ * ω)
    (hR1 : 32 * ((K + z) * (B * (K + 1)) + B * K + K + g₀ * B) ≤ g₀ * ω * R) (hR2 : 4 * B ≤ ω * R)
    (hb0 : 0 ≤ b) (hb : b ≤ K + z * (4 * η * R + 1)) (ht : ω * R / (4 * B) - 1 ≤ t) (hN : N * B ≤ 7 * R) :
    6 * K * N + b * (B * K) + B * K + K ≤ g₀ * (B - 6) * (t - b) := by
  have hB0 : 0 < B := by linarith
  have a1 : 6 * K * N ≤ g₀ * ω * R / 32 := by
    have h1 : N ≤ 7 * R / B := by rwa [le_div_iff₀ hB0]
    have h2 : 6 * K * N ≤ 6 * K * (7 * R / B) := mul_le_mul_of_nonneg_left h1 (by linarith)
    refine h2.trans ?_
    rw [show 6 * K * (7 * R / B) = 42 * K * R / B by ring, div_le_iff₀ hB0]
    have h3 := mul_le_mul_of_nonneg_right hB1 hR.le
    linarith
  have a2 : b * (B * (K + 1)) ≤ (K + z) * (B * (K + 1)) + g₀ * ω * R / 32 := by
    have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ B * (K + 1) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hη hR.le
    have h3 : 0 ≤ B * (K + 1) * η * R := by positivity
    linarith
  have a3 : g₀ * (B / 2) * (ω * R / (4 * B) - 1) ≤ g₀ * (B - 6) * t := by
    have h1 : 0 ≤ ω * R / (4 * B) - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      linarith
    have h2 : g₀ * (B / 2) ≤ g₀ * (B - 6) := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    exact mul_le_mul h2 ht h1 (mul_nonneg hg0.le (by linarith))
  have a4 : g₀ * (B / 2) * (ω * R / (4 * B) - 1) = g₀ * ω * R / 8 - g₀ * B / 2 := by
    field_simp
    ring
  have a5 : g₀ * (B - 6) * b ≤ B * b := by
    have h1 : g₀ * (B - 6) ≤ B := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hb0
  have a6 : 0 ≤ g₀ * B := by positivity
  have a7 : 0 ≤ g₀ * ω * R := by positivity
  linarith
end Rebuild
open Corner.Count Rows Rebuild
set_option maxHeartbeats 1600000 in
theorem rebuild : Rebuild := by
  intro N m α a b H Z S L K₀
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  obtain ⟨hh1, hh2, -⟩ := h_facts
  obtain ⟨θ₀, ω, z, τ, f, sh⟩ := exists_shift N m α a b H Z S L.fin L.Zper L.ab L.lo L.hi L.ends L.cont L.per L.mem L.ne L.eq L.N_le L.m_le
  set K : ℕ := K₀ + 1 with hKdef
  have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₀]
  have hτ0 := sh.τ_pos
  have hτ1 := sh.τ_lt
  have hω0 := sh.w_pos
  set g₀ := τ ^ 2 / 2 with hg₀
  have hg0 : 0 < g₀ := by positivity
  have hg1 : g₀ ≤ 1 := by nlinarith
  obtain ⟨B, hBB⟩ : ∃ B : ℕ, max 12 (1344 * K / (g₀ * ω)) ≤ B := exists_nat_ge _
  have hB12 : (12 : ℝ) ≤ B := (le_max_left _ _).trans hBB
  have hB1 : 1344 * (K : ℝ) ≤ g₀ * ω * B := by
    have h1 := (le_max_right _ _).trans hBB
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hB12' : 12 ≤ B := by exact_mod_cast hB12
  have hB0 : (0 : ℝ) < B := by linarith
  have hθ₀ : θ₀ ∉ Z := (sh.J_disj θ₀ ⟨by linarith, by linarith⟩).1
  obtain ⟨j₀, -⟩ := L.ne θ₀ hθ₀
  have hZne : Z.Nonempty := ⟨a j₀, (L.ends j₀).1⟩
  set F : Finset ℝ := (finite_window L.fin L.Zper).toFinset with hF
  have hFmem : ∀ x ∈ Z, -1 ≤ x → x ≤ 14 → x ∈ F := fun x hx h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨hx, h1, h2⟩
  set δ₀ := min (1 / 2) (g₀ * ω / (128 * (F.card + 1) * B * (K + 1))) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  obtain ⟨O, ηO, τ', hηO, hO, -, hZO, hOper, hOI, hOvol, -, hτ'0, hτ'1, hroom⟩ :=
    exists_choices sh L.fin L.Zper L.lo L.hi L.ends L.cont L.per L.mem L.ne L.eq hδ₀0
  have hηδ : ηO ≤ δ₀ := eta_le L.Zper hZne hηO ((min_le_left _ _).trans_lt (by norm_num)) (by rw [← hO]; exact hOvol)
  have hηO1 : ηO ≤ 1 := hηδ.trans ((min_le_left _ _).trans (by norm_num))
  have hηO2 : 128 * ((F.card : ℝ) + 1) * B * (K + 1) * ηO ≤ g₀ * ω := by
    have h1 := hηδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set ρ := τ' / (K + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρK : ρ * (K + 1) = τ' := by rw [hρ]; field_simp
  set Y := ((K : ℝ) + 1) * (√3 / 2 + ρ) + 3 + ρ with hY
  have hH : ∀ θ, τ' ≤ H θ + f θ := fun θ => by
    have h1 := sh.H_add_ge L.fin L.Zper L.lo L.hi L.ends L.cont L.per L.mem L.ne L.eq θ
    linarith
  obtain ⟨ηg, hηg, Rg, hglue⟩ := glue H f L.cont L.per sh.b_cont sh.b_per sh.b_odd τ' hτ'0 hH B Y ρ hρ0
  set η := min (min ηg (ηO / 4)) (ω / 24) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ ηg := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ηO / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ ω / 24 := min_le_right _ _
  set R₁ := 32 * (((K : ℝ) + F.card) * (B * (K + 1)) + B * K + K + g₀ * B) / (g₀ * ω) with hR₁
  refine ⟨η, hη0, max (max Rg 1) (max R₁ (max (4 * B / ηO) (8 * B / ω))), fun A X o R v φ r hM hR hnear hfar => ?_⟩
  obtain ⟨q1, q2⟩ := max_le_iff.1 hR
  obtain ⟨hRg, hR1⟩ := max_le_iff.1 q1
  obtain ⟨hR2, q3⟩ := max_le_iff.1 q2
  obtain ⟨hR3, hR4⟩ := max_le_iff.1 q3
  have hR0 : 0 < R := by linarith
  have w := hM.walk
  rw [hR₁, div_le_iff₀ (by positivity)] at hR2
  rw [div_le_iff₀ hηO] at hR3
  rw [div_le_iff₀ hω0] at hR4
  have hBR1 : (B : ℝ) / R ≤ ηO / 4 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hBR2 : (B : ℝ) / R ≤ ω / 8 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hr : ∀ i, r i ≤ K := fun i => (hM.r_le i).trans (Nat.le_succ _)
  have hp : (X.card : ℝ) ≤ 7 * R := by
    have h1 := (abs_le.1 (card_near w)).1
    have h2 : (X.card : ℝ) / R ≤ 7 := by
      have h3 : ω < Real.pi / 4 := sh.w_lt
      linarith
    rwa [div_le_iff₀ hR0] at h2
  have hOfar : ∀ i, φ i ∉ O → ∀ x ∈ Z, ηO ≤ |φ i - x| := by
    intro i hi x hx
    by_contra hc
    push Not at hc
    exact hi (by rw [hO]; exact Metric.mem_thickening_iff.2 ⟨x, hx, by rwa [Real.dist_eq]⟩)
  have hrS : ∀ i, r i ≠ 0 → φ i ∉ O → r i = (S (φ i)).card := fun i h1 h2 =>
    hfar i h1 fun x hx => (hη2.trans (by linarith)).trans (hOfar i h2 x hx)
  set Good : ℕ → Prop := fun t => ∀ j < B, r (t * B + j) ≠ 0 ∧ φ (t * B + j) ∉ O with hGood
  set T := (Finset.range (X.card / B)).filter Good with hT
  set Top := (Finset.range (X.card / B)).filter
    (fun t => ∃ k : ℤ, φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω / 2) (θ₀ + ω / 2)) with hTop
  set Q : ℕ → Finset (ℝ × ℝ) := fun t => if t ∈ Top then plainRows B (r (t * B) - 1) ρ ∪ lastRow B (r (t * B) - 1) ρ τ else plainRows B (r (t * B)) ρ with hQ
  have hTmem : ∀ t ∈ T, (t + 1) * B ≤ X.card ∧ Good t := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨(Nat.le_div_iff_mul_le (by omega)).1 (Finset.mem_range.1 h1), h2⟩
  have hBX : ∀ t ∈ T, B ≤ X.card := fun t ht => le_trans (by nlinarith) (hTmem t ht).1
  have hzero : ∀ t ∈ T, r (t * B) ≠ 0 ∧ φ (t * B) ∉ O := fun t ht => by
    have h1 := (hTmem t ht).2 0 (by omega)
    rwa [add_zero] at h1
  have hconst : ∀ t ∈ T, ∀ j < B, r (t * B + j) = r (t * B) := by
    intro t ht j hj
    obtain ⟨h1, h2⟩ := (hTmem t ht).2 j hj
    obtain ⟨h3, h4⟩ := hzero t ht
    rw [hrS _ h1 h2, hrS _ h3 h4]
    have h5 := Glue.turn_le w hR0 hj.le (hBX t ht) (t * B)
    have h6 : |φ (t * B + j) - φ (t * B)| < ηO := by linarith
    refine congrArg Finset.card (S_eq_of_gap L.Zper L.ends L.mem fun x hx hxZ => ?_)
    have h7 := hOfar _ h4 x hxZ
    have h8 : |x - φ (t * B)| ≤ |φ (t * B + j) - φ (t * B)| := by
      rw [Set.uIcc_comm] at hx
      exact Set.abs_sub_left_of_mem_uIcc hx
    rw [abs_sub_comm] at h7
    linarith
  have hr1 : ∀ t ∈ T, ((r (t * B) - 1 : ℕ) : ℝ) = (r (t * B) : ℝ) - 1 := fun t ht => by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (hzero t ht).1), Nat.cast_one]
  have hrK : ∀ t, (r (t * B) : ℝ) ≤ K := fun t => by exact_mod_cast hr (t * B)
  have hrρ : ∀ t, ρ * (r (t * B) : ℝ) ≤ τ' := fun t => by
    rw [← hρK]
    exact mul_le_mul_of_nonneg_left (by linarith [hrK t]) hρ0.le
  have hhρ : 0 < √3 / 2 + ρ := by linarith
  have hpat : ∀ t ∈ T, Pattern B Y ρ (Q t) := by
    intro t ht
    have h2 := mul_le_mul_of_nonneg_right (hrK t) hhρ.le
    simp only [hQ]
    split_ifs with h1
    · apply top_pattern hτ0 hτ1 (by omega) hρ0
      rw [hr1 t ht, hY]
      linarith
    · apply plain_pattern hρ0
      rw [hY]
      linarith
  have hheight : ∀ t ∈ T, ∀ c ∈ Q t, c.2 ≤ H (φ (t * B)) + f (φ (t * B)) - τ' := by
    intro t ht c hc
    obtain ⟨h3, h4⟩ := hzero t ht
    have hS := hrS _ h3 h4
    have hZ' : φ (t * B) ∉ Z := fun hx => h4 (hZO hx)
    simp only [hQ] at hc
    split_ifs at hc with h1
    · obtain ⟨-, k, hk⟩ := Finset.mem_filter.1 h1
      have hJ : φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω) (θ₀ + ω) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have e1 := sh.room _ hJ
      have e2 : H (φ (t * B) + k * (2 * Real.pi)) = H (φ (t * B)) := L.per.int_mul k _
      have e3 : f (φ (t * B) + k * (2 * Real.pi)) = f (φ (t * B)) := sh.b_per.int_mul k _
      have e4 := S_add_int_mul L.Zper L.mem hZ' k
      have e5 := sh.b_eq _ hk
      rw [e2, e4, ← hS] at e1
      rw [e3] at e5
      have e6 := height_last (r := (r (t * B) : ℝ)) (ε := ρ) hτ'1 (hrρ t) e1
      have e7 : c.2 ≤ ((r (t * B) : ℝ) - 1) * (√3 / 2 + ρ) + 1 + ρ + τ := by
        rcases Finset.mem_union.1 hc with hc | hc
        · have h5 := (plain_place hρ0 hc).2.2.2.1
          rw [hr1 t ht] at h5
          linarith
        · have h5 := (last_place hτ0 hτ1 (by omega) hc).2.2.2
          rwa [hr1 t ht] at h5
      rw [e5]
      linarith
    · obtain ⟨s, hs, hcs⟩ := plain_height hc
      have e1 := hroom _ h4
      rw [← hS] at e1
      have hs' : (s : ℝ) + 1 ≤ r (t * B) := by exact_mod_cast hs
      have e2 := height_theta hρ0 hs' (hrρ t) e1
      rw [hcs]
      linarith
  obtain ⟨A', hcard, hsep, hdiam⟩ := hglue A X o R K₀ v φ r (hM.mono_error hη1) hRg (fun θ => (hnear θ).trans hη1) T Q
    (fun t ht => (hTmem t ht).1) hpat hheight
  refine ⟨A', ?_, hsep, hdiam⟩
  have hQcard : ∀ t ∈ T, (r (t * B) : ℝ) * ((B : ℝ) - 6) + (if t ∈ Top then g₀ * ((B : ℝ) - 6) else 0) ≤ ((Q t).card : ℕ) := by
    intro t ht
    simp only [hQ]
    split_ifs with h1
    · have h2 := card_top hτ0 hτ1 (show 6 ≤ B by omega) (r := r (t * B) - 1) hρ0
      rw [hr1 t ht] at h2
      refine le_trans (le_of_eq ?_) h2
      rw [hg₀]
      ring
    · rw [card_plainRows hρ0]
      push_cast
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
  have hsum := block_sum (p := X.card) (Top := Top) hr (show 6 ≤ B by omega) (Finset.filter_subset _ _) hconst hQcard
  have hbadN : (Finset.range (X.card / B) \ T).card ≤ ((Finset.range X.card).filter (fun i => r i = 0)).card +
      ((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening ηO Z)).card := by
    rw [← hO]
    refine le_trans ?_ (Finset.card_union_le _ _)
    refine le_trans (Finset.card_le_card (t := ((Finset.range X.card).filter (fun i => r i = 0) ∪
      (Finset.range X.card).filter (fun i => φ i ∈ O)).image (fun i => i / B)) ?_) Finset.card_image_le
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    have h3 : ¬ Good t := fun hg => h2 (Finset.mem_filter.2 ⟨h1, hg⟩)
    simp only [hGood] at h3
    push Not at h3
    obtain ⟨j, hj, h4⟩ := h3
    have h5 : (t + 1) * B ≤ X.card := (Nat.le_div_iff_mul_le (by omega)).1 (Finset.mem_range.1 h1)
    have h6 : t * B + j ∈ Finset.range X.card := Finset.mem_range.2 (by nlinarith)
    refine Finset.mem_image.2 ⟨t * B + j, ?_, ?_⟩
    · by_cases h7 : r (t * B + j) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h6, h7⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h6, h4 h7⟩)
    · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have hbad : ((Finset.range (X.card / B) \ T).card : ℝ) ≤ K + F.card * (4 * ηO * R + 1) := by
    have h1 := E99Hoop.Corner.Count.card_near_le w hR0 hη0.le hFmem hηO hηO1
    have h2 : (((Finset.range X.card).filter (fun i => r i = 0)).card : ℝ) ≤ K := by
      have h3 := hM.few.trans (Nat.le_succ K₀)
      exact_mod_cast h3
    have h3 : ((Finset.range (X.card / B) \ T).card : ℝ) ≤ (((Finset.range X.card).filter (fun i => r i = 0)).card : ℝ) +
        (((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening ηO Z)).card : ℝ) := by exact_mod_cast hbadN
    have h4 : (F.card : ℝ) * (2 * (ηO + η) * R + 1) ≤ F.card * (4 * ηO * R + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h5 : 2 * (ηO + η) * R ≤ 4 * ηO * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
      linarith
    linarith
  have htop := card_window_ge w hR0 hη0.le (show 0 < B by omega) (θ₀ := θ₀) hω0 sh.w_lt (by linarith)
  have hinter : (Top.card : ℝ) - (Finset.range (X.card / B) \ T).card ≤ (T ∩ Top).card := by
    have h1 : Top ⊆ (T ∩ Top) ∪ (Finset.range (X.card / B) \ T) := by
      intro t ht
      by_cases h2 : t ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h2, ht⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 ht).1, h2⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (Top.card : ℝ) ≤ (T ∩ Top).card + (Finset.range (X.card / B) \ T).card := by exact_mod_cast h2
    linarith
  have hN : ((X.card / B : ℕ) : ℝ) * B ≤ 7 * R := by
    have h1 : ((X.card / B * B : ℕ) : ℝ) ≤ X.card := by exact_mod_cast Nat.div_mul_le_self _ _
    push_cast at h1
    linarith
  have hfin := final_numbers hK1 hB12 (Nat.cast_nonneg F.card) hg0 hg1 hω0 hR0 hB1 hηO.le hηO2 (by linarith) (by linarith)
    (Nat.cast_nonneg _) hbad htop hN
  have hg6 : 0 ≤ g₀ * ((B : ℝ) - 6) := mul_nonneg hg0.le (by linarith)
  have hint := mul_le_mul_of_nonneg_left hinter hg6
  have hout : ((A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d))).card : ℝ) ≤ ((∑ i ∈ Finset.range X.card, r i : ℕ) : ℝ) + K := by
    have h1 := hM.count.trans (Nat.add_le_add_left (Nat.le_succ K₀) _)
    exact_mod_cast h1
  have hge : (A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d))).card ≤ ∑ t ∈ T, (Q t).card := by
    have h1 : ((A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d))).card : ℝ) ≤ ((∑ t ∈ T, (Q t).card : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  rw [hcard, ← Finset.card_filter_add_card_filter_not (s := A) (fun x => x ∈ convexHull ℝ (X : Set R2d))]
  exact Nat.add_le_add_left hge _
end E99Hoop.Corner
end

section -- E99Hoop.Corner.Thick
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn cornerPerimeter)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace Thick
theorem supportFn_hull {X : Finset R2d} (hne : X.Nonempty) (u : R2d) :
    supportFn (convexHull ℝ (X : Set R2d)) u = supportFn (X : Set R2d) u := by
  have hne' : (X : Set R2d).Nonempty := hne
  apply le_antisymm
  · exact Erdos99Lean.supportFn_le (hne'.mono (subset_convexHull ℝ _)) fun x hx => Glue.inner_le_support_of_hull hx u
  · exact Erdos99Lean.supportFn_le hne' fun x hx =>
      Erdos99Lean.inner_le_supportFn (X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded (subset_convexHull ℝ _ hx) u
theorem integral_support {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn (X : Set R2d) (e θ) = cornerPerimeter X := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hint := interior_nonempty hX h3
  have h2 := Erdos99Lean.convexPerimeter_hull_eq hint
  rw [Erdos99Lean.polyPerimeter_eq_cornerPerimeter hint] at h2
  have e1 : Erdos99.toC ⁻¹' convexHull ℝ (Erdos99.cVerts X : Set ℂ) = convexHull ℝ (X : Set R2d) := by
    ext x
    rw [Set.mem_preimage]
    exact Erdos99Lean.toC_mem_convexHull_iff X x
  have e2 : Erdos99Lean.cornersR (Erdos99Lean.hullCorners (Erdos99.cVerts X)) = X := by
    ext x
    rw [Erdos99Lean.mem_cornersR_hullCorners]
    unfold Erdos99Lean.hullCorners
    rw [Finset.mem_filter, Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, inConvexPosition_iff.1 hX _ ?_⟩⟩
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  rw [e1, e2] at h2
  rw [← h2]
  unfold Erdos99Lean.convexPerimeter
  apply intervalIntegral.integral_congr
  intro θ _
  exact (supportFn_hull hne (e θ)).symm
theorem continuous_e : Continuous e := Erdos99Lean.continuous_unitVec
theorem continuous_support {X : Finset R2d} (hne : X.Nonempty) : Continuous (fun θ => supportFn (X : Set R2d) (e θ)) :=
  (Erdos99Lean.continuous_supportFn (Finset.coe_nonempty.2 hne) X.finite_toSet.isBounded).comp continuous_e
theorem continuous_thick {A X : Finset R2d} (hF : (diamPoints A).Nonempty) (hX : X.Nonempty) : Continuous (thick A X) :=
  (continuous_support hF).sub (continuous_support hX)
theorem thick_periodic (A X : Finset R2d) : Function.Periodic (thick A X) (2 * Real.pi) := by
  intro θ
  unfold thick
  rw [e_add_two_pi]
theorem sandwich {Y : Finset R2d} (hne : Y.Nonempty) {φ₁ φ₂ θ ω L : ℝ} (h1 : φ₁ ≤ θ) (h2 : θ ≤ φ₂) (hω : φ₂ - φ₁ ≤ ω) (hω1 : ω ≤ 1) {y₁ y₂ : R2d}
    (m1 : y₁ ∈ convexHull ℝ (Y : Set R2d)) (m2 : y₂ ∈ convexHull ℝ (Y : Set R2d)) (s1 : supportFn (Y : Set R2d) (e φ₁) = inner ℝ (e φ₁) y₁)
    (s2 : supportFn (Y : Set R2d) (e φ₂) = inner ℝ (e φ₂) y₂) (hL : ‖y₂ - y₁‖ ≤ L) :
    |supportFn (Y : Set R2d) (e θ) - inner ℝ (e θ) y₁| ≤ ω * L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hω0 : 0 ≤ ω := by linarith
  have hlow : inner ℝ (e θ) y₁ ≤ supportFn (Y : Set R2d) (e θ) := by
    rw [real_inner_comm]
    exact Glue.inner_le_support_of_hull m1 _
  have hup : supportFn (Y : Set R2d) (e θ) ≤ inner ℝ (e θ) y₁ + ω * L := by
    rcases (h1.trans h2).lt_or_eq with h3 | h3
    · obtain ⟨s, t, hs, ht, hst⟩ := e_between h1 h2 h3 (by linarith [Real.pi_gt_three])
      have ht1 : t ≤ 1 := by
        have h4 : cross (e φ₁) (e θ) = t * cross (e φ₁) (e φ₂) := by
          rw [hst, cross_add_right, cross_smul_right, cross_smul_right, cross_self]
          ring
        rw [cross_e_e, cross_e_e] at h4
        have h5 : 0 < Real.sin (φ₂ - φ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
        have h6 : Real.sin (θ - φ₁) ≤ Real.sin (φ₂ - φ₁) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by linarith)
        by_contra hc
        push Not at hc
        nlinarith
      have h7 : inner ℝ (e φ₂) (y₂ - y₁) ≤ ω * L := by
        have h8 : (inner ℝ (e φ₁) y₂ : ℝ) ≤ inner ℝ (e φ₁) y₁ := by
          rw [← s1, real_inner_comm]
          exact Glue.inner_le_support_of_hull m2 _
        have h9 : inner ℝ (e φ₂) (y₂ - y₁) = inner ℝ (e φ₂ - e φ₁) (y₂ - y₁) + (inner ℝ (e φ₁) y₂ - inner ℝ (e φ₁) y₁) := by
          rw [inner_sub_left, ← inner_sub_right (e φ₁)]
          ring
        have h10 := real_inner_le_norm (e φ₂ - e φ₁) (y₂ - y₁)
        have h11 := Glue.norm_e_sub_le φ₂ φ₁
        rw [abs_of_nonneg (by linarith)] at h11
        have h12 := mul_le_mul (h11.trans hω) hL (norm_nonneg _) hω0
        linarith
      refine Erdos99Lean.supportFn_le (Finset.coe_nonempty.2 hne) fun x hx => ?_
      have h13 : inner ℝ x (e φ₁) ≤ (inner ℝ (e φ₁) y₁ : ℝ) := by
        rw [← s1]
        exact Glue.inner_le_support_of_hull (subset_convexHull ℝ _ hx) _
      have h14 : inner ℝ x (e φ₂) ≤ (inner ℝ (e φ₂) y₂ : ℝ) := by
        rw [← s2]
        exact Glue.inner_le_support_of_hull (subset_convexHull ℝ _ hx) _
      have h15 : inner ℝ x (e θ) = s * inner ℝ x (e φ₁) + t * inner ℝ x (e φ₂) := by
        rw [hst, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h16 : inner ℝ (e θ) y₁ = s * inner ℝ (e φ₁) y₁ + t * inner ℝ (e φ₂) y₁ := by
        rw [hst, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [h15, h16]
      rw [inner_sub_right] at h7
      have h17 := mul_le_mul_of_nonneg_left h13 hs
      have h18 := mul_le_mul_of_nonneg_left h14 ht
      have h19 := mul_le_mul_of_nonneg_left h7 ht
      have h20 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hω0 hL0)
      linarith
    · have h4 : θ = φ₁ := by linarith
      rw [h4, s1]
      linarith [mul_nonneg hω0 hL0]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hω0 hL0]
variable {X : Finset R2d} {o : R2d} {R ε : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ}
theorem v_dist (w : Walk X o R ε v φ) (i k : ℕ) : ‖v (i + k) - v i‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : v (i + (k + 1)) - v i = J (e (φ (i + k))) + (v (i + k) - v i) := by
      rw [← w.dir (i + k), show i + (k + 1) = i + k + 1 by ring]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_J, norm_e]
    push_cast
    linarith
theorem v_mod (w : Walk X o R ε v φ) (i : ℕ) : v (i % X.card) = v i := by
  have h1 : ∀ k j, v (j + k * X.card) = v j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j
      rw [show j + (k + 1) * X.card = j + k * X.card + X.card by ring, w.per_v, ih]
  conv_rhs => rw [← Nat.mod_add_div' i X.card]
  exact (h1 _ _).symm
theorem v_mod_succ (w : Walk X o R ε v φ) (i : ℕ) : v (i % X.card + 1) = v (i + 1) := by
  rw [← v_mod w (i % X.card + 1), ← v_mod w (i + 1), Nat.mod_add_mod]
theorem bracket (w : Walk X o R ε v φ) (θ : ℝ) : ∃ (i : ℕ) (k : ℤ), X.card ≤ i ∧ i < 2 * X.card ∧ φ i ≤ θ + k * (2 * Real.pi) ∧
    θ + k * (2 * Real.pi) ≤ φ (i + 1) := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (φ X.card)
  rw [zsmul_eq_mul] at hk
  have h2 : φ (X.card + X.card) = φ X.card + 2 * Real.pi := w.per_φ _
  have hex : ∃ j, θ + k * (2 * Real.pi) < φ (X.card + j) := ⟨X.card, by rw [h2]; exact hk.2⟩
  have hj := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hj
    linarith [hk.1]
  obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have h3 := Nat.find_min hex (show j < Nat.find hex by omega)
  have h4 : Nat.find hex ≤ X.card := Nat.find_min' hex (by rw [h2]; exact hk.2)
  push Not at h3
  rw [hj'] at hj
  exact ⟨X.card + j, k, by omega, by omega, h3, hj.le⟩
theorem exists_good (w : Walk X o R ε v φ) {G : R2d × R2d → Prop} {K : ℕ} (hK : K + 1 ≤ X.card)
    (hbad : ((Finset.range X.card).filter (fun i => ¬ G (v (i + 1), v i))).card ≤ K) (s : ℕ) : ∃ g, s ≤ g ∧ g ≤ s + K ∧ G (v (g + 1), v g) := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.range (K + 1)).card ≤ ((Finset.range X.card).filter (fun i => ¬ G (v (i + 1), v i))).card := by
    apply Finset.card_le_card_of_injOn (fun j => (s + j) % X.card)
    · intro j hj
      have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩)
      rw [v_mod w, v_mod_succ w]
      exact hcon (s + j) (by omega) (by omega)
    · intro j hj j' hj' he
      have hj1 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      have hj2 := Finset.mem_range.1 (Finset.mem_coe.1 hj')
      have h2 : (s + j) ≡ (s + j') [MOD X.card] := he
      have h3 := Nat.ModEq.add_left_cancel' s h2
      exact Nat.ModEq.eq_of_lt_of_lt h3 (by omega) (by omega)
  rw [Finset.card_range] at h1
  omega
end Thick
open Thick
theorem perimeterThick : PerimeterThick := by
  intro n A X o R δ h
  have hF := inConvexPosition_diamPoints h.lex
  have h3 := three_le_diam h.lex h.three_le
  have hFne : (diamPoints A).Nonempty := Finset.card_pos.1 (by omega)
  have hXne : X.Nonempty := Finset.card_pos.1 (by have := h.cell.three_le; omega)
  unfold thick
  rw [intervalIntegral.integral_sub ((continuous_support hFne).intervalIntegrable _ _) ((continuous_support hXne).intervalIntegrable _ _),
    integral_support hF h3, integral_support h.cell.2.1 h.cell.three_le, h.cornerPerimeter_eq]
  have h4 : ((edgesT A).card : ℝ) ≤ cornerPerimeter (diamPoints A) := by
    rw [← ccwSides_diamPoints, card_ccwSides hF h3]
    unfold Erdos99Lean.cornerPerimeter
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun a ha => ?_
    have hs := isSide_polySucc hF h3 ha
    rw [← dist_eq_norm, dist_comm]
    exact lex_sep h.lex _ (Erdos99Lean.diamPoints_subset A hs.1) _ (Erdos99Lean.diamPoints_subset A hs.2.1) hs.2.2.1
  linarith
theorem nearStrip : NearStrip := by
  intro K ε hε
  obtain ⟨R₁, hthick⟩ := stripThick
  set ω : ℝ := min (1 / 2) (ε / (10 * (K + 1))) with hω
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hω0 : 0 < ω := by positivity
  have hωε : ω * (10 * (K + 1)) ≤ ε := by
    have h1 := min_le_right (1 / 2) (ε / (10 * ((K : ℝ) + 1)))
    rwa [← hω, le_div_iff₀ (by positivity)] at h1
  have hωε' : ω ≤ ε := by nlinarith
  refine ⟨ω / 2, by positivity, max R₁ (max (K + 1) ((2 * K + 1) * (2 / ω))), fun n A X o R δ v φ h hR hδ w hbad hin θ => ?_⟩
  have hR1 := (le_max_left _ _).trans hR
  have hR2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 := h.R_pos
  have hcard : K + 1 ≤ X.card := by
    have h1 := h.card_ge
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ X.card := by push_cast; linarith
    exact_mod_cast h2
  obtain ⟨i, k, hi1, hi2, hi3, hi4⟩ := bracket w θ
  obtain ⟨g₁, hg1, hg2, hc1⟩ := exists_good w hcard hbad (i - K)
  obtain ⟨g₂, hg3, hg4, hc2⟩ := exists_good w hcard hbad (i + 1)
  have hb1 : φ g₁ ≤ θ + k * (2 * Real.pi) := (w.mono (by omega)).trans hi3
  have hb2 : θ + k * (2 * Real.pi) ≤ φ g₂ := hi4.trans (w.mono hg3)
  have hturn : φ g₂ - φ g₁ ≤ ω := by
    have h1 := (abs_le.1 (w.lin g₁ g₂ (by omega) (by omega))).2
    have h2 : ((g₂ : ℝ) - g₁) ≤ 2 * K + 1 := by
      have h3 : g₂ ≤ g₁ + (2 * K + 1) := by omega
      have h4 : (g₂ : ℝ) ≤ ((g₁ + (2 * K + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h4
      linarith
    have h5 : ((g₂ : ℝ) - g₁) / R ≤ ω / 2 := by
      rw [div_le_iff₀ hR0]
      have h6 : (2 * (K : ℝ) + 1) = (2 * K + 1) * (2 / ω) * (ω / 2) := by field_simp
      have h7 := mul_le_mul_of_nonneg_right hR3 (show 0 ≤ ω / 2 by positivity)
      linarith
    linarith
  have hlen : ∀ g, IsConn A X (v (g + 1), v g) → hopLen (core A) (v (g + 1), v g) ≤ K := by
    intro g hg
    rw [← (hthick n A X o R δ h hR1 _ (φ g) hg (w.dir g)).2.2]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hin
  have hpts : ∀ g, IsConn A X (v (g + 1), v g) → ∃ M E : R2d, M ∈ convexHull ℝ (X : Set R2d) ∧ E ∈ convexHull ℝ (diamPoints A : Set R2d) ∧
      supportFn (X : Set R2d) (e (φ g)) = inner ℝ (e (φ g)) M ∧ supportFn (diamPoints A : Set R2d) (e (φ g)) = inner ℝ (e (φ g)) E ∧
      ‖M - v g‖ ≤ K + 1 / 2 ∧ ‖E - v g‖ ≤ K + 1 / 2 := by
    intro g hg
    set p := (v (g + 1), v g) with hp
    obtain ⟨t1, t2⟩ := StripsThick.thick_eq hg (w.dir g)
    have hm0 : midline (dart (core A) p) ((0 : ℕ) : ℝ) = mids (core A) p 0 := curve_natCast _ 0
    have hm1 : midline (dart (core A) p) ((hopLen (core A) p : ℕ) : ℝ) = mids (core A) p (hopLen (core A) p) := curve_natCast _ _
    have hl0 : (0 : ℝ) ≤ hopLen (core A) p := Nat.cast_nonneg _
    refine ⟨mids (core A) p 0, mids (core A) p (hopLen (core A) p), ?_, ?_, t2, ?_, ?_, ?_⟩
    · have h1 : mids (core A) p 0 ∈ segment ℝ (v (g + 1)) (v g) := SecOne.midpt_mem_segment p
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 (w.side g).2.1))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (w.side g).1)) h1
    · rw [← hm1]
      exact StripsBetween.midline_mem_hull h hg.1 hl0 le_rfl
    · unfold thick at t1
      rw [t2, inner_sub_right] at t1
      linarith
    · rw [← hm0]
      exact StripsBetween.near_corner h hg (hlen g hg) (by simp) (by push_cast; exact hl0)
    · rw [← hm1]
      exact StripsBetween.near_corner h hg (hlen g hg) hl0 le_rfl
  obtain ⟨M₁, E₁, a1, a2, a3, a4, a5, a6⟩ := hpts g₁ hc1
  obtain ⟨M₂, E₂, b1, b2, b3, b4, b5, b6⟩ := hpts g₂ hc2
  have hv : ‖v g₂ - v g₁‖ ≤ 2 * K + 1 := by
    have h1 := v_dist w g₁ (g₂ - g₁)
    rw [show g₁ + (g₂ - g₁) = g₂ by omega] at h1
    have h2 : ((g₂ - g₁ : ℕ) : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast (show g₂ - g₁ ≤ 2 * K + 1 by omega)
    push_cast at h2
    exact h1.trans h2
  have hdiff : ∀ P Q : R2d, ‖P - v g₁‖ ≤ K + 1 / 2 → ‖Q - v g₂‖ ≤ K + 1 / 2 → ‖Q - P‖ ≤ 4 * K + 2 := by
    intro P Q hP hQ
    rw [show Q - P = (Q - v g₂) + (v g₂ - v g₁) - (P - v g₁) by abel]
    have h1 := norm_sub_le ((Q - v g₂) + (v g₂ - v g₁)) (P - v g₁)
    have h2 := norm_add_le (Q - v g₂) (v g₂ - v g₁)
    linarith
  have hFne : (diamPoints A).Nonempty := ⟨_, hc1.2.2.1⟩
  have hXne : X.Nonempty := ⟨_, (w.side 0).1⟩
  have hω1 : ω ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have s1 := sandwich hXne hb1 hb2 hturn hω1 a1 b1 a3 b3 (hdiff _ _ a5 b5)
  have s2 := sandwich hFne hb1 hb2 hturn hω1 a2 b2 a4 b4 (hdiff _ _ a6 b6)
  refine ⟨g₁, hc1, k, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · have hθ : thick A X θ = thick A X (θ + k * (2 * Real.pi)) := by
      unfold thick
      rw [e_add_int_two_pi]
    set θ' := θ + k * (2 * Real.pi)
    have h1 : ‖E₁ - M₁‖ ≤ 2 * K + 1 := by
      rw [show E₁ - M₁ = (E₁ - v g₁) - (M₁ - v g₁) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have h2 : |inner ℝ (e θ' - e (φ g₁)) (E₁ - M₁)| ≤ ω * (2 * K + 1) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h3 := Glue.norm_e_sub_le θ' (φ g₁)
      rw [abs_of_nonneg (by linarith)] at h3
      exact mul_le_mul (h3.trans (by linarith)) h1 (norm_nonneg _) hω0.le
    have h4 : thick A X (φ g₁) = inner ℝ (e (φ g₁)) E₁ - inner ℝ (e (φ g₁)) M₁ := by
      unfold thick
      rw [a3, a4]
    have h5 : thick A X θ' = supportFn (diamPoints A : Set R2d) (e θ') - supportFn (X : Set R2d) (e θ') := rfl
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at h2
    rw [hθ, h4, h5]
    have s1' := abs_le.1 s1
    have s2' := abs_le.1 s2
    have h2' := abs_le.1 h2
    rw [abs_le]
    have h6 : ω * (4 * K + 2) + ω * (4 * K + 2) + ω * (2 * K + 1) ≤ ε := by
      have h7 : ω * (4 * K + 2) + ω * (4 * K + 2) + ω * (2 * K + 1) = ω * (10 * (K + 1)) - 5 * ω := by ring
      linarith
    obtain ⟨p1, p2⟩ := s1'
    obtain ⟨p3, p4⟩ := s2'
    obtain ⟨p5, p6⟩ := h2'
    constructor <;> linarith
end E99Hoop.Corner
end

section -- E99Hoop.LargeCell.Main
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum)
namespace E99Hoop.LargeC
theorem IsPhase.shift {S : LexSeq} {ω : ℝ} (h : IsPhase S ω) (j : ℤ) : IsPhase S (ω + j * (Real.pi / 3)) := by
  intro θ hθ c hc ε hε
  filter_upwards [h θ hθ c hc ε hε] with k hk
  refine le_trans ?_ hk
  exact_mod_cast Finset.card_le_card (fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, h2, fun m => ?_⟩
    have := h3 (m - j)
    rwa [show ω + j * (Real.pi / 3) + ((m - j : ℤ) : ℝ) * (Real.pi / 3) = ω + m * (Real.pi / 3) by push_cast; ring] at this)
variable (S : LexSeq)
theorem not_smallCells : ¬ SmallCells S := by
  intro hS
  have hF := shortSides S
  obtain ⟨ω, hω⟩ := exists_phase S hF hS
  have hprof : ∀ ω, IsPhase S ω → HasProfile S ω := fun ω h =>
    hasProfile S (fun a b hab hb => eqOne S hF hS h hab hb) (fun a b s₀ s₁ s₂ hab hb h0 h1 h2 hs => eqTwo S h hab hb h0 h1 h2 hs)
  have hsp : ∀ ω, IsPhase S ω → Spans S ω := fun ω h => spans S (hprof ω h) (hprof _ (by
    have := h.shift 3
    rwa [show ω + ((3 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi by push_cast; ring] at this))
  refine no_three S (hsp ω hω) (hsp _ ?_) (hsp _ ?_)
  · have := hω.shift 2
    rwa [show ω + ((2 : ℤ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 by push_cast; ring] at this
  · have := hω.shift (-2)
    rwa [show ω + ((-2 : ℤ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 by push_cast; ring] at this
end E99Hoop.LargeC
namespace E99Hoop
open LargeC
theorem oneLargeCell : OneLargeCell := by
  intro κ hκ
  by_contra hno
  push Not at hno
  choose n hn A hA hP using fun N : ℕ => hno (max N 3)
  let S : LexSeq := ⟨n, A, hA, fun k => (le_max_right _ _).trans (hn k),
    tendsto_atTop_mono (fun k => (le_max_left k 3).trans (hn k)) tendsto_id⟩
  rcases large_or_small S (shortSides S) hκ with h | h
  · obtain ⟨k, P, hk⟩ := h.exists
    exact hP k _ P hk
  · exact not_smallCells S h
theorem section1_of_two (h2 : CommonCorner) (h3 : HoopOfCommonCorner) : Section1 := section1_of_parts oneLargeCell h2 h3
end E99Hoop
end

section -- E99Hoop.Rim.PieceBad
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
noncomputable section
namespace Pb
open Exchange Exchange.Blk Exchange.DTile
theorem rot_comb (φ : ℝ) (u : R2d) : rot φ u = u 0 • e φ + u 1 • e (φ + π / 2) := by
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, Real.cos_add_pi_div_two]
    ring
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_one_coord, Real.sin_add_pi_div_two]
    ring
theorem rot_rot (φ κ : ℝ) (u : R2d) : rot φ (rot κ u) = rot (φ + κ) u := by
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_add, Real.sin_add]
    ring
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_add, Real.sin_add]
    ring
theorem inner_AA (φ : ℝ) : (inner ℝ (e φ) (e φ) : ℝ) = 1 := by rw [inner_e_e, sub_self, Real.cos_zero]
theorem inner_BB (φ : ℝ) : (inner ℝ (e (φ + π / 2)) (e (φ + π / 2)) : ℝ) = 1 := inner_AA _
theorem inner_AB (φ : ℝ) : (inner ℝ (e φ) (e (φ + π / 2)) : ℝ) = 0 := by
  rw [inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]
theorem inner_BA (φ : ℝ) : (inner ℝ (e (φ + π / 2)) (e φ) : ℝ) = 0 := by
  rw [inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two]
variable (z₀ : R2d) (φ ℓ η : ℝ)
def F (z : R2d) : R2d := !₂[pos z₀ φ z + ℓ / 2, lvl z₀ φ z - η]
def Fi (u : R2d) : R2d := z₀ + ((u 0 - ℓ / 2) • e φ + (u 1 + η) • e (φ + π / 2))
theorem F_zero (z : R2d) : F z₀ φ ℓ η z 0 = pos z₀ φ z + ℓ / 2 := rfl
theorem F_one (z : R2d) : F z₀ φ ℓ η z 1 = lvl z₀ φ z - η := rfl
theorem pos_Fi (u : R2d) : pos z₀ φ (Fi z₀ φ ℓ η u) = u 0 - ℓ / 2 := by
  rw [pos, Fi, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AA, inner_BA]
  ring
theorem lvl_Fi (u : R2d) : lvl z₀ φ (Fi z₀ φ ℓ η u) = u 1 + η := by
  rw [lvl, Fi, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AB, inner_BB]
  ring
theorem dist_F (p q : R2d) : dist (F z₀ φ ℓ η p) (F z₀ φ ℓ η q) = dist p q := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_pos_lvl z₀ φ p q, F_zero, F_zero, F_one, F_one]
  ring
theorem F_injective : Function.Injective (F z₀ φ ℓ η) := fun p q h => by
  rw [← dist_eq_zero, ← dist_F z₀ φ ℓ η, h, dist_self]
theorem F_Fi (u : R2d) : F z₀ φ ℓ η (Fi z₀ φ ℓ η u) = u := by
  apply ext2
  · rw [F_zero, pos_Fi]
    ring
  · rw [F_one, lvl_Fi]
    ring
theorem F_add (p : R2d) (s : ℝ) : F z₀ φ ℓ η (p + s • e φ) = F z₀ φ ℓ η p + !₂[s, 0] := by
  apply ext2
  · rw [F_zero, pos_add, real_inner_smul_left, inner_AA, PiLp.add_apply, F_zero]
    simp
    ring
  · rw [F_one, lvl_add, real_inner_smul_left, inner_AB, PiLp.add_apply, F_one]
    simp
theorem Fi_sub (y c : R2d) : Fi z₀ φ ℓ η y = Fi z₀ φ ℓ η c + rot φ (y - c) := by
  rw [rot_comb, Fi, Fi, PiLp.sub_apply, PiLp.sub_apply]
  module
variable {z₀ φ ℓ η}
theorem coords {G y : R2d} {s δ ρ : ℝ} (h : ‖G + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2)‖ ≤ ρ) :
    |lvl z₀ φ G - (y 1 + η + δ)| ≤ ρ ∧ |pos z₀ φ G - (y 0 - ℓ / 2 - s)| ≤ ρ := by
  set v := G + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2) with hv
  have e1 : G = Fi z₀ φ ℓ η y + (v + δ • e (φ + π / 2) - s • e φ) := by
    rw [hv]
    abel
  constructor
  · have h1 : lvl z₀ φ G - (y 1 + η + δ) = inner ℝ v (e (φ + π / 2)) := by
      rw [e1, lvl_add, lvl_Fi, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AB, inner_BB]
      ring
    rw [h1]
    have h2 := abs_real_inner_le_norm v (e (φ + π / 2))
    rw [norm_e, mul_one] at h2
    exact h2.trans h
  · have h1 : pos z₀ φ G - (y 0 - ℓ / 2 - s) = inner ℝ v (e φ) := by
      rw [e1, pos_add, pos_Fi, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AA, inner_BA]
      ring
    rw [h1]
    have h2 := abs_real_inner_le_norm v (e φ)
    rw [norm_e, mul_one] at h2
    exact h2.trans h
theorem tile {θ τ ψ : ℝ} {k : ℤ} {d : R2d} (hθ : θ = τ + ψ + k * (π / 3)) (hd : (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d) :
    Tile τ (rot (-ψ) '' dT θ d) := by
  have h1 := ((tile_of_skew hd).rot (-ψ)).add_int_mul (-k)
  have h2 : θ + -ψ + ((-k : ℤ) : ℝ) * (π / 3) = τ := by
    rw [hθ]
    push_cast
    ring
  rwa [h2] at h1
theorem exists_lay {τ₀ η : ℝ} (hτ₀ : GoodTilt τ₀) (hη : 0 < η) : ∃ S : ℝ, 0 ≤ S ∧ ∃ r > 0, ∀ (θ φ κ τ : ℝ) (k : ℤ),
    θ = τ + (φ + κ) + k * (π / 3) → |τ + κ - τ₀| ≤ r → ∀ (z₀ o o' c₁ : R2d) (ℓ δ t₀ : ℝ), ∃ (s : ℝ) (g c₀ : R2d), t₀ ≤ s ∧ s ≤ t₀ + S ∧ ‖c₀ - c₁‖ ≤ 2 ∧
      (∀ x ∈ unitLattice τ o', mo g (φ + κ) c₀ x ∈ unitLattice θ o) ∧
      ∀ y, ‖mo g (φ + κ) c₀ y + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2)‖ ≤ η + |κ| * ‖y - c₀‖ := by
  obtain ⟨S, hS, r, hr, h⟩ := slides_near hτ₀ hη
  refine ⟨S, hS, r, hr, fun θ φ κ τ k hθ hκ z₀ o o' c₁ ℓ δ t₀ => ?_⟩
  obtain ⟨l₀, hl₀, hc⟩ := Slides.exists_near τ (o' - c₁)
  set c₀ := o' + l₀ with hc₀
  obtain ⟨s, h0, h1, l, hl, h2⟩ := h (τ + κ) hκ t₀ (rot (-φ) (Fi z₀ φ ℓ η c₀ - o) + !₂[0, δ])
  have hl' : rot φ l ∈ latVec θ := by
    have h3 := Blk.rot_mem_latVec φ hl
    rw [hθ, latVec_add_int_mul, show τ + (φ + κ) = τ + κ + φ by ring]
    exact h3
  have hg : o - rot φ l ∈ unitLattice θ o := by
    rw [mem_unitLattice_iff_sub, sub_sub_cancel_left]
    exact neg_mem hl'
  refine ⟨s, o - rot φ l, c₀, h0, h1, ?_, fun x hx => ?_, fun y => ?_⟩
  · rwa [show c₀ - c₁ = o' - c₁ + l₀ by rw [hc₀]; abel]
  · refine add_mem_unitLattice hg ?_
    have h3 : x - c₀ ∈ latVec τ := by
      rw [show x - c₀ = x - o' - l₀ by rw [hc₀]; abel]
      exact sub_mem (mem_unitLattice_iff_sub.1 hx) hl₀
    rw [hθ, latVec_add_int_mul]
    exact Blk.rot_mem_latVec _ h3
  · have a1 : rot φ !₂[s, 0] = s • e φ := by
      rw [rot_comb]
      simp
    have a2 : rot φ !₂[0, δ] = δ • e (φ + π / 2) := by
      rw [rot_comb]
      simp
    have e1 : mo (o - rot φ l) (φ + κ) c₀ y + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2) =
        rot φ (!₂[s, 0] - (rot (-φ) (Fi z₀ φ ℓ η c₀ - o) + !₂[0, δ]) - l) + rot φ (rot κ (y - c₀) - (y - c₀)) := by
      rw [E99Hoop.rot_sub φ, E99Hoop.rot_sub φ, E99Hoop.rot_sub φ, E99Hoop.rot_add φ, rot_rot_neg, rot_rot, a1, a2, mo, Fi_sub z₀ φ ℓ η y c₀]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rot, norm_rot]
    exact add_le_add h2 (norm_rot_sub_le _ _)
def upD (Q : Cut) (d : R2d) (η : ℝ) : Set R2d :=
  {z | (∃ a ∈ Q.lat, Q.c < Q.lv a ∧ z ∈ Q.D d a) ∧ |Q.ps z| ≤ Q.ℓ / 2 + 4 ∧ Q.lv z ≤ 9 * √η}
theorem sqrt_facts {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 1024) : 0 < √η ∧ 32 * η ≤ √η ∧ √η ≤ 1 / 32 ∧ √η ^ 2 = η := by
  have h2 := Real.sqrt_pos.2 h0
  have h3 := Real.sq_sqrt h0.le
  have h4 : √η ≤ 1 / 32 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
    linarith
  exact ⟨h2, by nlinarith, h4, h3⟩
theorem pieceBad_subset {Q : Cut} {d : R2d} {τ κ η T s : ℝ} {o' g c₀ : R2d} {V₀ : Finset R2d} {V : Finset R2d} (hσ0 : 0 ≤ Q.σ) (hσ : Q.σ ≤ η) (hη0 : 0 < η)
    (hη : η ≤ 1 / 1024) (hc : Q.c ≤ -1) (hlat : ∀ x ∈ unitLattice τ o', mo g (Q.φ + κ) c₀ x ∈ Q.lat)
    (herr : ∀ y : R2d, s - 4 ≤ y 0 → y 0 ≤ s + Q.ℓ + 4 → -(T + 4) ≤ y 1 → y 1 ≤ 1 →
      ‖mo g (Q.φ + κ) c₀ y + s • e Q.φ - Fi Q.z₀ Q.φ Q.ℓ η y - (8 * √η) • e (Q.φ + π / 2)‖ ≤ 22 * η)
    (hV : ∀ p ∈ V, ∃ q ∈ V₀, p = F Q.z₀ Q.φ Q.ℓ η q) (hV₀ : ∀ q ∈ V₀, Q.Above q) :
    pieceBad τ o' (rot (-(Q.φ + κ)) '' dT Q.θ d) V Q.ℓ T s ⊆ mo g (Q.φ + κ) c₀ ⁻¹' upD Q d η := by
  obtain ⟨r0, r1, r2, r3⟩ := sqrt_facts hη0 hη
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩, x, hx, hzx, hcase⟩
  set G := mo g (Q.φ + κ) c₀ with hG
  have hD : G z ∈ Q.D d (G x) := by
    rw [mem_D_iff, hG, mo_sub]
    rwa [mem_rot_image, neg_neg] at hzx
  have hd1 : ‖z - x‖ ≤ 1 := by
    have h5 := Cut.dist_le_of_mem_D hD
    rwa [dist_eq_norm, hG, mo_sub, norm_rot] at h5
  have k0 := abs_le.1 ((Slides.abs_coord_le (z - x) 0).trans hd1)
  have k1 := abs_le.1 ((Slides.abs_coord_le (z - x) 1).trans hd1)
  rw [PiLp.sub_apply] at k0 k1
  have hex := herr x (by linarith [k0.2]) (by linarith [k0.1]) (by linarith [k1.2]) (by linarith [k1.1])
  have hez := herr z (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨cx1, -⟩ := coords hex
  obtain ⟨cz1, cz0⟩ := coords hez
  have cx1 := abs_le.1 cx1
  have cz1 := abs_le.1 cz1
  have cz0 := abs_le.1 cz0
  refine ⟨⟨G x, hlat x hx, ?_, hD⟩, ?_, ?_⟩
  · rcases hcase with h | ⟨p, hp, hxp⟩
    · change Q.c < lvl Q.z₀ Q.φ (G x)
      linarith [cx1.1]
    · by_contra hlow
      obtain ⟨q, hq, rfl⟩ := hV p hp
      have h5 := (hV₀ q hq).one_le_dist (v := s • e Q.φ) (δ := 8 * √η) (ρ := 22 * η) (y := Fi Q.z₀ Q.φ Q.ℓ η x) (hlat x hx) (not_lt.1 hlow) (by positivity)
        (by linarith) hex (room_six hσ0 hσ hη (by rw [mul_pow, r3]; norm_num))
      rw [← dist_F Q.z₀ Q.φ Q.ℓ η, F_Fi, F_add, dist_comm] at h5
      linarith
  · change |pos Q.z₀ Q.φ (G z)| ≤ Q.ℓ / 2 + 4
    exact abs_le.2 ⟨by linarith [cz0.1], by linarith [cz0.2]⟩
  · change lvl Q.z₀ Q.φ (G z) ≤ _
    linarith [cz1.2]
theorem upD_null (Q : Cut) (d : R2d) (η : ℝ) : volume (upD Q d η ∩ Q.lowD d) = 0 := by
  have hsub : upD Q d η ∩ Q.lowD d ⊆ ⋃ a ∈ Q.lat, ⋃ b ∈ {b ∈ Q.lat | b ≠ a}, Q.D d a ∩ Q.D d b := by
    rintro z ⟨⟨⟨a, ha, hac, hza⟩, -⟩, hz⟩
    obtain ⟨b, ⟨hb, hbc⟩, hzb⟩ := Set.mem_iUnion₂.1 hz
    refine Set.mem_biUnion ha (Set.mem_biUnion (show b ∈ {b ∈ Q.lat | b ≠ a} from ⟨hb, ?_⟩) ⟨hza, hzb⟩)
    rintro rfl
    exact absurd hac (not_lt.2 hbc)
  refine measure_mono_null hsub ?_
  have hct := countable_unitLattice Q.θ Q.o
  rw [measure_biUnion_null_iff hct]
  intro a ha
  rw [measure_biUnion_null_iff (hct.mono (fun _ h => h.1 : {b | b ∈ Q.lat ∧ b ≠ a} ⊆ Q.lat))]
  rintro b ⟨hb, hba⟩
  exact Cut.aedisjoint_D ha hb hba.symm
theorem upD_le {Q : Cut} {Y : Finset R2d} {d : R2d} {η ca : ℝ} (hℓ : 1 ≤ Q.ℓ) (hη0 : 0 < η) (hη : η ≤ 1 / 1024) (hca : ca + 20 ≤ Q.c) (hc : Q.c ≤ -1)
    (hin : slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) ca (-η) ⊆ hull Y) :
    volume (upD Q d η) ≠ ⊤ ∧ volume.real (upD Q d η) ≤
      volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d) + (8 * (-ca + 2) + 10 * √η * Q.ℓ) := by
  obtain ⟨r0, r1, r2, r3⟩ := sqrt_facts hη0 hη
  set M := {z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d with hM
  set E₁ := {z | (Q.ℓ / 2 ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2 + 4) ∧ ca ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 1} with hE₁
  set E₂ := {z | (-(Q.ℓ / 2 + 4) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ -(Q.ℓ / 2)) ∧ ca ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 1} with hE₂
  set E₃ := {z | (-(Q.ℓ / 2) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2) ∧ -η ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 9 * √η} with hE₃
  have v1 : volume E₁ = ENNReal.ofReal ((1 - ca) * (Q.ℓ / 2 + 4 - Q.ℓ / 2)) := rect_area _ _ (by linarith) (by linarith)
  have v2 : volume E₂ = ENNReal.ofReal ((1 - ca) * (-(Q.ℓ / 2) - -(Q.ℓ / 2 + 4))) := rect_area _ _ (by linarith) (by linarith)
  have v3 : volume E₃ = ENNReal.ofReal ((9 * √η - -η) * (Q.ℓ / 2 - -(Q.ℓ / 2))) := rect_area _ _ (by linarith) (by linarith)
  have f1 : volume E₁ ≠ ⊤ := by rw [v1]; exact ENNReal.ofReal_ne_top
  have f2 : volume E₂ ≠ ⊤ := by rw [v2]; exact ENNReal.ofReal_ne_top
  have f3 : volume E₃ ≠ ⊤ := by rw [v3]; exact ENNReal.ofReal_ne_top
  have fM : volume M ≠ ⊤ := ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono fun z hz => hz.1.1)
  have w1 : volume.real E₁ = (1 - ca) * 4 := by
    rw [measureReal_def, v1, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have w2 : volume.real E₂ = (1 - ca) * 4 := by
    rw [measureReal_def, v2, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have w3 : volume.real E₃ = (9 * √η + η) * Q.ℓ := by
    rw [measureReal_def, v3, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have f4 : volume (E₁ ∪ (E₂ ∪ E₃)) ≠ ⊤ := measure_union_ne_top f1 (measure_union_ne_top f2 f3)
  have f5 : volume (M ∪ (E₁ ∪ (E₂ ∪ E₃))) ≠ ⊤ := measure_union_ne_top fM f4
  have f6 : volume (upD Q d η ∩ Q.lowD d) ≠ ⊤ := by rw [upD_null]; exact ENNReal.zero_ne_top
  have hsub : upD Q d η ⊆ (upD Q d η ∩ Q.lowD d) ∪ (M ∪ (E₁ ∪ (E₂ ∪ E₃))) := by
    intro z hz
    by_cases hzL : z ∈ Q.lowD d
    · exact Or.inl ⟨hz, hzL⟩
    obtain ⟨⟨a, -, hac, hza⟩, h1, h2⟩ := hz
    have h1 := abs_le.1 h1
    have h3 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ z a)).1
    have h4 := Cut.dist_le_of_mem_D hza
    have h5 : Q.c - 1 ≤ lvl Q.z₀ Q.φ z := by
      change Q.c < lvl Q.z₀ Q.φ a at hac
      linarith
    have h6 : lvl Q.z₀ Q.φ z ≤ 9 * √η := h2
    refine Or.inr ?_
    rcases le_or_gt (Q.ℓ / 2) (pos Q.z₀ Q.φ z) with k1 | k1
    · exact Or.inr (Or.inl ⟨⟨k1, h1.2⟩, by linarith, by linarith⟩)
    rcases le_or_gt (pos Q.z₀ Q.φ z) (-(Q.ℓ / 2)) with k2 | k2
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h1.1, k2⟩, by linarith, by linarith⟩))
    rcases le_or_gt (-η) (lvl Q.z₀ Q.φ z) with k3 | k3
    · exact Or.inr (Or.inr (Or.inr ⟨⟨k2.le, k1.le⟩, k3, h6⟩))
    · refine Or.inl ⟨⟨hin (mem_slab.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, k3.le⟩), abs_le.2 ⟨k2.le, k1.le⟩, ?_⟩, hzL⟩
      change Q.c - 10 ≤ lvl Q.z₀ Q.φ z
      linarith
  refine ⟨ne_top_of_le_ne_top (measure_union_ne_top f6 f5) (measure_mono hsub), ?_⟩
  have a0 := measureReal_mono (μ := volume) hsub (measure_union_ne_top f6 f5)
  have a1 := measureReal_union_le (μ := volume) (upD Q d η ∩ Q.lowD d) (M ∪ (E₁ ∪ (E₂ ∪ E₃)))
  have a2 := measureReal_union_le (μ := volume) M (E₁ ∪ (E₂ ∪ E₃))
  have a3 := measureReal_union_le (μ := volume) E₁ (E₂ ∪ E₃)
  have a4 := measureReal_union_le (μ := volume) E₂ E₃
  have a5 : volume.real (upD Q d η ∩ Q.lowD d) = 0 := by rw [measureReal_def, upD_null, ENNReal.toReal_zero]
  rw [a5] at a1
  rw [w1] at a3
  rw [w2, w3] at a4
  have a6 : (9 * √η + η) * Q.ℓ ≤ 10 * √η * Q.ℓ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith
theorem pieceBad_le {Q : Cut} {Y : Finset R2d} {d : R2d} {τ κ η T s ca : ℝ} {o' g c₀ : R2d} {V₀ V : Finset R2d} (hℓ : 1 ≤ Q.ℓ) (hσ0 : 0 ≤ Q.σ) (hσ : Q.σ ≤ η)
    (hη0 : 0 < η) (hη : η ≤ 1 / 1024) (hca : ca + 20 ≤ Q.c) (hc : Q.c ≤ -1) (hin : slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) ca (-η) ⊆ hull Y)
    (hlat : ∀ x ∈ unitLattice τ o', mo g (Q.φ + κ) c₀ x ∈ Q.lat)
    (herr : ∀ y : R2d, s - 4 ≤ y 0 → y 0 ≤ s + Q.ℓ + 4 → -(T + 4) ≤ y 1 → y 1 ≤ 1 →
      ‖mo g (Q.φ + κ) c₀ y + s • e Q.φ - Fi Q.z₀ Q.φ Q.ℓ η y - (8 * √η) • e (Q.φ + π / 2)‖ ≤ 22 * η)
    (hV : ∀ p ∈ V, ∃ q ∈ V₀, p = F Q.z₀ Q.φ Q.ℓ η q) (hV₀ : ∀ q ∈ V₀, Q.Above q) :
    volume.real (pieceBad τ o' (rot (-(Q.φ + κ)) '' dT Q.θ d) V Q.ℓ T s) ≤
      volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d) + (8 * (-ca + 2) + 10 * √η * Q.ℓ) := by
  obtain ⟨h1, h2⟩ := upD_le (d := d) hℓ hη0 hη hca hc hin
  refine le_trans ?_ h2
  have h3 := measureReal_mono (μ := volume) (pieceBad_subset (d := d) hσ0 hσ hη0 hη hc hlat herr hV hV₀) (by rwa [vol_mo_preimage])
  rwa [measureReal_def, measureReal_def, vol_mo_preimage] at h3
end Pb
end
end Rim
end E99Hoop
end

section -- E99Hoop.Zigzag.CopySite
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Cp
noncomputable section
theorem cross_sub_le {d : R2d} (hd : ‖d‖ = 1) (α x : ℝ) : |cross d (e (α + x)) - cross d (e α)| ≤ |x| := by
  have h1 : cross d (e (α + x)) - cross d (e α) = inner ℝ (J d) (rot x (e α) - e α) := by
    rw [rot_e, inner_sub_right, inner_J_left, inner_J_left]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_J, hd, one_mul]
  have h2 := norm_rot_sub_le x (e α)
  rwa [norm_e, mul_one] at h2
theorem far_turn {θ : ℝ} {d : R2d} (h : Far θ d) (Q : Cut) (hx : |Q.θ - θ| ≤ 1 / 40) (k : ℕ) :
    |cross d (e (Q.θ + k * (π / 3))) - cross d (e (θ + k * (π / 3)))| ≤ 1 / 40 := by
  have h1 := cross_sub_le h.1 (θ + k * (π / 3)) (Q.θ - θ)
  rw [show θ + k * (π / 3) + (Q.θ - θ) = Q.θ + k * (π / 3) by ring] at h1
  exact h1.trans hx
theorem far_skew {θ : ℝ} {d : R2d} (h : Far θ d) (Q : Cut) (hx : |Q.θ - θ| ≤ 1 / 40) : Q.Skew d := by
  refine ⟨h.1, fun k => ?_⟩
  have h1 := far_turn h Q hx k
  have h2 := h.2 k
  have h3 := abs_sub_abs_le_abs_sub (cross d (e (θ + k * (π / 3)))) (cross d (e (Q.θ + k * (π / 3))))
  rw [abs_sub_comm] at h3
  linarith
theorem far_tile {θ : ℝ} {d : R2d} (h : Far θ d) : Exchange.Tile θ (cellD θ d) := by
  refine Exchange.tile_dT θ d fun k h0 => ?_
  have h1 := h.2 k
  rw [h0, abs_zero] at h1
  norm_num at h1
theorem mul_neg_iff_near {a b a' b' : ℝ} (ha : 1 / 8 ≤ |a|) (hb : 1 / 8 ≤ |b|) (h1 : |a' - a| ≤ 1 / 40) (h2 : |b' - b| ≤ 1 / 40) :
    a * b < 0 ↔ a' * b' < 0 := by
  rw [abs_le] at h1 h2
  rw [mul_neg_iff, mul_neg_iff]
  rcases le_abs.1 ha with ha | ha <;> rcases le_abs.1 hb with hb | hb
  · constructor <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> exfalso <;> linarith
  · constructor <;> intro _ <;> left <;> constructor <;> linarith
  · constructor <;> intro _ <;> right <;> constructor <;> linarith
  · constructor <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> exfalso <;> linarith
theorem far_D_turn {θ : ℝ} {d : R2d} (h : Far θ d) (Q : Cut) (hx : |Q.θ - θ| ≤ 1 / 40) (a : R2d) : Q.D (rot (Q.θ - θ) d) a ⊆ Q.D d a := by
  intro z hz
  obtain ⟨k, hk, hz⟩ := Cut.mem_D.1 hz
  refine Cut.mem_D.2 ⟨k, ?_, hz⟩
  have he : ∀ j : ℕ, cross (rot (Q.θ - θ) d) (e (Q.θ + j * (π / 3))) = cross d (e (θ + j * (π / 3))) := fun j => by
    have h1 := Exchange.DTile.cross_dir_rot θ (Q.θ - θ) d j
    rwa [show θ + (Q.θ - θ) = Q.θ by ring] at h1
  rw [Cut.mid_iff, he, he] at hk
  rw [Cut.mid_iff]
  exact (mul_neg_iff_near (h.2 k) (h.2 (k + 1)) (far_turn h Q hx k) (far_turn h Q hx (k + 1))).1 hk
structure Side (Q : Cut) (θ : ℝ) (q v : R2d) (V : Finset R2d) (δ ρ r : ℝ) : Prop where
  z₀ : Q.z₀ = 0
  small : |Q.θ - θ| ≤ 1 / 40
  site : q ∈ latVec θ
  near : ∀ z : R2d, ‖z - v‖ ≤ r → ‖Exchange.Blk.mo Q.o (Q.θ - θ) q z - z - (δ • e (Q.φ + π / 2) - v)‖ ≤ ρ
  above : ∀ w ∈ V, Q.Above w
  δ0 : 0 ≤ δ
  ρ2 : ρ ≤ 2
  room : (1 + Q.σ + ρ) ^ 2 ≤ 1 + δ ^ 2
theorem Side.mem_lat {Q : Cut} {θ : ℝ} {q v : R2d} {V : Finset R2d} {δ ρ r : ℝ} (h : Side Q θ q v V δ ρ r) {s : R2d} (hs : s ∈ unitLattice θ 0) :
    Exchange.Blk.mo Q.o (Q.θ - θ) q s ∈ Q.lat := by
  have h1 : s - q ∈ latVec θ := by
    have h2 := mem_unitLattice_iff_sub.1 hs
    rw [sub_zero] at h2
    exact sub_mem h2 h.site
  have h3 := Exchange.Blk.rot_mem_latVec (Q.θ - θ) h1
  rw [show θ + (Q.θ - θ) = Q.θ by ring] at h3
  rw [Exchange.Blk.mo, Cut.lat, mem_unitLattice_iff_sub, add_sub_cancel_left]
  exact h3
theorem Side.key {Q : Cut} {θ : ℝ} {q v : R2d} {V : Finset R2d} {δ ρ r : ℝ} (h : Side Q θ q v V δ ρ r) {d : R2d} (hd : Far θ d) {z : R2d} (hz : ‖z - v‖ + 1 ≤ r)
    {k : ℝ} (hk : Q.c + ρ ≤ -k)
    (hbad : ∀ s ∈ unitLattice θ 0, Q.lv (s - v) ≤ -k → (∀ w ∈ V, 1 ≤ dist s (w + v)) → z - s ∉ cellD θ d) :
    ∃ a ∈ Q.lat, Q.c < Q.lv a ∧ Exchange.Blk.mo Q.o (Q.θ - θ) q z ∈ Q.D d a := by
  obtain ⟨s, hs, hzs⟩ := (far_tile hd).cover 0 z
  have hzs1 : ‖z - s‖ ≤ 1 := (far_tile hd).small _ hzs
  have hsr : ‖s - v‖ ≤ r := by
    have h1 : s - v = (z - v) - (z - s) := by abel
    rw [h1]
    exact (norm_sub_le _ _).trans (by linarith)
  set a := Exchange.Blk.mo Q.o (Q.θ - θ) q s with ha
  have hn := h.near s hsr
  rw [← ha] at hn
  refine ⟨a, h.mem_lat hs, ?_, far_D_turn hd Q h.small a (Exchange.Mv.mo_mem_D Q hzs)⟩
  by_contra hlow
  rw [not_lt] at hlow
  have hn1 : ‖e (Q.φ + π / 2)‖ = 1 := norm_e _
  refine hbad s hs ?_ (fun w hw => ?_) hzs
  ·
    have h1 : Q.lv (s - v) - Q.lv a = -δ - inner ℝ (a - s - (δ • e (Q.φ + π / 2) - v)) (e (Q.φ + π / 2)) := by
      change lvl Q.z₀ Q.φ _ - lvl Q.z₀ Q.φ _ = _
      rw [lvl_sub]
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1]
      ring
    have h2 := (abs_real_inner_le_norm (a - s - (δ • e (Q.φ + π / 2) - v)) (e (Q.φ + π / 2)))
    rw [hn1, mul_one] at h2
    have h3 := (abs_le.1 (h2.trans hn)).1
    have h4 := h.δ0
    linarith
  · rw [dist_comm]
    refine (h.above w hw).one_le_dist (a := a) (δ := δ) (ρ := ρ) (h.mem_lat hs) hlow h.δ0 h.ρ2 ?_ h.room
    rw [show a + v - s - δ • e (Q.φ + π / 2) = a - s - (δ • e (Q.φ + π / 2) - v) by abel]
    exact hn
end
end Cp
end Zigzag
end E99Hoop
end

section -- E99Hoop.Zigzag.GeomBase
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Ge
noncomputable section
def bx (v : R2d) (φ a b c d : ℝ) : Set R2d := {z | (a ≤ pos v φ z ∧ pos v φ z ≤ b) ∧ c ≤ lvl v φ z ∧ lvl v φ z ≤ d}
theorem vol_bx (v : R2d) (φ : ℝ) {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) : volume (bx v φ a b c d) = ENNReal.ofReal ((d - c) * (b - a)) :=
  rect_area v φ h h'
theorem slab_eq (v : R2d) (φ l c d : ℝ) : slab v φ l c d = bx v φ (-l) l c d := by
  ext z
  rw [mem_slab, abs_le]
  rfl
theorem pos_shift (v c : R2d) (φ : ℝ) (z : R2d) : pos v φ z = pos c φ z - pos c φ v := by
  rw [Price.pos_eq, Price.pos_eq, Price.pos_eq]; ring
theorem lvl_shift (v c : R2d) (φ : ℝ) (z : R2d) : lvl v φ z = lvl c φ z - lvl c φ v := by
  rw [Price.lvl_eq, Price.lvl_eq, Price.lvl_eq]; ring
theorem pos_add_self (v : R2d) (φ : ℝ) (z : R2d) : pos v φ (z + v) = pos 0 φ z := by
  rw [pos, pos, add_sub_cancel_right, sub_zero]
theorem lvl_add_self (v : R2d) (φ : ℝ) (z : R2d) : lvl v φ (z + v) = lvl 0 φ z := by
  rw [lvl, lvl, add_sub_cancel_right, sub_zero]
theorem site_height {p : R2d} (hp : p ∈ unitLattice 0 0) : ∃ n : ℤ, p 1 = n * (√3 / 2) := by
  obtain ⟨a, b, rfl⟩ := mem_unitLattice.1 hp
  exact ⟨b, by simp⟩
theorem site_above {p : R2d} (hp : p ∈ unitLattice 0 0) (h : 0 < p 1) : √3 / 2 ≤ p 1 := by
  obtain ⟨n, hn⟩ := site_height hp
  have h3 : 0 < √3 / 2 := by positivity
  rw [hn] at h ⊢
  have h1 : 0 < (n : ℝ) := pos_of_mul_pos_left h h3.le
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < n)
  nlinarith
theorem abs_sin_le (k : ℕ) : |Real.sin (0 + k * (π / 3))| ≤ √3 / 2 := by
  have h1 : Real.sin (3 * (0 + k * (π / 3))) = 0 := by
    rw [show 3 * (0 + (k : ℝ) * (π / 3)) = k * π by ring, Real.sin_nat_mul_pi]
  rw [Real.sin_three_mul] at h1
  set s := Real.sin (0 + k * (π / 3)) with hs
  have h2 : s * (3 - 4 * s ^ 2) = 0 := by linarith
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rcases mul_eq_zero.1 h2 with h | h
  · rw [h, zero_pow two_ne_zero]; positivity
  · nlinarith
theorem exists_low_tile : ∃ P₀, Exchange.Tile 0 P₀ ∧ ∀ z ∈ P₀, |z 1| ≤ √3 / 2 := by
  obtain ⟨d, hd, -⟩ := exists_skew ∅ ⟨0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨Exchange.dT 0 d, Exchange.tile_of_skew hd, fun z hz => ?_⟩
  obtain ⟨k, -, hz⟩ := hz
  have hc : Convex ℝ {z : R2d | |z 1| ≤ √3 / 2} := by
    intro x hx y hy a b ha hb hab
    have hx' : |x 1| ≤ √3 / 2 := hx
    have hy' : |y 1| ≤ √3 / 2 := hy
    change |(a • x + b • y : R2d) 1| ≤ √3 / 2
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [abs_le] at hx' hy' ⊢
    constructor <;> nlinarith
  refine convexHull_min ?_ hc hz
  rintro x (rfl | rfl | rfl)
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]; positivity
  · simpa [nbr] using abs_sin_le k
  · simpa [nbr] using abs_sin_le (k + 1)
end
end Ge
end Zigzag
end E99Hoop
end

section -- E99Hoop.Exchange.FiniteStep
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
noncomputable section
theorem WindowStep.mono {A : Finset R2d} {o : R2d} {x ρ h S S' θ c : ℝ} (H : WindowStep A o x ρ h S θ c) (hS : S ≤ S') : WindowStep A o x ρ h S' θ c := by
  obtain ⟨t, H⟩ := H
  refine ⟨t, fun o₀ d h1 h2 => ?_⟩
  obtain ⟨K, Kb, G, k1, k2, k3, k4⟩ := H o₀ d h1 h2
  exact ⟨K, Kb, G, k1, k2, fun p hp => ⟨(k3 p hp).1.trans (by linarith), (k3 p hp).2⟩, k4⟩
theorem windows_apart {x x' r r' : ℝ} (hr : 0 < r ∧ 0 < x - r / 2 ∧ x + r / 2 < 2 * π) (hr' : 0 < r' ∧ 0 < x' - r' / 2 ∧ x' + r' / 2 < 2 * π)
    (hd : Disjoint (Set.Icc (x - r / 2) (x + r / 2)) (Set.Icc (x' - r' / 2) (x' + r' / 2))) (m : ℤ) : (r + r') / 2 ≤ |x - x' - 2 * π * m| := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h1', h2', h3'⟩ := hr'
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  · rw [hm, Int.cast_zero, mul_zero, sub_zero]
    by_contra h4
    rw [not_le, abs_lt] at h4
    exact Set.disjoint_left.1 hd (show max (x - r / 2) (x' - r' / 2) ∈ Set.Icc _ _ from ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩)
      ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
  · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    refine le_trans ?_ (neg_le_abs _)
    nlinarith
open Classical in
theorem exists_finite {N : ℕ} {B S h η β : ℝ} (hN : 4 ≤ N) (hB : 0 ≤ B) (hS : 0 ≤ S) (hh : 0 < h) (hh8 : h ≤ 1 / 8) (hη : 0 < η) (hη1 : η ≤ 1 / 8)
    (hβ : 0 < β) {M : ℕ} (x r : Fin M → ℝ) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π) (hr10 : ∀ l, r l ≤ h / 10)
    (hd : Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) :
    ∃ D₁ : ℝ, 400 ≤ D₁ ∧ ∀ (n : ℕ) (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α φ : ℤ → ℝ) (o : R2d) (𝒯 : Finset (Finset R2d)), Hoop A k v →
      Erdos99Lean.IsOptimal n A → IsDelaunay A 𝒯 → IsAngles k v α → RoundAt A o → IsPolar A v α o φ → Blocks A v α N B η β →
      D₁ ≤ Metric.diam (A : Set R2d) → ∀ (θ : ℝ) (Q : ℕ), 0 < Q → ∀ (c : ℕ → ℝ) (g : ℕ → Prop), (∀ q, 0 ≤ c q ∧ c q ≤ 9) → (∀ q < Q, ¬ g q → c q = 9) →
      CellWalls (α 0) θ N Q B η c g → ∀ cl : Fin M → ℝ, (∀ l, WindowStep A o (x l) (r l) h S θ (cl l)) →
      Ex 𝒯 ≤ N * perCell (Metric.diam (A : Set R2d)) N Q * (∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r), c q +
          9 * (((Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q).card : ℝ)) +
        5 * (N + 8) ^ 2 * (2 * π / β + 1) + (∑ l, cl l) * radius A + 1 := by
  choose D₀ hD₀ H using fun l l' => windowRim N B S h hN hB hS hh hh8 (r l) (r l') (hr l).1 (hr10 l) (hr l').1 (hr10 l')
  have hle : ∀ l l', D₀ l l' ≤ 400 + ∑ l, ∑ l', |D₀ l l'| := fun l l' => by
    have h1 := Finset.single_le_sum (f := fun l' => |D₀ l l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l')
    have h2 := Finset.single_le_sum (f := fun l => ∑ l', |D₀ l l'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h3 := le_abs_self (D₀ l l')
    linarith
  have h400 : 400 ≤ 400 + ∑ l, ∑ l', |D₀ l l'| := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨_, h400, fun n A k v α φ o 𝒯 hA hopt h𝒯 hα ho hφ hBl hD θ Q hQ c g hc hc9 hw cl hwin => ?_⟩
  have H' := fun l l' => H l l' A k v α o φ hA hα ho hφ ((hle l l').trans hD)
  choose t ht using hwin
  obtain ⟨d, d0, d1, d2⟩ := exists_generic A θ (Finset.univ.image t)
  have ht' : ∀ l, t l ∈ Finset.univ.image t := fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  choose K Kb G k1 k2 k3 k4 k5 k6 k7 k8 using fun l => ht l 0 d (d1 _ (ht' l)) (d2 _ (ht' l))
  have kap : ∀ l l', l ≠ l' → ∀ p ∈ K l, ∀ q ∈ K l', 1 ≤ dist p q := fun l l' hne p hp q hq =>
    (H' l l' (x l)).2.2.2 (x l') (windows_apart (hr l) (hr l') (hd hne)) p q (k3 l p hp).1 (k3 l p hp).2 (k3 l' q hq).1 (k3 l' q hq).2
  set Jl : Fin M → Finset ℕ := fun l => (Finset.range (k / N)).filter fun j => ∃ m : ℤ, |bd α N j - π / 2 - x l - 2 * π * m| ≤ r l * (1 / 2 - 2 * h) with hJl
  have hJ : ∀ l, (N : ℝ) * (Jl l).card ≤ (G l).card := fun l => by
    have := (H' l l (x l)).2.2.1 (Jl l) (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      exact ⟨Finset.mem_range.1 h1, h2⟩) (G l) (k7 l)
    exact_mod_cast this
  have hb := rim_bound hA hopt h𝒯 hα hφ (h400.trans hD) (tile_of_skew d0) 0 hN hB hη hη1 hβ hBl hQ hc hc9 hw
    (U := (Finset.range Q).filter (farCell (α 0) Q x r))
    (M := (Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q) (In := Finset.univ.biUnion Jl)
    (fun j hj => by
      obtain ⟨c1, c2, c3⟩ := cellOf_spec hα hQ hj
      by_cases h1 : farCell (α 0) Q x r (cellOf α N Q j)
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 c1, h1⟩))
      by_cases h2 : nearCell h (α 0) Q x r (cellOf α N Q j)
      · obtain ⟨l, m, h3⟩ := h2
        exact Or.inl (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, m, h3 _ c2 c3.le⟩⟩)
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 c1, h1, h2⟩)))
    (K := Finset.univ.biUnion K) (Kb := ⋃ l, Kb l)
    (fun p hp q hq hne => by
      obtain ⟨l, -, hp⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hp)
      obtain ⟨l', -, hq⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hq)
      by_cases hl : l = l'
      · subst hl
        exact k1 l p hp q hq hne
      · exact kap l l' hl p hp q hq)
    (fun p hp => by
      obtain ⟨l, -, hp⟩ := Finset.mem_biUnion.1 hp
      exact k2 l p hp)
    (fun j hj hU p p1 p2 p3 p4 q hq => by
      obtain ⟨l, -, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨-, c2, c3⟩ := cellOf_spec hα hQ hj
      exact (H' l l (x l)).1 η hη hη1 j (fun m => (Finset.mem_filter.1 hU).2 _ c2 c3.le l m) p q p1 p2 p3 p4 (k3 l q hq).1 (k3 l q hq).2)
    ((measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun l _ => (k4 l).lt_top)).ne
    (fun z hz y hy hzy ⟨p, hp, hpd⟩ => by
      obtain ⟨l, -, hp⟩ := Finset.mem_biUnion.1 hp
      exact Set.mem_iUnion.2 ⟨l, k5 l z hz y hy hzy ⟨p, hp, hpd⟩⟩)
    (fun z hz y hy hzy hyi j hj _ hdz => by
      obtain ⟨l, -, hj⟩ := Finset.mem_biUnion.1 hj
      obtain ⟨a1, a2⟩ := (H' l l (x l)).2.1 j (Finset.mem_filter.1 hj).2 z hdz
      exact Set.mem_iUnion.2 ⟨l, k6 l z hz y hy hzy hyi a1 a2⟩)
  have s1 : ((Finset.univ.biUnion K).card : ℝ) = ∑ l, ((K l).card : ℝ) := by
    rw [Finset.card_biUnion fun l _ l' _ hne => ?_, Nat.cast_sum]
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    have := kap l l' hne p hp p hp'
    rw [dist_self] at this
    linarith
  have s2 : volume.real (⋃ l, Kb l) ≤ ∑ l, volume.real (Kb l) := measureReal_iUnion_fintype_le _
  have s3 : (N : ℝ) * ((Finset.univ.biUnion Jl).card : ℝ) ≤ ∑ l, ((G l).card : ℝ) := by
    have h1 : ((Finset.univ.biUnion Jl).card : ℝ) ≤ ∑ l, ((Jl l).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => hJ l
  have s4 : ∑ l, volume.real (Kb l) - √3 / 2 * ∑ l, ((K l).card : ℝ) + √3 / 4 * ∑ l, ((G l).card : ℝ) ≤ (∑ l, cl l) * radius A := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => k8 l
  have s5 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ √3 / 4 by positivity)
  rw [s1] at hb
  linarith
end
end E99Hoop.Exchange
end
