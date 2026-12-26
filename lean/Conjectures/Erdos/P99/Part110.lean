import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part084
import Conjectures.Erdos.P99.Part092
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part096
import Conjectures.Erdos.P99.Part098
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part102
import Conjectures.Erdos.P99.Part103
import Conjectures.Erdos.P99.Part104
import Conjectures.Erdos.P99.Part105
import Conjectures.Erdos.P99.Part106
import Conjectures.Erdos.P99.Part107
import Conjectures.Erdos.P99.Part108
import Conjectures.Erdos.P99.Part109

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

section -- E99Hoop.Zigzag.Geom
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
noncomputable section
def SawGeom' : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (P₀ P₁ : Set R2d) (φ φ' ℓ ℓ' k k' R A A' lam lam' : ℝ) (V V' : Finset R2d) (G G' : R2d → Prop),
    Exchange.Tile 0 P₀ → (∀ z ∈ P₀, |z 1| ≤ √3 / 2) → Exchange.Tile τ P₁ → 1 ≤ ℓ → 1 ≤ ℓ' → 0 ≤ R → R + 10 ≤ k → R + 10 ≤ k' → 0 ≤ A → 0 ≤ A' →
    Piece τ P₀ P₁ φ ℓ k R A V G → Piece τ P₀ P₁ φ' ℓ' k' R A' V' G' →
    (∀ p ∈ V, |lvl 0 φ p| ≤ 4 * k - 2) → (∀ p ∈ V', |lvl 0 φ' p| ≤ 4 * k' - 2) →
    0 ≤ lam → 0 ≤ lam' → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * ((A + C * k) / ℓ) + lam' * ((A' + C * k') / ℓ')
namespace Ge
variable {τ : ℝ} {P₀ P₁ : Set R2d}
theorem le_of_large {x y E M₁ : ℝ} (h : ∀ M, 0 < M → M₁ ≤ M → x ≤ y + E / M) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < max 1 (max M₁ (E / ε)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (h _ h1 ((le_max_left _ _).trans (le_max_right _ _))).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ h1]
  have h2 : E / ε ≤ max 1 (max M₁ (E / ε)) := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hε] at h2
  linarith
theorem flat (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁) {K : Kind} (hK : K.Ok τ P₀ P₁)
    (hφ : e (K.φ + π / 2) = e (π / 2)) : eRim τ ≤ (K.A + 48 * K.k) / K.ℓ := by
  have hk := hK.hk
  have hR := hK.hR
  have p0 := hK.p_pos
  have s0 : Real.sin K.φ = 0 := by
    have := congrArg (fun v : R2d => v 0) hφ
    simpa [Real.cos_add_pi_div_two] using this
  have c0 : Real.cos K.φ = 1 := by
    have := congrArg (fun v : R2d => v 1) hφ
    simpa [Real.sin_add_pi_div_two] using this
  set T : ℝ := 4 * K.k + K.R + 3 with hT
  set D₀ : ℝ := T + 3 with hD₀
  refine le_of_large (E := 4 * (4 * 1 + K.p)) (M₁ := 0) fun M hM _ => ?_
  set c : ℤ → Unit → R2d := fun i _ => !₂[(i : ℝ) * M, -D₀] with hc
  have ep : ∀ i z, pos (c i ()) K.φ z = z 0 - i * M := fun i z => by
    rw [Price.pos_eq, s0, c0]
    change (z 0 - i * M) * 1 + _ * 0 = _
    ring
  have el : ∀ i z, lvl (c i ()) K.φ z = z 1 + D₀ := fun i z => by
    rw [Price.lvl_eq, s0, c0]
    change _ * 0 + (z 1 - -D₀) * 1 = _
    ring
  have hS : Sides (fun z => z 1 + D₀) (fun _ : Unit => K) (fun _ => M) c 1 M 0 (D₀ + T + 2) := by
    refine ⟨fun p q => ?_, fun p hp => ?_, fun p hp => ?_, by linarith, zero_le_one, fun _ => hM.le, hM, le_rfl, fun i _ z _ => (el i z).symm, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_right_eq_sub, ← PiLp.sub_apply, dist_eq_norm]
      exact (LatK.abs_coord_le (p - q)).2
    · linarith
    · linarith
    · rintro i u i' u' z ⟨⟨a1, a2⟩, -⟩ ⟨⟨b1, b2⟩, -⟩
      rw [ep] at a1 a2 b1 b2
      have d1 : (i : ℝ) * M < (i' + 1) * M := by linarith
      have d2 : (i' : ℝ) * M < (i + 1) * M := by linarith
      have d3 : i < i' + 1 := by exact_mod_cast lt_of_mul_lt_mul_right d1 hM.le
      have d4 : i' < i + 1 := by exact_mod_cast lt_of_mul_lt_mul_right d2 hM.le
      exact ⟨by omega, rfl⟩
    · rintro i u z ⟨-, a3⟩
      rw [el, abs_le] at a3
      constructor <;> linarith [a3.1, a3.2]
    · intro z hz
      have f1 := (le_div_iff₀ hM).1 (Int.floor_le (z 0 / M))
      have f2 := (div_lt_iff₀ hM).1 (Int.lt_floor_add_one (z 0 / M))
      refine ⟨⌊z 0 / M⌋, (), ?_⟩
      rw [ep, el]
      exact ⟨⟨by linarith, by linarith⟩, hz.trans (by norm_num)⟩
    · intro i u
      change |(i : ℝ) * M - i * M| ≤ 0
      rw [sub_self, abs_zero]
  have main := hS.eRim_le h0 hP h1 fun _ => hK
  rw [Fintype.sum_unique, add_div, mul_div_cancel_left₀ _ hM.ne'] at main
  exact main
theorem zig (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁) {K₁ K₂ : Kind} (hK₁ : K₁.Ok τ P₀ P₁) (hK₂ : K₂.Ok τ P₀ P₁)
    {lam lam' : ℝ} (hl : 0 < lam) (hl' : 0 < lam') (hs : lam * Real.sin K₁.φ + lam' * Real.sin K₂.φ = 0) (hc : lam * Real.cos K₁.φ + lam' * Real.cos K₂.φ = 1)
    (hS : 0 < Real.sin (K₂.φ - K₁.φ)) : eRim τ ≤ lam * ((K₁.A + 48 * K₁.k) / K₁.ℓ) + lam' * ((K₂.A + 48 * K₂.k) / K₂.ℓ) := by
  set K : Bool → Kind := fun b => bif b then K₁ else K₂ with hKdef
  have hK : ∀ b, (K b).Ok τ P₀ P₁ := by rintro (_ | _); exacts [hK₂, hK₁]
  have a1 := hK₁.hk; have a2 := hK₁.hR; have a3 := hK₂.hk; have a4 := hK₂.hR
  have p1 := hK₁.p_pos; have p2 := hK₂.p_pos
  set S := Real.sin (K₂.φ - K₁.φ) with hSdef
  set L : ℝ := (4 * K₁.k + K₁.R + 3) + (4 * K₂.k + K₂.R + 3) with hL
  have L0 : 2 ≤ L := by linarith
  set m : ℝ := 3 * L / S with hm
  have m0 : 0 ≤ m := by positivity
  refine le_of_large (E := 4 * (4 * m + K₁.p) + 4 * (4 * m + K₂.p)) (M₁ := (2 * L + 1) / (lam * S) + (2 * L + 1) / (lam' * S)) fun M hM hMl => ?_
  set Q : ZD := ⟨K₁.φ, K₂.φ, lam, lam', M, 5 + (lam + lam') * (L + 1)⟩ with hQ
  have ok : Q.Ok := ⟨hs, hc, hS, hl, hl', hM⟩
  have b1 : 0 < (2 * L + 1) / (lam * S) := by positivity
  have b2 : 0 < (2 * L + 1) / (lam' * S) := by positivity
  have hα : 2 * L < Q.α := by
    have : (2 * L + 1) / (lam * S) ≤ M := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    change 2 * L < M * lam * S
    linarith
  have hβ : 2 * L < Q.β := by
    have : (2 * L + 1) / (lam' * S) ≤ M := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    change 2 * L < M * lam' * S
    linarith
  have hSd := ZD.sides ok (K := K) rfl rfl (L := L) (m := m) L0 (by rintro (_ | _) <;> simp only [hKdef, cond_true, cond_false] <;> linarith)
    (mul_div_cancel₀ _ hS.ne') hα hβ le_rfl
  have main := hSd.eRim_le h0 hP h1 hK
  rw [Fintype.sum_bool] at main
  refine main.trans (le_of_eq ?_)
  change (M * lam * ((K₁.A + 48 * K₁.k) / K₁.ℓ) + 4 * (4 * m + K₁.p) + (M * lam' * ((K₂.A + 48 * K₂.k) / K₂.ℓ) + 4 * (4 * m + K₂.p))) / M = _
  field_simp
  ring
end Ge
open Ge
theorem sawGeom' : SawGeom' := by
  refine ⟨48, by norm_num, ?_⟩
  intro τ P₀ P₁ φ φ' ℓ ℓ' k k' R A A' lam lam' V V' G G' h0 hP h1 hℓ hℓ' hR hk hk' hA hA' p p' lo lo' hl hl' hsum
  set K₁ : Kind := ⟨φ, ℓ, k, R, A, V, G⟩ with e1
  set K₂ : Kind := ⟨φ', ℓ', k', R, A', V', G'⟩ with e2
  have o1 : K₁.Ok τ P₀ P₁ := ⟨p, lo, hℓ, hR, hk, hA⟩
  have o2 : K₂.Ok τ P₀ P₁ := ⟨p', lo', hℓ', hR, hk', hA'⟩
  have hs : lam * Real.sin φ + lam' * Real.sin φ' = 0 := by
    have := congrArg (fun v : R2d => v 0) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add_pi_div_two, Real.cos_pi_div_two] at this
    linarith
  have hc : lam * Real.cos φ + lam' * Real.cos φ' = 1 := by
    have := congrArg (fun v : R2d => v 1) hsum
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two, Real.sin_pi_div_two] using this
  have x1 : 0 ≤ (A + 48 * k) / ℓ := div_nonneg (by linarith) (by linarith)
  have x2 : 0 ≤ (A' + 48 * k') / ℓ' := div_nonneg (by linarith) (by linarith)
  have y1 := mul_nonneg hl x1
  have y2 := mul_nonneg hl' x2
  have dir : ∀ {ψ : ℝ}, Real.sin ψ = 0 → Real.cos ψ = 1 → e (ψ + π / 2) = e (π / 2) := fun a b =>
    ext2 (by simp [Real.cos_add_pi_div_two, a]) (by simp [Real.sin_add_pi_div_two, b])
  have degenerate : (lam = 0 ∨ Real.sin φ = 0) → (lam' = 0 ∨ Real.sin φ' = 0) → eRim τ ≤ lam * ((A + 48 * k) / ℓ) + lam' * ((A' + 48 * k') / ℓ') := by
    intro d1 d2
    by_cases hneg : eRim τ ≤ 0
    · linarith
    rw [not_le] at hneg
    have t1 : lam * Real.cos φ * eRim τ ≤ lam * ((A + 48 * k) / ℓ) := by
      rcases d1 with d | d
      · rw [d]; simp
      · rcases Real.sin_eq_zero_iff_cos_eq.1 d with hc1 | hc1
        · rw [hc1, mul_one]
          exact mul_le_mul_of_nonneg_left (flat h0 hP h1 o1 (dir d hc1)) hl
        · rw [hc1]
          have := mul_nonneg hl hneg.le
          linarith
    have t2 : lam' * Real.cos φ' * eRim τ ≤ lam' * ((A' + 48 * k') / ℓ') := by
      rcases d2 with d | d
      · rw [d]; simp
      · rcases Real.sin_eq_zero_iff_cos_eq.1 d with hc1 | hc1
        · rw [hc1, mul_one]
          exact mul_le_mul_of_nonneg_left (flat h0 hP h1 o2 (dir d hc1)) hl'
        · rw [hc1]
          have := mul_nonneg hl' hneg.le
          linarith
    have t3 : eRim τ = lam * Real.cos φ * eRim τ + lam' * Real.cos φ' * eRim τ := by rw [← add_mul, hc, one_mul]
    linarith
  have s1 : Real.sin φ = -(lam' * Real.sin (φ' - φ)) := by
    rw [Real.sin_sub]
    linear_combination -Real.sin φ * hc + Real.cos φ * hs
  have s2 : Real.sin φ' = lam * Real.sin (φ' - φ) := by
    rw [Real.sin_sub]
    linear_combination -Real.sin φ' * hc + Real.cos φ' * hs
  rcases hl.eq_or_lt with l0 | l0
  · exact degenerate (Or.inl l0.symm) (Or.inr (by rw [s2, ← l0, zero_mul]))
  rcases hl'.eq_or_lt with l0' | l0'
  · exact degenerate (Or.inr (by rw [s1, ← l0', zero_mul, neg_zero])) (Or.inl l0'.symm)
  rcases lt_trichotomy (Real.sin (φ' - φ)) 0 with hS | hS | hS
  · have := zig h0 hP h1 o2 o1 l0' l0 (by linarith) (by linarith) (by
      change 0 < Real.sin (φ - φ')
      rw [← neg_sub φ' φ, Real.sin_neg]
      linarith)
    change eRim τ ≤ lam' * ((A' + 48 * k') / ℓ') + lam * ((A + 48 * k) / ℓ) at this
    linarith
  · exact degenerate (Or.inr (by rw [s1, hS, mul_zero, neg_zero])) (Or.inr (by rw [s2, hS, mul_zero]))
  · exact zig h0 hP h1 o1 o2 l0 l0' hs hc hS
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Block.RimOwnScale
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Rw
open Box Price
open Classical in
def SlabAt (C τ₀ η r R₁ : ℝ) : Prop :=
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ ca cb m θ τ : ℝ) (o : R2d) (n : ℕ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ ℓ → 1 ≤ ℓ → ca + 100 ≤ cb → cb ≤ -1 → -ca ≤ ℓ / 4 → 0 ≤ m →
      (∀ z ∈ hull Y, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ η) →
      slab z₀ φ (ℓ / 2 + 10) ca (-η) ⊆ hull Y →
      Fits (unitLattice θ o) (Y : Set R2d) (slab z₀ φ (ℓ / 2 + 10) ca cb) η m →
      n ≤ (Y.filter fun p => |pos z₀ φ p| ≤ ℓ / 2 ∧ p ∈ frontier (hull Y) ∧ -η ≤ lvl z₀ φ p).card →
      GoodTilt τ → |τ - τ₀| ≤ r → tiltDist (θ - φ) τ ≤ 10 * η / ℓ →
      w τ * ℓ ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) ca η) + C * (√η * ℓ + m / (cb - ca) + -ca + |ℓ - n| + 1)
theorem sum_errors {W E Cs s η ℓ Q L M R ρ : ℝ} (hCs : 0 ≤ Cs) (hR : 0 < R) (hℓ : ℓ = R * ρ) (hℓ0 : 0 < ℓ) (hηs : η ≤ s) (h1 : 1 ≤ s * ℓ) (hQ : Q ≤ s * ℓ)
    (hL : L ≤ s * ℓ) (hE : E ≤ (M + s * ρ) * R) (h : W * ℓ ≤ E + Cs * (s * ℓ + Q + 3 * η * ℓ + L + 1)) : (W - (1 + 7 * Cs) * s) * ρ ≤ M := by
  have h2 : η * ℓ ≤ s * ℓ := mul_le_mul_of_nonneg_right hηs hℓ0.le
  have h3 : Cs * (s * ℓ + Q + 3 * η * ℓ + L + 1) ≤ Cs * (7 * (s * ℓ)) := mul_le_mul_of_nonneg_left (by linarith) hCs
  refine le_of_mul_le_mul_right ?_ hR
  have h4 : (W - (1 + 7 * Cs) * s) * ρ * R = W * ℓ - s * ℓ - Cs * (7 * (s * ℓ)) := by rw [hℓ]; ring
  have h5 : (M + s * ρ) * R = M * R + s * ℓ := by rw [hℓ]; ring
  rw [h4]
  linarith
theorem one_scale {A : Finset R2d} (H : Rim.RimData A) {Cs τ₀ η r₁ R₁ R ρ δ K Kp B₀ M φ φ' β θ τ d p : ℝ} {o x z₀ oL : R2d} {m : ℕ} (hS : SlabAt Cs (-τ₀) η r₁ R₁)
    (hCs : 0 ≤ Cs) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hR : 0 < R) (hρ : 0 < ρ) (g1 : 1000 ≤ R * ρ) (g2 : R₁ ≤ R * ρ) (g3 : 100 ≤ η * (R * ρ)) (hδ : δ ≤ η / 100)
    (f1 : dist z₀ (o + R • x) ≤ δ * (R * ρ)) (f2 : dist (e φ') (e φ) ≤ δ) (f3 : R * tiltDist φ' β ≤ K)
    (f4 : ∀ z ∈ hull A, |pos z₀ φ' z| ≤ R * ρ / 2 + 10 → lvl z₀ φ' z ≤ K * ρ) (f5 : slab z₀ φ' (R * ρ / 2 + 10) (-(R * ρ)) (-(K * ρ)) ⊆ hull A)
    (f6 : |R * ρ - m| ≤ δ * (R * ρ))
    (f7 : (m : ℝ) ≤ {q ∈ (A : Set R2d) | |pos z₀ φ' q| ≤ R * ρ / 2 ∧ q ∈ frontier (hull A) ∧ -(K * ρ) ≤ lvl z₀ φ' q}.ncard)
    (hKρ : K * ρ ≤ η) (fit : Fits (unitLattice d oL) (A : Set R2d) (slab (o + R • x) φ (R * (3 / 5 * ρ)) (R * (-(4 * η) * ρ)) (R * (-(η / 2) * ρ))) η (2 * η * √η * (R * ρ) ^ 2))
    (d1 : R * ρ * tiltDist d p ≤ η) (d2 : R * tiltDist p θ ≤ Kp) (d3 : R * tiltDist τ (β - θ) ≤ B₀) (hsum : ρ * (Kp + K + B₀) ≤ η)
    (hτ : GoodTilt τ) (hττ : tiltDist τ τ₀ ≤ r₁) (hex : exIn H.tri (Box.disk R o x ((1 / 2 + 4 * η) * ρ)) < (M + √η * ρ) * R) :
    (w τ - (1 + 7 * Cs) * √η) * ρ ≤ M := by
  classical
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = R * ρ := ⟨_, rfl⟩
  rw [← hℓ] at g1 g2 g3 f1 f4 f5 f6 f7 fit d1
  have hℓ0 : 0 < ℓ := by linarith
  have hηs : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √η := Real.sqrt_pos.2 hη
  have hηℓ : η * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right hηs hℓ0.le
  have hηℓ1 : η * ℓ ≤ ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hη1 hℓ0.le
    linarith
  obtain ⟨τ', t1, t2, t3, k, t4⟩ := Rim.Fr.exists_frame_tilt hτ hττ
  have hang : tiltDist (d - φ') τ' ≤ 10 * η / ℓ := by
    have h1 := Rim.Fr.frame_dist (β := φ' + π) (θ := d) 0 k t4
    rw [show φ' + π + ((0 : ℤ) : ℝ) * (2 * π) - π = φ' by push_cast; ring] at h1
    rw [h1, le_div_iff₀ hℓ0]
    have h2 := tilt_frame d θ β φ' τ
    have h3 := tiltDist_triangle d p θ
    have h4 : tiltDist d (φ' + π - τ) * ℓ ≤ (tiltDist d p + tiltDist p θ + (tiltDist φ' β + tiltDist τ (β - θ))) * ℓ :=
      mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
    have h5 : (tiltDist d p + tiltDist p θ + (tiltDist φ' β + tiltDist τ (β - θ))) * ℓ =
        ℓ * tiltDist d p + ρ * (R * tiltDist p θ + R * tiltDist φ' β + R * tiltDist τ (β - θ)) := by rw [hℓ]; ring
    have h6 : ρ * (R * tiltDist p θ + R * tiltDist φ' β + R * tiltDist τ (β - θ)) ≤ ρ * (Kp + K + B₀) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
    linarith
  have hfit : Fits (unitLattice d oL) (A : Set R2d) (slab z₀ φ' (ℓ / 2 + 10) (-(3 * η * ℓ)) (-(η * ℓ))) η (2 * η * √η * ℓ ^ 2) := by
    refine fit.mono ((slab_sub hη hη1 g1 hδ f1 f2).trans (slab_mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_))) le_rfl le_rfl <;> (rw [hℓ]; ring)
  have hcard : m ≤ (A.filter fun q => |pos z₀ φ' q| ≤ ℓ / 2 ∧ q ∈ frontier (hull A) ∧ -η ≤ lvl z₀ φ' q).card := by
    have h1 : {q ∈ (A : Set R2d) | |pos z₀ φ' q| ≤ ℓ / 2 ∧ q ∈ frontier (hull A) ∧ -(K * ρ) ≤ lvl z₀ φ' q} ⊆
        ((A.filter fun q => |pos z₀ φ' q| ≤ ℓ / 2 ∧ q ∈ frontier (hull A) ∧ -η ≤ lvl z₀ φ' q : Finset R2d) : Set R2d) := by
      rintro q ⟨q1, q2, q3, q4⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨q1, q2, q3, by linarith⟩)
    have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    exact (by exact_mod_cast f7 : m ≤ _).trans h2
  have key := hS A H.tri z₀ φ' ℓ (-(3 * η * ℓ)) (-(η * ℓ)) (2 * η * √η * ℓ ^ 2) d τ' oL m H.hoop.sep H.del H.adm g2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (fun z hz h => (f4 z hz h).trans hKρ) ((slab_mono le_rfl (by linarith) (by linarith)).trans f5) hfit hcard t1 t2 hang
  rw [t3, neg_neg] at key
  have hsub : exIn H.tri (slab z₀ φ' (ℓ / 2) (-(3 * η * ℓ)) η) ≤ exIn H.tri (Box.disk R o x ((1 / 2 + 4 * η) * ρ)) := by
    refine Rim.exIn_mono' H.del H.adm fun z _ hz => ?_
    have h1 := slab_disk hη g1 hδ f1 hz
    rwa [Box.disk, show R * ((1 / 2 + 4 * η) * ρ) = (1 / 2 + 4 * η) * ℓ by rw [hℓ]; ring]
  refine sum_errors (E := exIn H.tri (slab z₀ φ' (ℓ / 2) (-(3 * η * ℓ)) η)) (η := η) (Q := 2 * η * √η * ℓ ^ 2 / (-(η * ℓ) - -(3 * η * ℓ))) (L := |ℓ - m|) hCs hR hℓ hℓ0 hηs
    (by linarith) (le_of_eq ?_) (f6.trans ?_) (hsub.trans hex.le) key
  · have : -(η * ℓ) - -(3 * η * ℓ) = 2 * (η * ℓ) := by ring
    rw [this]
    field_simp
  · exact mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
theorem scale_ge {S : Runs} {ι : ℝ} {θ τ : ℕ → ℝ} (B : Blk S ι θ) {x : R2d} {Cs τ₀ η r₁ R₁ W B₀ : ℝ} (hS : SlabAt Cs (-τ₀) η r₁ R₁) (hCs : 0 ≤ Cs) (hr : 0 < r₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hx : x ∈ S.G' ι) (hrim : lvl 0 S.φ x = 0)
    (hlat : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, S.R n * ρ * tiltDist (d n) (B.K.dir B.p n) ≤ η) ∧
      FitsSlab S.R S.A S.o η (2 * η * √η) d x S.φ (3 / 5) (-(4 * η)) (-(η / 2)) ρ)
    (hexc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, exIn (S.tri n) (Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * η) * ρ)) <
      (B.μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) + √η * ρ) * S.R n)
    (hθ : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r₁ / 2) (hτ : ∀ n, GoodTilt (τ n)) (hB : ∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) (hW : ∀ᶠ n in atTop, W ≤ w (τ n)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (W - (1 + 7 * Cs) * √η) * ρ ≤ B.μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) := by
  obtain ⟨K, hK, hflat⟩ := flatRim S
  obtain ⟨Kp, hKp⟩ := B.near
  obtain ⟨x1, x2, -, -⟩ := hx
  have hxe := eq_smul_of_lvl hrim
  have small : ∀ u : ℝ, 0 < u → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < u := fun u hu => nhdsWithin_le_nhds (eventually_lt_nhds hu)
  filter_upwards [hlat, hexc, self_mem_nhdsWithin, small 1 one_pos, small (pos 0 S.φ x / 2) (by linarith), small ((S.lam - pos 0 S.φ x) / 2) (by linarith),
    small (η / (|Kp| + K + |B₀|)) (by positivity)] with ρ ⟨d, h1, h2⟩ h3 hρ h4 h5 h6 h7
  have hρ : 0 < ρ := hρ
  rw [lt_div_iff₀ (by positivity)] at h7
  have hK1 : K * ρ ≤ η := by
    have : 0 ≤ ρ * (|Kp| + |B₀|) := by positivity
    linarith
  have hsum : ρ * (Kp + K + B₀) ≤ η := (mul_le_mul_of_nonneg_left (by linarith [le_abs_self Kp, le_abs_self B₀]) hρ.le).trans h7.le
  have big : ∀ u : ℝ, ∀ᶠ n in atTop, u ≤ S.R n * ρ := fun u => (Ge.ev_R S (u / ρ)).mono fun n hn => (div_le_iff₀ hρ).1 hn
  obtain ⟨n, a1, ⟨oL, a2⟩, a3, a4, a5, a6, a7, a8, a9, z₀, φ', m, f1, f2, f3, f4, f5, f6, f7⟩ := (h1.and (h2.and (h3.and (hKp.and (hW.and ((big 1000).and ((big R₁).and
    ((big (100 / η)).and ((Ge.ev_R S (2 * |B₀| / r₁)).and
      (hflat (pos 0 S.φ x) ρ (η / 100 * ρ) x1 x2 hρ (by linarith) (by linarith) (by positivity))))))))))).exists
  have hR := Ge.R_pos S n
  have hRρ : 0 < S.R n * ρ := mul_pos hR hρ
  have hηρ : η / 100 * ρ ≤ η / 100 := by
    have := mul_le_mul_of_nonneg_left h4.le (show 0 ≤ η / 100 by positivity)
    linarith
  have hττ : tiltDist (τ n) τ₀ ≤ r₁ := by
    have b1 := tiltDist_triangle (τ n) (S.β n - θ n) τ₀
    have b2 : tiltDist (τ n) (S.β n - θ n) ≤ r₁ / 2 := by
      refine le_of_mul_le_mul_left ((hB n).trans ?_) hR
      rw [div_le_iff₀ hr] at a9
      linarith [le_abs_self B₀]
    linarith [hθ n]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right a5 _) hρ.le) ?_
  refine one_scale (S.H n) (δ := η / 100) (o := S.o n) (x := x) hS hCs hη hη1 hR hρ a6 a7 ?_ le_rfl ?_ (f2.trans hηρ) f3 f4 f5 ?_ f7 hK1 a2 a1 a4 (hB n) hsum (hτ n) hττ a3
  · rw [div_le_iff₀ hη] at a8
    linarith
  · have b3 : S.R n • x = (S.R n * pos 0 S.φ x) • e S.φ := by
      conv_lhs => rw [hxe]
      rw [smul_smul]
    rw [b3]
    exact f1.trans (le_of_eq (by ring))
  · refine f6.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hηρ hRρ.le
theorem density_from {g : ℝ → ℝ} {D W c η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 ≤ c) (hW : W ≤ 1 / 2)
    (hlim : Tendsto (fun r => g r / (2 * r)) (𝓝[>] 0) (𝓝 D)) (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (W - c * √η) * ρ ≤ g ((1 / 2 + 4 * η) * ρ)) : W - (c + 8) * √η ≤ D := by
  have hs : 0 < 1 / 2 + 4 * η := by positivity
  have h2 := hlim.comp (tendsto_mul_nhdsGT hs)
  have h3 : (W - c * √η) / (1 + 8 * η) ≤ D := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [h, self_mem_nhdsWithin] with ρ h4 hρ
    have hρ : 0 < ρ := hρ
    rw [Function.comp_apply, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + 8 * η by positivity)]
  rw [div_le_iff₀ (by positivity)] at h3
  have hηs : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 := Real.sqrt_nonneg η
  rcases le_total 1 D with h4 | h4
  · have : 0 ≤ (c + 8) * √η := by positivity
    linarith
  · have h5 : D * η ≤ 1 * η := mul_le_mul_of_nonneg_right h4 hη.le
    linarith
end Rw
end
end E99Hoop.Block
end

section -- E99Hoop.ShortRun.Main
open Real
namespace E99Hoop
namespace ShortRun
theorem longStep {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : LongStep b :=
  longStep_of hb Rim.stripLattice flatWindow (rimPay_of (rimWindowPrice hw) Rim.stripLattice) (stripPrice_of hb (blockFlux hb (windowPrice hw)) columnVar)
theorem rimPrice_of_block {b : ℝ} (hb : 0 < b) (hb1 : √3 * b < 1) (hw : ExistsWave b) (hBP : Rim.BlockPrice b) : RimPrice b :=
  rimPrice_of_parts hb hb1 firstRun excFew sharpFew Rim.runLattice Rim.shortRun hBP (longStep hb hw)
theorem rimPrice_of (hw : ExistsWave 0.2044) (hBP : Rim.BlockPrice 0.2044) : RimPrice 0.2044 := by
  refine rimPrice_of_block (by norm_num) ?_ hw hBP
  have h : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith
end ShortRun
end E99Hoop
end

section -- E99Hoop.Zigzag.Main
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Mn
theorem exists_far (Y : Finset R2d) (θ θ' : ℝ) : ∃ d, Far θ d ∧ Far θ' d ∧ GenDir Y d := by
  have hpi := Real.pi_pos
  obtain ⟨α, h1, h2⟩ := exists_far_angle θ θ'
  have hc : ∀ v : R2d, Continuous fun d : R2d => |cross d v| := fun v => by
    unfold cross
    fun_prop
  have hopen : ∀ θ : ℝ, IsOpen (⋂ k ∈ Finset.range 6, {d : R2d | ‖d‖ / 8 < |cross d (e (θ + (k : ℕ) * (π / 3)))|}) := fun θ =>
    isOpen_biInter_finset fun k _ => isOpen_lt (by fun_prop) (hc _)
  have hmem : ∀ θ : ℝ, π / 12 ≤ tiltDist α θ → e α ∈ ⋂ k ∈ Finset.range 6, {d : R2d | ‖d‖ / 8 < |cross d (e (θ + (k : ℕ) * (π / 3)))|} := by
    intro θ hθ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro k _
    have h3 := tiltDist_le_sin θ α k
    have h4 : 2 / π * (π / 12) ≤ 2 / π * tiltDist α θ := by gcongr
    have h5 : 2 / π * (π / 12) = 1 / 6 := by field_simp; norm_num
    rw [norm_e]
    linarith
  obtain ⟨d, ⟨hd1, hd2⟩, hgen⟩ := exists_genDir Y ((hopen θ).inter (hopen θ')) ⟨e α, hmem _ h1, hmem _ h2⟩
  have hn : 0 < ‖d‖ := by
    have h3 := Set.mem_iInter₂.1 hd1 0 (by simp)
    rw [Set.mem_ofPred_eq] at h3
    by_contra h4
    have h5 : d = 0 := norm_le_zero_iff.1 (not_lt.1 h4)
    rw [h5] at h3
    simp [cross] at h3
  have far : ∀ θ : ℝ, d ∈ ⋂ k ∈ Finset.range 6, {d : R2d | ‖d‖ / 8 < |cross d (e (θ + (k : ℕ) * (π / 3)))|} → Far θ (‖d‖⁻¹ • d) := by
    intro θ hP
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun k => ?_⟩
    have h3 := Set.mem_iInter₂.1 hP (k % 6) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rw [Set.mem_ofPred_eq] at h3
    have h4 : e (θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) = e (θ + k * (π / 3)) := by
      rw [← e_add_int_two_pi (θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) ((k / 6 : ℕ) : ℤ)]
      congr 1
      have h5 : ((k % 6 : ℕ) : ℝ) + 6 * ((k / 6 : ℕ) : ℝ) = k := by exact_mod_cast Nat.mod_add_div k 6
      rw [← h5, Int.cast_natCast]
      ring
    rw [h4] at h3
    rw [cross_smul_left, abs_mul, abs_of_pos (inv_pos.2 hn), ← div_eq_inv_mul, le_div_iff₀ hn]
    linarith
  refine ⟨‖d‖⁻¹ • d, far θ hd1, far θ' hd2, fun p hp q hq hne h0 => hgen p hp q hq hne ?_⟩
  rw [cross_smul_left] at h0
  exact (mul_eq_zero.1 h0).resolve_left (inv_pos.2 hn).ne'
theorem cellD_low (d : R2d) : ∀ z ∈ cellD 0 d, |z 1| ≤ √3 / 2 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have hv : ∀ k : ℕ, |e (0 + k * (π / 3)) 1| ≤ √3 / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.lt_or_ge k 3 with hk | hk
      · interval_cases k
        · simpa using h3
        · simp [abs_of_nonneg h3]
        · have h1 := e_step 0 0
          simp only [zero_add, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h1
          rw [zero_add, h1]
          simp [abs_of_nonneg h3]
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_comm 3 n, e_opp, PiLp.neg_apply, abs_neg]
        exact ih n (by omega)
  intro z hz
  obtain ⟨k, -, hz⟩ := Cut.mem_D.1 hz
  have hc : Convex ℝ {z : R2d | |z 1| ≤ √3 / 2} := by
    intro x hx y hy s t hs ht hst
    rw [Set.mem_ofPred_eq, abs_le] at hx hy ⊢
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  refine convexHull_min ?_ hc hz
  rintro x (rfl | rfl | rfl)
  · simpa using h3
  · simpa [nbr] using hv k
  · have := hv (k + 1)
    simpa [nbr] using this
theorem side_cost {C C' w ℓ k s : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hℓ : 0 < ℓ) (h1 : 1 ≤ s * ℓ) (hk : k ≤ s * ℓ) :
    (w + C * (s * ℓ + 1) + C' * k) / ℓ ≤ w / ℓ + (2 * C + C') * s := by
  rw [div_le_iff₀ hℓ, add_mul, div_mul_cancel₀ _ hℓ.ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left hk hC']
end Mn
theorem zigzagWall' : ZigzagWall' := by
  classical
  intro M
  obtain ⟨η₁, hη₁, L, C, hC, hcopy⟩ := copyCount
  obtain ⟨C', hC', hgeom⟩ := sawGeom'
  refine ⟨min η₁ 1, lt_min hη₁ one_pos, (2 * C + C') * M, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨R, hR, r, hr, hmov⟩ := moves τ₀ hτ₀ η hη
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  refine ⟨max (max L (R + 10)) (1 / √η), r, hr, ?_⟩
  intro τ h Y Y' 𝒯 𝒯' φ φ' ℓ ℓ' lam lam' hτ hh hhη hℓ hℓ' hL hL' hW hW' hl hl' hM hsum
  have hη2 : η ≤ η₁ := hη1.trans (min_le_left _ _)
  have hη3 : η ≤ 1 := hη1.trans (min_le_right _ _)
  have hs1 : √η ≤ 1 := Real.sqrt_le_one.2 hη3
  have hηs : η ≤ √η := by nlinarith [Real.sq_sqrt hη.le]
  obtain ⟨V, x, y, hV, hVm, hVb⟩ := hcopy Y 𝒯 φ ℓ h η τ hh hhη hη2 hℓ (((le_max_left _ _).trans (le_max_left _ _)).trans hL) hW
  obtain ⟨V', x', y', hV', hVm', hVb'⟩ := hcopy Y' 𝒯' φ' ℓ' h η τ hh hhη hη2 hℓ' (((le_max_left _ _).trans (le_max_left _ _)).trans hL') hW'
  obtain ⟨d, hd0, hdτ, hgen⟩ := Mn.exists_far (Y ∪ Y') 0 τ
  have hgY : GenDir Y d := fun p hp q hq => hgen p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)
  have hgY' : GenDir Y' d := fun p hp q hq => hgen p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq)
  have hnear : ∀ x y c : R2d, ∃ v, dist v c ≤ R ∧ ((∃ p ∈ latVec 0, ‖v - x - p‖ ≤ η) ∧ ∃ q ∈ latVec τ, ‖v - y - q‖ ≤ η) := by
    intro x y c
    obtain ⟨v, hv, ⟨p, hp, h1⟩, q, hq, h2⟩ := hmov τ hτ (x - c) (y - c)
    refine ⟨v + c, by rwa [dist_eq_norm, add_sub_cancel_right], ⟨p, hp, ?_⟩, q, hq, ?_⟩
    · rwa [show v + c - x - p = v - (x - c) - p by abel]
    · rwa [show v + c - y - q = v - (y - c) - q by abel]
  have hex : ∀ {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {φ ℓ : ℝ}, 0 ≤ ℓ → IsWindow Y 𝒯 φ ℓ h η τ → 0 ≤ windowEx 𝒯 φ ℓ h := by
    intro Y 𝒯 φ ℓ hℓ hW
    refine Finset.sum_nonneg fun T hT => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    exact (hW.clean.1 T h1 ⟨_, Cut.centroid_mem (hW.del.triple T h1).2.1, Price.slab_mono (by linarith) (by linarith) (by linarith) h2⟩).exF_nonneg
  have hP : Piece τ (cellD 0 d) (cellD τ d) φ ℓ (h * ℓ) R (windowEx 𝒯 φ ℓ h + C * (√η * ℓ + 1)) V
      fun v => (∃ p ∈ latVec 0, ‖v - x - p‖ ≤ η) ∧ ∃ q ∈ latVec τ, ‖v - y - q‖ ≤ η :=
    ⟨hW.sep.mono (by exact_mod_cast hV), fun p hp => ⟨(hVm p hp).1, by linarith [(hVm p hp).2]⟩, hnear x y, fun v hv => hVb d hd0 hdτ hgY v hv.1 hv.2⟩
  have hP' : Piece τ (cellD 0 d) (cellD τ d) φ' ℓ' (h * ℓ') R (windowEx 𝒯' φ' ℓ' h + C * (√η * ℓ' + 1)) V'
      fun v => (∃ p ∈ latVec 0, ‖v - x' - p‖ ≤ η) ∧ ∃ q ∈ latVec τ, ‖v - y' - q‖ ≤ η :=
    ⟨hW'.sep.mono (by exact_mod_cast hV'), fun p hp => ⟨(hVm' p hp).1, by linarith [(hVm' p hp).2]⟩, hnear x' y', fun v hv => hVb' d hd0 hdτ hgY' v hv.1 hv.2⟩
  have hA : 0 ≤ windowEx 𝒯 φ ℓ h + C * (√η * ℓ + 1) := add_nonneg (hex (by linarith) hW) (by positivity)
  have hA' : 0 ≤ windowEx 𝒯' φ' ℓ' h + C * (√η * ℓ' + 1) := add_nonneg (hex (by linarith) hW') (by positivity)
  have hfin := hgeom τ (cellD 0 d) (cellD τ d) φ φ' ℓ ℓ' (h * ℓ) (h * ℓ') R _ _ lam lam' V V' _ _ (Cp.far_tile hd0) (Mn.cellD_low d) (Cp.far_tile hdτ) hℓ hℓ' hR
    (((le_max_right _ _).trans (le_max_left _ _)).trans hL) (((le_max_right _ _).trans (le_max_left _ _)).trans hL') hA hA' hP hP'
    (fun p hp => (hVm p hp).2) (fun p hp => (hVm' p hp).2) hl hl' hsum
  have hnum : ∀ {ℓ : ℝ}, 1 ≤ ℓ → max (max L (R + 10)) (1 / √η) ≤ h * ℓ → 1 ≤ √η * ℓ ∧ h * ℓ ≤ √η * ℓ := by
    intro ℓ hℓ hL
    have h1 : 1 / √η ≤ h * ℓ := (le_max_right _ _).trans hL
    have h2 : h * ℓ ≤ ℓ := by nlinarith
    refine ⟨?_, mul_le_mul_of_nonneg_right (hhη.trans hηs) (by linarith)⟩
    have h3 := (div_le_iff₀ hsη).1 (h1.trans h2)
    linarith
  obtain ⟨n1, n2⟩ := hnum hℓ hL
  obtain ⟨n1', n2'⟩ := hnum hℓ' hL'
  have g1 := mul_le_mul_of_nonneg_left (Mn.side_cost (w := windowEx 𝒯 φ ℓ h) hC hC' (by linarith) n1 n2) hl
  have g2 := mul_le_mul_of_nonneg_left (Mn.side_cost (w := windowEx 𝒯' φ' ℓ' h) hC hC' (by linarith) n1' n2') hl'
  have g3 : (lam + lam') * ((2 * C + C') * √η) ≤ M * ((2 * C + C') * √η) := mul_le_mul_of_nonneg_right hM (by positivity)
  linarith
theorem zigzagWall : ZigzagWall := zigzagWall'.zigzagWall
theorem priceBounds {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : PriceBounds b := by
  refine priceBounds_of hb (windowLower hw) ?_
  obtain ⟨C, L, hC, h⟩ := cheapWindow
  exact ⟨C, L, hC, fun α ℓ h' η t h0 _ => h α ℓ h' η t h0⟩
theorem sawtoothWall {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : SawtoothWall := sawtoothWall_of hb zigzagWall' (priceBounds hb hw)
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Block.RimOwn
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
open Rw in
theorem rimOwn_of
    (hex : ∀ {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) {y : R2d} {s η : ℝ}, 0 ≤ s → 0 < η → Metric.closedBall y s ⊆ S.G' ι → ∀ {U : ℕ → Set R2d},
      (∀ᶠ n in atTop, U n ⊆ Box.disk (S.R n) (S.o n) y s) → ∀ᶠ n in atTop, exIn (S.tri n) (U n) < (B.μ.real (Metric.closedBall y s) + η) * S.R n)
    (hball : ∀ {S : Runs} {ι : ℝ} {m : Measure R2d} {E : Set R2d} {x : R2d}, RimPoint S ι m E x → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x ρ ⊆ S.G' ι)
    (hcol : ∀ {S : Runs} {ι : ℝ} {m : Measure R2d} {E : Set R2d} {x : R2d}, 0 < ι → IsFiniteMeasure m → RimPoint S ι m E x → ∀ {l a c ϑ : ℝ}, 0 < l → 0 < a → a < c → 0 < ϑ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ S.G ι ∧
        (m.restrict (S.G ι)).real (slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
        volume.real (slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) \ E) ≤ l * (-a - -c) * ρ ^ 2) : RimOwn := by
  obtain ⟨Cs, hCs, ηs, hηs, hS⟩ := Rim.flatSlab
  refine ⟨1 + 7 * Cs + 8, by positivity, min ηs (1 / 100), lt_min hηs (by norm_num), fun τ₀ hτ₀ η hη hη0 => ?_⟩
  have hη1 : η ≤ 1 / 100 := hη0.trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, R₁, hR₁⟩ := hS (-τ₀) hτ₀.neg η hη (hη0.trans (min_le_left _ _))
  refine ⟨r₁ / 2, by positivity, ?_⟩
  intro S ι θ τ B x D W B₀ hι hx hD hθ hτ hB hW
  have hs0 : 0 < √η := Real.sqrt_pos.2 hη
  have hlat := lattice_below Box.collarFits latticeUnique B.lim B.K B.p (x := x) (φ := S.φ) (l := 3 / 5) (a := η / 2) (c := 4 * η) (σ := η) (ε := 2 * η * √η) (η := η)
    (by norm_num) (by positivity) (by linarith) hη (by positivity) hη
    (fun ϑ hϑ => hcol hι B.fin hx (by norm_num) (by positivity) (by linarith) hϑ)
  have hexc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, exIn (S.tri n) (Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * η) * ρ)) <
      (B.μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) + √η * ρ) * S.R n := by
    filter_upwards [(Price.tendsto_mul_nhdsGT (show 0 < 1 / 2 + 4 * η by positivity)).eventually (hball hx), self_mem_nhdsWithin] with ρ h1 hρ
    have hρ : 0 < ρ := hρ
    exact hex B (by positivity) (by positivity) h1 (Eventually.of_forall fun n => subset_rfl)
  have hW2 : W ≤ 1 / 2 := by
    obtain ⟨n, hn⟩ := hW.exists
    exact hn.trans (Rim.Fr.w_le_half _)
  exact density_from (g := fun r => B.μ.real (Metric.closedBall x r)) hη (by linarith) (by positivity) hW2 hD
    (scale_ge B hR₁ hCs hr₁ hη hη1 hx.mem hx.rim hlat hexc hθ hτ hB hW)
theorem rimOwn : RimOwn :=
  rimOwn_of (fun B _ _ _ hs hη hG _ hU => Ro.exIn_lt B hs hη hG hU) (fun hx => Ro.ball_sub hx) fun _ hm hx _ _ _ _ hl ha hac hϑ =>
    haveI := hm
    Ro.collar_small hx hl ha hac hϑ
end
end E99Hoop.Block
end

section -- E99Hoop.Slim.S06.LongC
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Slim.S06
open ShortRun ShortRun.Lg Rim E99Hoop.Price
noncomputable section
variable {A : Finset R2d}
def LongStepC (b : ℝ) : Prop :=
  ∃ ι₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ ι₀ → ∀ η σ ϑ N₀ : ℝ, 0 < η → η < 1 / 100 → 0 < σ → σ ≤ ι₀ → 0 < ϑ → ϑ ≤ ι * b / 8 → Unique ι σ η N₀ →
    ∃ Λ : ℝ, ∃ C > 0, ∃ ρ₀ > 0, ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), 0 ≤ g → g ≤ 39 / 20 * b → D₀ ≤ H.D →
      Λ * √H.D ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Right H ι σ ϑ η θr a N → Lg.Shorter H ι σ ϑ η θr g (N / C) V a N → NotBad H ι g V a N
theorem shorter_mono {A : Finset R2d} {H : RimData A} {ι σ ϑ η θr g N₁ N₂ : ℝ} {V : Finset ℤ} {a : ℤ} {N : ℕ} (h : Lg.Shorter H ι σ ϑ η θr g N₁ V a N) (h1 : N₁ ≤ N₂) :
    Lg.Shorter H ι σ ϑ η θr g N₂ V a N := fun a' N' h2 h3 h4 h5 => h a' N' h2 h3 h4 (h1.trans h5)
theorem final_arithC {b g ϑA N nG B w Q T sh cG cW E C : ℝ} (hb : 0 < b) (hg0 : 0 ≤ g) (hg : g ≤ 39 / 20 * b) (hu : 0 < ϑA * N) (hw : 0 ≤ w) (hB0 : 0 ≤ B)
    (hQ0 : 0 ≤ Q) (hN : N ≤ nG + B + w + Q) (hB : b * B ≤ ϑA * N / 800) (hQ : b * Q ≤ ϑA * N / 800) (hT : b * T ≤ ϑA * N / 800) (h1 : g * nG - sh ≤ cG)
    (h2 : 98 / 100 * b * w ≤ cW) (h3 : ϑA * N < E) (h4 : 98 / 100 * b * w - 296 / 100 * (b * T) ≤ E) (h5 : cG + cW + E ≤ C) : g * N - sh < C := by
  have k1 := mul_le_mul_of_nonneg_left hN hg0
  have k2 := mul_le_mul_of_nonneg_right hg (add_nonneg hB0 hQ0)
  have k3 := mul_le_mul_of_nonneg_right hg hw
  have k4 : 0 ≤ b * w := mul_nonneg hb.le hw
  rcases le_total (b * w) (ϑA * N) with h | h
  · linarith
  · linarith
theorem halvesC (hSL : StripLattice) {ι η σ ϑ N₀ : ℝ} (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hη : 0 < η) (hσ : 0 < σ) (hϑ : 0 < ϑ) (hU : Unique ι σ η N₀) :
    ∃ ϑA > 0, ∃ X : ℝ, ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), X ≤ N → (N : ℝ) ≤ H.D / 1000 → Right H ι σ ϑ η θr a N →
      Shorter H ι σ ϑ η θr g (N / 3) V a N → exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N → NotBad H ι g V a N := by
  obtain ⟨ϑS, hϑS, NS, hS⟩ := hSL (ι / 3) (2 * ι) (by positivity) (by linarith) (by linarith) σ hσ (σ * ι ^ 2 / 9) (by positivity)
  refine ⟨min (ϑ / 3) ϑS, lt_min (by positivity) hϑS, max (max NS (3 * N₀)) 10, fun A H g θr V a N hN hND hQ hsh hex => ?_⟩
  have hN1 : NS ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : 3 * N₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : (10 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN₀ : N₀ ≤ N := by
    by_cases h : 0 ≤ N₀
    · linarith
    · linarith
  have hD := H.D_ge
  obtain ⟨Λ, p, hΛ⟩ := hS A H a N hN1 hND (by
    refine le_trans (Lg.exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)) (hex.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le))
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring))
  have hm : σ * ι ^ 2 / 9 * (N : ℝ) ^ 2 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by
    have : 0 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨θ, pθ, hθ, hθr⟩ := hQ.lat
  have hιN : 0 < ι * N := by positivity
  have hdir : tiltDist Λ θr ≤ 9 / 2 * η / N := by
    have h1 : H.FitsStrip ι σ a N Λ p := fits_sub H le_rfl le_rfl (by linarith) (by linarith) (by linarith) le_rfl hm hΛ
    have h2 := hU A H a N hN₀ hND Λ θ p pθ h1 hθ
    have h3 := tiltDist_triangle Λ θ θr
    have h4 : 9 / 2 * η / (N : ℝ) = η / (2 * N) + 4 * η / N := by field_simp; ring
    linarith
  have key : ∀ (a' : ℤ) (h : ℕ), a ≤ a' → a' + h ≤ a + N → (N : ℝ) / 3 ≤ h → (h : ℝ) ≤ 3 / 5 * N → NotBad H ι g V a' h := by
    intro a' h h1 h2 h3 h4
    have hh0 : (0 : ℝ) < h := by linarith
    have hhN : (h : ℝ) < N := by linarith
    refine hsh a' h h1 h2 (by exact_mod_cast hhN) h3 ⟨?_, Λ, p, ?_, ?_⟩
    · refine le_trans (Lg.exIn_mono H (band_sub H h1 h2 ?_ ?_)) (hex.trans ?_)
      · have := mul_le_mul_of_nonneg_left h3 hι.le
        linarith
      · have := mul_le_mul_of_nonneg_left hhN.le hι.le
        linarith
      · calc min (ϑ / 3) ϑS * N ≤ ϑ / 3 * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le
          _ = ϑ * (N / 3) := by ring
          _ ≤ ϑ * h := mul_le_mul_of_nonneg_left h3 hϑ.le
    · refine fits_sub H h1 h2 (by linarith) ?_ ?_ le_rfl ?_ hΛ
      · have := mul_le_mul_of_nonneg_left h3 hι.le
        linarith
      · have := mul_le_mul_of_nonneg_left hhN.le hι.le
        linarith
      · have h5 : ((N : ℝ) / 3) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ σ * ι ^ 2 by positivity)
        calc σ * ι ^ 2 / 9 * (N : ℝ) ^ 2 = σ * ι ^ 2 * ((N : ℝ) / 3) ^ 2 := by ring
          _ ≤ _ := h6
    · refine hdir.trans ((div_le_div_iff₀ hN0 hh0).2 ?_)
      have := mul_le_mul_of_nonneg_left h4 hη.le
      nlinarith [mul_pos hη hN0]
  obtain ⟨h, k, hhk, h1, h2⟩ : ∃ h k : ℕ, h + k = N ∧ k ≤ h ∧ h ≤ k + 1 := ⟨N - N / 2, N / 2, by omega, by omega, by omega⟩
  have e1 : (h : ℝ) + k = N := by exact_mod_cast hhk
  have e2 : (k : ℝ) ≤ h := by exact_mod_cast h1
  have e3 : (h : ℝ) ≤ k + 1 := by exact_mod_cast h2
  have n1 := key a h le_rfl (by omega) (by linarith) (by linarith)
  have n2 := key (a + h) k (by omega) (by omega) (by linarith) (by linarith)
  have hcost : H.cost ι a h + H.cost ι (a + h) k ≤ H.cost ι a N := by
    refine exIn_add_le H (fun z hz => band_disj H (b := a + N) le_rfl (by omega) (by push_cast; linarith) hz) ?_ ?_
    · refine band_sub H le_rfl (by omega) le_rfl ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine band_sub H (by omega) (by omega) le_rfl ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hshare : share V a h + share V (a + h) k ≤ share V a N := by
    have h3 := sum_share_le V (Finset.univ : Finset (Fin 2)) ![a, a + h] ![h, k] a N
      (fun i _ => by fin_cases i <;> simp <;> omega) (fun i _ j _ hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    simpa using h3
  unfold NotBad at n1 n2 ⊢
  have : g * N = g * h + g * k := by rw [← e1]; ring
  linarith
set_option maxHeartbeats 1600000 in
theorem one_scaleC {b ι σ η ϑ ϑ₂ N₀ ϑA σ₀ NL ΛR ρR DR : ℝ} (hb : 0 < b) (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hσ : 0 < σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ 1 / 200) (hη : 0 < η)
    (hϑ : ϑ ≤ ι * b / 8) (hϑ₂0 : 0 < ϑ₂) (hϑ₂ϑ : ϑ₂ ≤ ϑ) (hϑ₂ : ϑ₂ ≤ ι * b / 40) (hSt : StripAt b σ₀) (hFW : FlatWindow) (hU : Unique ι σ η N₀)
    (hLat : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 → exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N →
      ∃ (θ : ℝ) (p : R2d), WideFit H ι σ a N θ p)
    (hρR : 0 < ρR) (hRim : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)))
    (hϑA : 0 < ϑA) (K : ℕ) (hK : 8 ≤ K) (hKϑ : 800 * b / ϑA ≤ K) :
    ∃ q : ℕ, ∃ X Λ : ℝ, ∃ ρ > 0, ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D → X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      0 ≤ g → g ≤ 39 / 20 * b → Right H ι σ ϑ η θr a N → Shorter H ι σ ϑ η θr g (N / (2 * (K * 2 ^ q))) V a N → ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * (N / (K * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (800 * b)) * N → NotBad H ι g V a N := by
  classical
  have hK0 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  obtain ⟨M, XS, hS⟩ := strip_use hb hSt hι hι1 hσ hσ1 hσ2 hϑ hϑ₂ K hK
  obtain ⟨ρF, hρF, NF, hF⟩ := hFW (ι / (25 * K)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  obtain ⟨q₀, hq₀⟩ := pow_unbounded_of_one_lt (M / η) (one_lt_two (α := ℝ))
  set q := q₀ + 3 with hq
  have h2q : (8 : ℝ) ≤ 2 ^ q := by
    have : (1 : ℝ) ≤ 2 ^ q₀ := one_le_pow₀ (by norm_num)
    rw [hq, pow_add]
    linarith
  have hMq : M ≤ η * 2 ^ q := by
    have h1 := (div_lt_iff₀ hη).1 hq₀
    have h2 : (2 : ℝ) ^ q₀ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    linarith
  set Q : ℝ := K * 2 ^ q with hQ
  have hQ0 : 0 < Q := by positivity
  set X : ℝ := Q * (|N₀| + |NL| + |XS| + 102) + 800 * b * Q / ϑA + |NF| with hX
  refine ⟨q, X, 2 * K * |ΛR|, min (min (1 / 1000) ρR) ρF, lt_min (lt_min (by norm_num) hρR) hρF, fun A H g θr V a N hDR hN hΛN hρN hg0 hg hR hsh hex hlev => ?_⟩
  have hD := H.D_ge
  have hD0 : 0 < H.D := by linarith
  have hN1 : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left (1 / 1000 : ℝ) ρR) : min (min (1 / 1000) ρR) ρF ≤ 1 / 1000) hD0.le
    linarith
  have hN2 : (N : ℝ) ≤ ρR * H.D := hρN.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hD0.le)
  have hN3 : (N : ℝ) ≤ ρF * H.D := hρN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
  set n := N / (K * 2 ^ q) with hn
  have hKq : 0 < K * 2 ^ q := by positivity
  have hnN : K * 2 ^ q * n ≤ N := Nat.mul_div_le N _
  have hNn : N < K * 2 ^ q * n + K * 2 ^ q := by
    have h1 := Nat.div_add_mod N (K * 2 ^ q)
    have h2 := Nat.mod_lt N hKq
    rw [← hn] at h1
    omega
  have hnN' : Q * n ≤ N := by
    have : ((K * 2 ^ q * n : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hnN
    push_cast at this
    exact this
  have hNn' : (N : ℝ) < Q * n + Q := by
    have : (N : ℝ) < ((K * 2 ^ q * n + K * 2 ^ q : ℕ) : ℝ) := Nat.cast_lt.2 hNn
    push_cast at this
    exact this
  have hx1 : 0 ≤ 800 * b * Q / ϑA := by positivity
  have hx2 : 0 ≤ Q * (|N₀| + |NL| + |XS|) := by positivity
  have hnX : |N₀| + |NL| + |XS| + 101 < n := by
    have h1 : Q * (|N₀| + |NL| + |XS| + 102) < Q * (n + 1) := by
      have := abs_nonneg NF
      linarith
    have := lt_of_mul_lt_mul_left h1 hQ0.le
    linarith
  have a1 := abs_nonneg N₀
  have a2 := abs_nonneg NL
  have a3 := abs_nonneg XS
  have hnN₀ : N₀ ≤ n := by linarith [le_abs_self N₀]
  have hnNL : NL ≤ n := by linarith [le_abs_self NL]
  have hnXS : XS ≤ n := by linarith [le_abs_self XS]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.1 hn0
  have hnC : (N : ℝ) / (2 * Q) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 hn1 : (1 : ℝ) ≤ n) hQ0.le]
  have hN0 : (0 : ℝ) < N := by
    have : 0 < Q * n := by positivity
    linarith
  set S := 2 ^ q * n with hSdef
  have hSc : (S : ℝ) = 2 ^ q * n := by rw [hSdef]; push_cast; ring
  have hKS : K * S ≤ N := by rw [hSdef, ← mul_assoc]; exact hnN
  have hQS : Q * n = K * S := by rw [hSc, hQ]; ring
  have hnS : (n : ℝ) ≤ S := by rw [hSc]; nlinarith
  have hS0 : (0 : ℝ) < S := hn0.trans_le hnS
  have hS1 : 1 ≤ S := Nat.cast_pos.1 hS0
  have hNKS : (N : ℝ) ≤ 103 / 100 * (K * S) := by
    rw [← hQS]
    have h1 : Q * 101 ≤ Q * n := mul_le_mul_of_nonneg_left (by linarith) hQ0.le
    linarith
  have hKS' : (K : ℝ) * S ≤ N := hQS ▸ hnN'
  have hSN : (S : ℝ) ≤ N := by nlinarith
  have hbQ : b * Q ≤ ϑA * N / 800 := by
    have h1 : 800 * b * Q / ϑA ≤ N := by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [abs_nonneg NF]
    rw [div_le_iff₀ hϑA] at h1
    linarith
  have hbS : b * S ≤ ϑA * N / 800 := by
    rw [div_le_iff₀ hϑA] at hKϑ
    have h1 := mul_le_mul_of_nonneg_right hKϑ hS0.le
    have h2 := mul_le_mul_of_nonneg_left hKS' hϑA.le
    linarith
  have hlev_le : ∀ l ≤ q, ((2 ^ l * n : ℕ) : ℝ) ≤ S := by
    intro l hl
    exact Nat.cast_le.2 (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) hl))
  have hlev_ge : ∀ l : ℕ, (n : ℝ) ≤ ((2 ^ l * n : ℕ) : ℝ) := by
    intro l
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_left n (by positivity))
  have hex_lat : ∀ l k : ℕ, ∃ (θ : ℝ) (p : R2d), l ≤ q → NodeClean H ι ϑ₂ a n l k → WideFit H ι σ (node a n l k) (2 ^ l * n) θ p := by
    intro l k
    by_cases h : l ≤ q ∧ NodeClean H ι ϑ₂ a n l k
    · obtain ⟨θ, p, h1⟩ := hLat A H (node a n l k) (2 ^ l * n) (hnNL.trans (hlev_ge l)) (((hlev_le l h.1).trans hSN).trans hN1) h.2
      exact ⟨θ, p, fun _ _ => h1⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ p hΛ using hex_lat
  obtain ⟨θ, pθ, hθ, hθr⟩ := hR.lat
  obtain ⟨B, hBmem, hBcard⟩ : ∃ B : Finset ℕ, (∀ j < K * 2 ^ q, (∃ l ≤ q, ¬ NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) → j ∈ B) ∧
      ϑ₂ * (n * B.card) ≤ ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * n) l) := by
    refine ⟨_, fun j hj h => Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩, bad_le H a N K q n hnN (by linarith) (NodeClean H ι ϑ₂ a n) (fun l k _ _ h => ?_) hϑ₂0⟩
    have h1 := (not_le.1 h).le
    have e1 : ι * ((2 ^ l * n : ℕ) : ℝ) = ι * n * 2 ^ l := by push_cast; ring
    rw [e1] at h1
    push_cast at h1
    exact h1
  have hBN : b * (n * B.card) ≤ ϑA * N / 800 := by
    have h1 := hBcard.trans hlev
    rw [mul_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 hϑ₂0) hb.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  set W := (Finset.range K).filter fun k => NodeClean H ι ϑ₂ a n q k ∧ M ≤ S * tiltDist (Λ q k) θ with hW
  set G := (Finset.range (K * 2 ^ q)).filter fun j => (∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) ∧ j / 2 ^ q ∉ W with hG
  have hWK : ∀ k ∈ W, k < K := fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  have hcount := count_leaves K q W G B fun j hj => by
    by_cases h1 : j / 2 ^ q ∈ W
    · exact Or.inl h1
    · by_cases h2 : ∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h2, h1⟩))
      · push Not at h2
        exact Or.inr (Or.inr (hBmem j hj h2))
  have hcount' : Q ≤ G.card + B.card + 2 ^ q * W.card := by
    have : ((K * 2 ^ q : ℕ) : ℝ) ≤ ((G.card + B.card + 2 ^ q * W.card : ℕ) : ℝ) := Nat.cast_le.2 hcount
    push_cast at this
    exact this
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ K * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      nlinarith
    exact (Nat.mul_le_mul_right n h1).trans hnN
  have hleafend : ∀ j ∈ G, j * n + n ≤ N := fun j hj => by
    have h1 := Nat.mul_le_mul_right n (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    rw [Nat.succ_mul] at h1
    omega
  have hnode0 : ∀ j, node a n 0 j = a + ((j * n : ℕ) : ℤ) := fun j => by rw [node, pow_zero, one_mul]
  have hgood : ∀ j ∈ G, g * n - share V (node a n 0 j) n ≤ H.cost ι (node a n 0 j) n := by
    intro j hj
    obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
    have hjK : j / 2 ^ q < K := (Nat.div_lt_iff_lt_mul (by positivity)).2 (Finset.mem_range.1 hj1)
    have hj4 : ((2 ^ q * n : ℕ) : ℝ) * tiltDist (Λ q (j / 2 ^ q)) θ < M := by
      by_contra hcon
      exact hj3 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjK, hj2 q le_rfl, not_lt.1 hcon⟩)
    have hc0 := hj2 0 (Nat.zero_le _)
    rw [pow_zero, Nat.div_one] at hc0
    have hr := good_leaf hι hσ hη hU hϑ₂ϑ hn1 hnN₀ (by rw [← hSc]; exact hSN.trans hN1) h2n hMq (fun l hl => hΛ l _ hl (hj2 l hl)) hc0 hθr hj4
    have h1 := hleafend j hj
    exact (hsh (node a n 0 j) n (by rw [hnode0]; omega) (by rw [hnode0]; omega) (by omega) hnC hr).le
  have hshare : ∑ j ∈ G, share V (node a n 0 j) n ≤ share V a N := by
    refine sum_share_le V G (fun j => node a n 0 j) (fun _ => n) a N (fun j hj => ?_) fun i hi j hj hij => ?_
    · have h1 := hleafend j hj
      simp only [hnode0]
      constructor <;> omega
    · simp only [hnode0]
      rcases lt_or_gt_of_ne hij with h | h
      · left
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
      · right
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
  have hsumG : g * (n * G.card) - share V a N ≤ ∑ j ∈ G, H.cost ι (node a n 0 j) n := by
    have h1 := Finset.sum_le_sum hgood
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hrimΛ : ΛR * √H.D ≤ S := by
    have h1 : ΛR * √H.D ≤ |ΛR| * √H.D := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    have h2 : K * (2 * (|ΛR| * √H.D)) ≤ K * (103 / 100 * S) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hKpos
    linarith
  have hsumW : 98 / 100 * b * (S * W.card) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) := by
    have h1 : ∑ _k ∈ W, 98 / 100 * b * (S : ℝ) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) :=
      Finset.sum_le_sum fun k hk => hRim A H (node a n q k) S hDR hrimΛ (hSN.trans hN2) (Finset.mem_filter.1 hk).2.1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hdeep := hS A H a N S θ pθ W (Λ q) (p q) (hnXS.trans hnS) hS1 hKS hNKS
    (hF A H a N (by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [le_abs_self NF]) hN3) hθ hR.clean fun k hk => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
        exact ⟨Finset.mem_range.1 h1, hΛ q k le_rfl h2, h2, h3⟩
  have hιS : 0 < ι * S := by positivity
  have hιSN : 8 * (ι * S) ≤ ι * N := by
    have h1 : 8 * (S : ℝ) ≤ N := (mul_le_mul_of_nonneg_right hK0 hS0.le).trans hKS'
    have := mul_le_mul_of_nonneg_left h1 hι.le
    linarith
  have hE : ϑA * N < exIn H.tri (H.band a N (6 / 10 * (ι * S)) (3 * ι * N)) :=
    hex.trans_le (ShortRun.Lg.exIn_mono H (band_sub H le_rfl le_rfl (by linarith) le_rfl))
  have hsplit := cost_split H (X := ι * S / 2) (Y := 6 / 10 * (ι * S)) (a := a) (N := N) (K := K) (q := q) (n := n) hι (by linarith) hnN W G hWK
    (fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2.2⟩)
    (by
      have h1 : 8 * (n : ℝ) ≤ S := by rw [hSc]; exact mul_le_mul_of_nonneg_right h2q hn0.le
      have := mul_le_mul_of_nonneg_left h1 hι.le
      linarith) le_rfl (by linarith) (by linarith)
  refine final_arithC (nG := n * G.card) (B := n * B.card) (w := S * W.card) (Q := Q) (T := S) hb hg0 hg (by positivity) (by positivity) (by positivity) hQ0.le ?_ hBN hbQ hbS
    hsumG hsumW hE ?_ hsplit
  · have h1 := mul_le_mul_of_nonneg_left hcount' hn0.le
    have h2 : (n : ℝ) * (G.card + B.card + 2 ^ q * W.card) = n * G.card + n * B.card + S * W.card := by rw [hSc]; ring
    linarith
  · refine le_trans (le_of_eq ?_) hdeep
    ring
set_option maxHeartbeats 1600000 in
theorem longStepC_of {b : ℝ} (hb : 0 < b) (hSL : Rim.StripLattice) (hFW : FlatWindow) (hRP : RimPay b) (hSP : StripPrice b) : LongStepC b := by
  obtain ⟨C, hC, hRP⟩ := hRP
  obtain ⟨σ₀, hσ₀, hSt⟩ := Lg.stripAt_of hSP
  refine ⟨min (min (1 / 200) σ₀) (b / (100 * (C + 1))), lt_min (lt_min (by norm_num) hσ₀) (by positivity), fun ι hι hι₀ η σ ϑ N₀ hη _ hσ hσι hϑ hϑb hU => ?_⟩
  have hι1 : ι ≤ 1 / 200 := hι₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ1 : σ ≤ σ₀ := hσι.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ2 : σ ≤ 1 / 200 := hσι.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCι : C * ι ≤ b / 100 := by
    have h1 := hι₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ϑA, hϑA, XA, hA⟩ := halvesC hSL hι hι1 hη hσ hϑ hU
  obtain ⟨ϑR, hϑR, ΛR, ρR, hρR, DR, hR⟩ := hRP ι hι hι1 (b / 100) (by positivity)
  obtain ⟨ϑL, hϑL, NL, hL⟩ := hSL (ι / 32) (4 * ι) (by positivity) (by linarith) (by linarith) σ hσ (σ * ι ^ 2 / 8) (by positivity)
  obtain ⟨ϑ₂, hϑ₂0, hϑ₂1, hϑ₂2, hϑ₂3, hϑ₂4⟩ : ∃ ϑ₂ > 0, ϑ₂ ≤ ϑ ∧ ϑ₂ ≤ ι * b / 40 ∧ ϑ₂ ≤ ϑR ∧ ϑ₂ ≤ ϑL :=
    ⟨min (min ϑ (ι * b / 40)) (min ϑR ϑL), lt_min (lt_min hϑ (by positivity)) (lt_min hϑR hϑL), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hLat : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → ∃ (θ : ℝ) (p : R2d), Lg.WideFit H ι σ a N θ p := by
    intro A H a N h1 h2 h3
    refine hL A H a N h1 h2 ((Lg.exIn_mono H (Lg.band_sub H le_rfl le_rfl ?_ ?_)).trans (h3.trans (mul_le_mul_of_nonneg_right hϑ₂4 (Nat.cast_nonneg _))))
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  have hRim : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)) := by
    intro A H a N h1 h2 h3 h4
    have h5 : 0 ≤ ι * N := by positivity
    have h6 := hR A H a N h1 h2 h3 ((Lg.exIn_mono H (Lg.band_sub H le_rfl le_rfl le_rfl (by linarith))).trans
      (h4.trans (mul_le_mul_of_nonneg_right hϑ₂3 (Nat.cast_nonneg _))))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h6
    linarith
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (800 * b / ϑA) (one_lt_two (α := ℝ))
  have hscale : ∀ m : ℕ, ∃ q : ℕ, ∃ X Λ ρ : ℝ, 0 < ρ ∧ (m₁ + 3 ≤ m → ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D →
      X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D → 0 ≤ g → g ≤ 39 / 20 * b → Right H ι σ ϑ η θr a N →
      Lg.Shorter H ι σ ϑ η θr g (N / (2 * ((2 ^ m : ℕ) * 2 ^ q))) V a N →
      ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (Lg.lev H a N (ι * (N / (2 ^ m * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (800 * b)) * N → NotBad H ι g V a N) := by
    intro m
    by_cases hm : m₁ + 3 ≤ m
    · have h8 : 8 ≤ 2 ^ m := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hbm : 800 * b / ϑA ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        exact hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      obtain ⟨q, X, Λ, ρ, hρ, h⟩ := one_scaleC hb hι hι1 hσ hσ1 hσ2 hη hϑb hϑ₂0 hϑ₂1 hϑ₂2 hSt hFW hU hLat hρR hRim hϑA (2 ^ m) h8 hbm
      exact ⟨q, X, Λ, ρ, hρ, fun _ => h⟩
    · exact ⟨0, 0, 0, 1, one_pos, fun h => absurd h hm⟩
  choose q X Λ ρ hρ hsc using hscale
  obtain ⟨S, hS⟩ := exists_nat_gt (20 * b / (ϑ₂ * (ϑA / (800 * b))))
  have hβ : 0 < ϑ₂ * (ϑA / (800 * b)) := by positivity
  have hS0 : (0 : ℝ) < S := lt_trans (by positivity) hS
  set st := Lg.start q (m₁ + 3) with hst
  obtain ⟨BX, hBX0, hBX⟩ := Lg.fin_bound S fun s => X (st s)
  obtain ⟨BQ, hBQ0, hBQ⟩ := Lg.fin_bound S fun s => (2 : ℝ) ^ st s * 2 ^ q (st s)
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := Lg.fin_bound S fun s => Λ (st s)
  obtain ⟨Bρ, hBρ0, hBρ⟩ := Lg.fin_bound S fun s => 1 / ρ (st s)
  set Y := BX + BQ + |XA| + 1 with hY
  have hY1 : 1 ≤ Y := by have := abs_nonneg XA; linarith
  refine ⟨BΛ + 1, max 3 (2 * BQ), lt_max_of_lt_left (by norm_num), min (1 / 1000) (1 / (Bρ + 1)), lt_min (by norm_num) (by positivity), max DR (Y ^ 2), fun A H g θr V a N hg0 hg hD hΛN hρN hQ hsh => ?_⟩
  have hD0 : 0 < H.D := by have := H.D_ge; linarith
  have hYD : Y ≤ √H.D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hD)
  have hsD := Real.sqrt_nonneg H.D
  have hYN : Y ≤ N := by
    have : 0 ≤ BΛ * √H.D := by positivity
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 1000 : ℝ) (1 / (Bρ + 1))) hD0.le
    linarith
  by_cases hcase : exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N
  · exact hA A H g θr V a N (by linarith [le_abs_self XA]) hND hQ
      (shorter_mono hsh (div_le_div_of_nonneg_left hN0.le (by norm_num) (le_max_left _ _))) hcase
  rw [not_le] at hcase
  by_contra hbad
  have hcost : H.cost ι a N ≤ 2 * b * N := by
    unfold NotBad at hbad
    rw [not_lt] at hbad
    have h1 : 0 ≤ share V a N := by unfold share; positivity
    have h3 : g * N ≤ 2 * b * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
    linarith
  have hst0 : ∀ s, m₁ + 3 ≤ st s := fun s => Lg.start_mono q (m₁ + 3) (Nat.zero_le s)
  obtain ⟨s, hs, hsum⟩ := Lg.exists_scale q (m₁ + 3) S (Nat.cast_pos.1 hS0) (f := Lg.topEx H ι a N) (B := 20 * b * N) (by
    refine (Lg.top_sum H hι a hN0 _ fun t ht => ?_).trans (by linarith)
    have := (Finset.mem_Ico.1 ht).1
    omega)
  rw [← hst] at hsum
  refine hbad (hsc (st s) (hst0 s) A H g θr V a N ((le_max_left _ _).trans hD) ?_ ?_ ?_ hg0 hg hQ
    (shorter_mono hsh (div_le_div_of_nonneg_left hN0.le (by positivity) (by
      push_cast
      linarith [hBQ s hs, le_max_right 3 (2 * BQ)]))) hcase ?_)
  · have := hBX s hs
    linarith [abs_nonneg XA]
  · have h1 := mul_le_mul_of_nonneg_right (hBΛ s hs) hsD
    linarith
  · refine hρN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hD0.le)
    rw [one_div_le (by positivity) (hρ _)]
    linarith [hBρ s hs]
  · refine (Lg.lev_le_top H hι a ?_).trans (hsum.trans ?_)
    · have h1 := hBQ s hs
      have h2 : ((2 ^ st s * 2 ^ q (st s) : ℕ) : ℝ) ≤ N := by
        push_cast
        linarith [abs_nonneg XA]
      exact Nat.cast_le.1 h2
    · rw [div_le_iff₀ hS0]
      rw [div_lt_iff₀ hβ] at hS
      have := mul_le_mul_of_nonneg_right hS.le hN0.le
      linarith
theorem longStepC {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : LongStepC b :=
  longStepC_of hb Rim.stripLattice flatWindow (rimPay_of (rimWindowPrice hw) Rim.stripLattice) (stripPrice_of hb (blockFlux hb (windowPrice hw)) columnVar)
end
end E99Hoop.Slim.S06
end

section -- E99Hoop.Box.Closed
namespace E99Hoop.Box
theorem boxPrice (hw : ExistsWave 0.2044) : BoxPrice 0.2044 :=
  boxPrice_of Zigzag.zigzagWall hw
end E99Hoop.Box
end

section -- E99Hoop.Slim.S12.RimFlat
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Slim.S12
open Zigzag Zigzag.Cp
noncomputable section
namespace Rf
theorem ps0 (v z : R2d) : pos v 0 z = z 0 - v 0 := by simp [Price.pos_eq]
theorem lv0 (v z : R2d) : lvl v 0 z = z 1 - v 1 := by simp [Price.lvl_eq]
theorem ps1 (z : R2d) : pos 0 0 z = z 0 := by simp [ps0]
theorem lv1 (z : R2d) : lvl 0 0 z = z 1 := by simp [lv0]
theorem ints (x₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) : ∃ J : Finset ℤ, (∀ j, j ∈ J ↔ |j + x₀| ≤ L) ∧ 2 * L - 1 ≤ J.card ∧ J.card ≤ 2 * L + 1 := by
  refine ⟨Finset.Icc ⌈-L - x₀⌉ ⌊L - x₀⌋, fun j => ?_, ?_⟩
  · rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le, sub_le_iff_le_add, le_sub_iff_add_le]
  · have h1 := Int.ceil_lt_add_one (-L - x₀)
    have h2 := Int.le_ceil (-L - x₀)
    have h3 := Int.floor_le (L - x₀)
    have h4 := Int.lt_floor_add_one (L - x₀)
    have h5 : ⌈-L - x₀⌉ < ⌊L - x₀⌋ + 2 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith
    have h6 := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (show 0 ≤ ⌊L - x₀⌋ + 1 - ⌈-L - x₀⌉ by omega))
    rw [Int.cast_natCast] at h6
    push_cast at h6
    rw [Int.card_Icc, h6]
    constructor <;> linarith
theorem top_tile {P : Set R2d} (hP : Exchange.Tile 0 P) (p : R2d) : volume {z | z - p ∈ P ∧ p 1 < z 1} ≤ ENNReal.ofReal (√3 / 4) := by
  refine (measure_mono (t := (fun z => p - z) ⁻¹' (Exchange.cellAt P 0 ∩ Wc.low)) fun z hz =>
    ⟨by simpa [Exchange.cellAt] using hP.symm _ hz.1, by simpa [Wc.low] using hz.2⟩).trans ?_
  rw [(Measure.measurePreserving_sub_left volume p).measure_preimage ((hP.measurableSet_cellAt 0).inter Wc.measurableSet_low).nullMeasurableSet]
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top (Wc.cell_ne_top hP 0) (measure_mono Set.inter_subset_left)) (by positivity)).2 (Wc.half_tile hP rfl)
variable {Y : Finset R2d} {ℓ k η s δ x₀ : ℝ} (hY : Sep (Y : Set R2d)) (hη : 0 < η) (hηs : η ≤ s) (hs : s ≤ 1 / 4096) (hδ : 8 * s ≤ δ)
  (htop : ∀ z ∈ hull Y, |z 0| ≤ ℓ / 2 + 10 → z 1 ≤ k + 1 + η)
  (hrim : ∀ j : ℤ, |j + x₀| ≤ ℓ / 2 + 2 → ∃ q ∈ Y, q ∈ frontier (hull Y) ∧ |q 0 - (j + x₀)| ≤ η ∧ k + 1 - η ≤ q 1)
include hY hη hηs hs hδ htop hrim
theorem row_far {w u : R2d} (hw : w ∈ Y) (hw0 : |w 0| ≤ ℓ / 2) {a b : ℤ} (hb : 1 ≤ b) (h0 : |u 0 - (x₀ + a + b / 2)| ≤ s) (h1 : k + 1 + δ - s + b * (√3 / 2) ≤ u 1) :
    1 ≤ dist u w := by
  have r3 : 1.73 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have q3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have w1 := htop w (subset_convexHull ℝ _ hw) (by linarith)
  refine (one_le_sq_iff₀ dist_nonneg).1 ?_
  rw [dist_sq_eq]
  have far : 1 ≤ u 1 - w 1 → 1 ≤ (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 := fun h => by nlinarith
  rcases hb.eq_or_lt with rfl | hb
  · push_cast at h0 h1
    by_cases hlow : w 1 ≤ k + 4 / 5
    · exact far (by linarith)
    have hj := abs_sub_round (w 0 - x₀)
    set j := round (w 0 - x₀)
    rw [abs_le] at hj hw0 h0
    obtain ⟨q, hq, -, hq0, hq1⟩ := hrim j (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_le] at hq0
    have q1 := htop q (subset_convexHull ℝ _ hq) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain rfl : w = q := hY.eq_of_dist_lt hw hq (by
      rw [← sq_lt_one_iff₀ dist_nonneg, dist_sq_eq]
      nlinarith)
    have d1 : (√3 / 2 + 6 * s) ^ 2 ≤ (u 1 - w 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have d0 : (1 / 2 - 2 * s) ^ 2 ≤ (u 0 - w 0) ^ 2 := by
      rcases le_or_gt j a with h | h
      · rify at h
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · rify [← Int.add_one_le_iff] at h
        rw [← neg_sq (u 0 - w 0)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    exact far (by nlinarith)
theorem bad_le {V : Finset R2d} {τ x c : ℝ} {o d p₀ q v : R2d} (hk : 10 ≤ k) (hkℓ : 4 * k ≤ ℓ) (hc1 : 30 - 3 * k ≤ c) (hc2 : c ≤ -k - 20)
    (h : Side ⟨τ + x, o, 0, 0, ℓ, s, c⟩ τ q v V δ (4 * s) (2 * ℓ)) (hd0 : Far 0 d) (hdτ : Far τ d) (hV : ∀ w ∈ V, w ∈ Y ∧ |w 0| ≤ ℓ / 2)
    (hin : ∀ z : R2d, |z 0| ≤ ℓ / 2 + 10 → -(3 * k) ≤ z 1 → z 1 ≤ k + 1 - η → z ∈ hull Y)
    (hp : p₀ ∈ latVec 0) (hp0 : |p₀ 0 - v 0 - x₀| ≤ s) (hp1 : |p₀ 1 - v 1 - (k + 1 + δ)| ≤ s) :
    volume.real (badSet τ (cellD 0 d) (cellD τ d) 0 ℓ k V v) ≤
      volume.real ({z ∈ hull Y | |pos 0 0 z| ≤ ℓ / 2 ∧ c - 10 ≤ lvl 0 0 z} \ (Cut.mk (τ + x) o 0 0 ℓ s c).lowD d) +
        (2 * (4 * s * (8 * k + 2)) + ((2 * δ + 6 * s) * ℓ + (ℓ + 3) * (√3 / 4))) := by
  set Q : Cut := ⟨τ + x, o, 0, 0, ℓ, s, c⟩ with hQ
  set M := {z ∈ hull Y | |pos 0 0 z| ≤ ℓ / 2 ∧ c - 10 ≤ lvl 0 0 z} \ Q.lowD d
  have hs0 : 0 < s := by linarith
  have hP := far_tile hd0
  have r3 := Real.sqrt_nonneg 3
  obtain ⟨J, hJ, -, hJc⟩ := ints (p₀ 0 - v 0) (L := ℓ / 2 + 1) (by linarith)
  set T : ℤ → Set R2d := fun j => {z | z - (p₀ + !₂[(j : ℝ), 0]) ∈ cellD 0 d ∧ (p₀ + !₂[(j : ℝ), 0]) 1 < z 1}
  set S := {z | (-(ℓ / 2) ≤ pos v 0 z ∧ pos v 0 z ≤ ℓ / 2) ∧ k + 1 - δ - 5 * s ≤ lvl v 0 z ∧ lvl v 0 z ≤ k + 1 + δ + s} with hS
  have hsub : badSet τ (cellD 0 d) (cellD τ d) 0 ℓ k V v ⊆
      Exchange.Blk.mo Q.o (Q.θ - τ) q ⁻¹' (M ∪ (ends Q (4 * s) k ∪ Exchange.Mv.highD Q d)) ∪ (S ∪ ⋃ j ∈ J, T j) := by
    rintro z ⟨hz, h4, h5⟩
    obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
    rcases le_or_gt (lvl v 0 z) (k + 1 - δ - 5 * s) with hz | hz
    · refine Or.inl ?_
      have hn1 := norm_le_frame 0 (z - v)
      rw [shift_ps, shift_lv] at hn1
      have hn2 : |lvl v 0 z| ≤ 4 * k := abs_le.2 ⟨h2, h3⟩
      obtain ⟨a, ha, hac, hga⟩ := h.key hdτ (z := z) (by linarith) (k := k) (by change c + 4 * s ≤ -k; linarith) fun t ht ht1 ht2 =>
        h5 t ht ((shift_lv 0 t v).ge.trans ht1) ht2
      have hn := h.near z (by linarith)
      set g := Exchange.Blk.mo Q.o (Q.θ - τ) q z with hg
      obtain ⟨n0, n1⟩ := LatK.abs_coord_le (g - z - (δ • e (Q.φ + π / 2) - v))
      have n0 := abs_le.1 (n0.trans hn)
      have n1 := abs_le.1 (n1.trans hn)
      simp only [hQ, zero_add, PiLp.sub_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, cos_pi_div_two, sin_pi_div_two, smul_eq_mul, mul_zero, mul_one] at n0 n1
      have h6 := Cut.dist_le_of_mem_D hga
      have h7 := Cut.lv_sub_le (Q := Q) a g
      rw [dist_comm] at h7
      have h8 : c < Q.lv a := hac
      rw [show Q.lv g = g 1 from lv1 g] at h7
      rw [ps0, abs_le] at h1
      rw [lv0] at hz h2
      by_cases hlow : g ∈ Q.lowD d
      · exact Or.inr (Or.inr (Set.mem_biUnion (show a ∈ {a ∈ Q.lat | Q.c < Q.lv a} from ⟨ha, hac⟩) ⟨hga, hlow⟩))
      have g0 : |g 0| ≤ ℓ / 2 + 4 * s := abs_le.2 ⟨by linarith, by linarith⟩
      by_cases hps : |g 0| ≤ ℓ / 2
      · exact Or.inl ⟨⟨hin g (by linarith) (by linarith) (by linarith), by rwa [ps1], by rw [lv1]; linarith⟩, hlow⟩
      · refine Or.inr (Or.inl ?_)
        change (ℓ / 2 ≤ |pos 0 0 g| ∧ |pos 0 0 g| ≤ ℓ / 2 + 4 * s) ∧ |lvl 0 0 g| ≤ _
        rw [ps1, lv1]
        exact ⟨⟨(not_le.1 hps).le, g0⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine Or.inr ?_
    rcases le_or_gt (lvl v 0 z) (k + 1 + δ + s) with hz' | hz'
    · exact Or.inl ⟨abs_le.1 h1, hz.le, hz'⟩
    refine Or.inr ?_
    rw [lv0] at hz'
    rw [ps0, abs_le] at h1
    rw [abs_le] at hp0 hp1
    obtain ⟨_, ⟨a, b, rfl⟩, hzp⟩ := hP.cover p₀ z
    set p := p₀ + ((a : ℝ) • e 0 + (b : ℝ) • e (0 + π / 3)) with hpd
    have c0 : p 0 = p₀ 0 + (a + b / 2) := by simp [hpd]; ring
    have c1 : p 1 = p₀ 1 + b * (√3 / 2) := by simp [hpd]
    have t1 := abs_le.1 (Mn.cellD_low d _ hzp)
    rw [PiLp.sub_apply] at t1
    have hb0 : ¬ 1 ≤ b := fun hb => by
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hb2 : √3 / 2 ≤ b * (√3 / 2) := by nlinarith
      refine h4 p ?_ (by rw [lv0]; linarith) (fun w hw => ?_) hzp
      · rw [mem_unitLattice_iff_sub, sub_zero]
        exact add_mem hp ⟨a, b, rfl⟩
      · have h6 := row_far hY hη hηs hs hδ htop hrim (u := p - v) (hV w hw).1 (hV w hw).2 (a := a) hb
          (by rw [PiLp.sub_apply, abs_le]; constructor <;> linarith) (by rw [PiLp.sub_apply]; linarith)
        rwa [dist_eq_norm, sub_sub, add_comm v w, ← dist_eq_norm] at h6
    have hb1 : ¬ b ≤ -1 := fun hb => by
      have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast hb
      nlinarith [t1.2]
    obtain rfl : b = 0 := by omega
    have ep : p = p₀ + !₂[(a : ℝ), 0] := by
      rw [hpd]
      congr 1
      apply ext2 <;> simp
    have t0 := abs_le.1 ((LatK.abs_coord_le (z - p)).1.trans (hP.small _ hzp))
    rw [PiLp.sub_apply] at t0
    push_cast at c0 c1
    exact Set.mem_biUnion ((hJ a).2 (abs_le.2 ⟨by linarith, by linarith⟩)) (show z - _ ∈ _ ∧ (_ : R2d) 1 < _ from ep ▸ ⟨hzp, by linarith⟩)
  have hδ0 := h.δ0
  have hℓ0 : 0 ≤ ℓ := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans (add_le_add ?_ ?_))))
  · rw [Exchange.Blk.vol_mo_preimage]
    refine (measure_union_le _ _).trans (add_le_add (ENNReal.ofReal_toReal ?_).ge ((measure_union_le _ _).trans ?_))
    · exact ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono fun z hz => hz.1.1)
    · rw [Exchange.Mv.volume_highD, add_zero]
      exact volume_ends Q (by linarith) (by linarith)
  · rw [hS, rect_area v 0 (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (measure_biUnion_finset_le J T).trans ((Finset.sum_le_sum fun j _ => top_tile hP _).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end Rf
open Rf
open Classical in
set_option maxHeartbeats 800000 in
theorem rimFlat : RimFlat := by
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C₂, hC₂, hcount⟩ := IsCut.count_above
  refine ⟨70 + C₂ * (|K| + 4) + 48, by positivity, 1 / 40960, by norm_num, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨R, hR, r, hr, hmov⟩ := moves τ₀ hτ₀ (10 * η) (by positivity)
  refine ⟨r, hr, R + 100, ?_⟩
  intro Y 𝒯 ℓ k m θ τ x₀ o hY hD hadm hk hkℓ hm htop hin hfit hrim hτ hθ
  obtain ⟨x, o', hx, ho, hL⟩ := recenter o hθ
  rw [hL] at hfit
  obtain ⟨s, hs⟩ : ∃ s, s = 10 * η := ⟨_, rfl⟩
  rw [← hs] at hmov hx
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 / 4096 := by linarith
  have hηs : η ≤ s := by linarith
  obtain ⟨c, hc1, hc2, hQ⟩ := hcut Y 𝒯 hY hD 0 0 ℓ (10 - 3 * k) (-k) s m (τ + x) o' (by linarith) (by linarith) hs0.le (by linarith) hm
    ⟨fun T hT _ => hadm T hT, fun z hz => hD.cover.ge (by
      obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
      rw [ps1] at h1
      rw [lv1] at h2 h3
      exact hin z h1 (by linarith) (by linarith))⟩ (hfit.mono subset_rfl hηs le_rfl)
  set Q := Cut.mk (τ + x) o' 0 0 ℓ s c with hQdef
  set δ := 8 * √s with hδ
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hsp : 0 < √s := Real.sqrt_pos.2 hs0
  have hss : √s ≤ 1 / 64 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hsδ : s ≤ √s := by nlinarith
  have hYt : ∀ y ∈ Y, |y 0| ≤ ℓ / 2 + 10 → y 1 ≤ k + 1 + η := fun y hy => htop y (subset_convexHull ℝ _ hy)
  obtain ⟨d, hd0, hdτ, hgen⟩ := Mn.exists_far Y 0 τ
  have hab : ∀ {p}, Q.Above p → c - 1 / 100 < lvl 0 0 p := fun h => by
    have h' := h.lv_gt (show Q.σ ≤ 1 / 100 by rw [hQdef]; change s ≤ 1 / 100; linarith)
    simpa only [hQdef, Cut.lv] using h'
  set V : Finset R2d := {p ∈ Y | |pos 0 0 p| ≤ ℓ / 2 ∧ Q.Above p}
  have hVm : ∀ p ∈ V, p ∈ Y ∧ |p 0| ≤ ℓ / 2 ∧ |p 1| ≤ 4 * k - 2 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    have h4 := hab h3
    rw [ps1] at h2
    rw [lv1] at h4
    exact ⟨h1, h2, abs_le.2 ⟨by linarith, by linarith [hYt p h1 (by linarith)]⟩⟩
  have hskew : Q.Skew d := far_skew hdτ Q (by
    change |τ + x - τ| ≤ _
    rw [add_sub_cancel_left]
    exact hx.trans ((div_le_self hs0.le (by linarith)).trans (by linarith)))
  have hN := hcount Y 𝒯 Q _ (4 * k) hY hD (by change 1 ≤ ℓ; linarith) hs0.le (by change s ≤ _; linarith) (by linarith) hQ (fun T hT _ => hadm T hT)
    (fun y hy _ (h2 : |pos 0 0 y| ≤ ℓ / 2 + 4) => by
      rw [ps1] at h2
      change lvl 0 0 y ≤ c + _
      rw [lv1]
      linarith [hYt y hy (by linarith)]) d hskew hgen
  set F : Finset R2d := {p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)}
  set X := exIn 𝒯 (slab 0 0 (ℓ / 2) (-(3 * k)) (k + 1 + η)) with hX
  have hex : ∑ T ∈ Q.up 𝒯, exF T ≤ X := by
    refine Price.Ex_le_exIn (fun T hT => ?_) fun T hT _ => hadm T hT
    obtain ⟨h1, h2, h3, p, hp, hpa⟩ := Cut.mem_up.1 hT
    have hcT := Cut.centroid_mem (hD.triple T h1).2.1
    have h4 := hab hpa
    have h5 := h2.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) hcT
    have h6 : lvl 0 0 p - lvl 0 0 (centroid T) ≤ _ := Cut.lv_sub_le (Q := Q) p (centroid T)
    have h7 : |pos 0 0 (centroid T)| ≤ ℓ / 2 := h3
    have h8 := htop _ (convexHull_mono (Finset.coe_subset.2 (hD.triple T h1).1) hcT) (by rw [← ps1]; linarith)
    exact ⟨h1, mem_slab.2 ⟨h7, by linarith, by rwa [lv1]⟩⟩
  have hf : ℓ - 3 ≤ F.card := by
    obtain ⟨J, hJ, hJc, -⟩ := ints x₀ (L := ℓ / 2 - 1) (by linarith)
    choose! g hg using hrim
    have hg' := fun j hj => hg j (((hJ j).1 hj).trans (by linarith))
    have h1 : J.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn g (fun j hj => ?_) fun i hi j hj hij => ?_
      · have h2 := (hJ j).1 hj
        obtain ⟨h3, h4, h5, h6⟩ := hg' j hj
        rw [abs_le] at h2 h5
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h3, ⟨?_, Or.inl ?_⟩, h4⟩)
        · change |pos 0 0 _| ≤ ℓ / 2
          rw [ps1]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · change c + 3 < lvl 0 0 _
          rw [lv1]
          linarith
      · have h2 := abs_le.1 (hg' i hi).2.2.1
        have h3 := abs_le.1 (hg' j hj).2.2.1
        rw [hij] at h2
        have h4 : (i : ℝ) < j + 1 := by linarith
        have h5 : (j : ℝ) < i + 1 := by linarith
        norm_cast at h4 h5
        omega
    have h2 : (J.card : ℝ) ≤ F.card := Nat.cast_le.2 h1
    linarith
  have hk0 : 0 < k := by linarith
  have hη0 := Real.sqrt_nonneg η
  have hη2 := Real.sq_sqrt hη.le
  have hsη : √s ≤ 4 * √η := (Real.sqrt_le_left (by positivity)).2 (by linarith)
  have hsη' : s ≤ √η := by nlinarith [(Real.sqrt_le_left (x := η) (y := 1 / 10) (by norm_num)).2 (by linarith)]
  have hμ : 0 ≤ m / k := div_nonneg hm hk0.le
  set U := √η * ℓ + m / k + k + 1 with hU
  have hu : 0 ≤ √η * ℓ := mul_nonneg hη0 (by linarith)
  have hE : K * (s * ℓ + m / (-k - (10 - 3 * k)) + 1) + 4 * k + 1 ≤ (|K| + 4) * U := by
    have h1 : m / (-k - (10 - 3 * k)) ≤ m / k := div_le_div_of_nonneg_left hm hk0 (by linarith)
    have h2 : s * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right hsη' (by linarith)
    have h3 : 0 ≤ s * ℓ + m / (-k - (10 - 3 * k)) + 1 := add_nonneg (add_nonneg (mul_nonneg hs0.le (by linarith)) (div_nonneg hm (by linarith))) zero_le_one
    linarith [mul_le_mul (le_abs_self K) (show _ ≤ U by linarith) h3 (abs_nonneg K)]
  have hB : 2 * (4 * s * (8 * k + 2)) + (2 * δ + 6 * s) * ℓ + 6 * (√3 / 4) ≤ 70 * U := by
    have h1 : (2 * δ + 6 * s) * ℓ ≤ 70 * √η * ℓ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hs1 hk0.le]
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun T hT => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  have hN' := (add_le_add_right (mul_le_mul_of_nonneg_left hf (by positivity)) _).trans (hN.trans (add_le_add hex (mul_le_mul_of_nonneg_left hE hC₂)))
  set t : R2d := δ • e (Q.φ + π / 2) - Q.o with ht
  have hfin := Ge.flat (far_tile hd0) (Mn.cellD_low d) (far_tile hdτ) (K := ⟨0, ℓ, k, R, X + (70 + C₂ * (|K| + 4)) * U, V,
      fun v => (∃ p ∈ latVec 0, ‖v - -!₂[x₀, k + 1 + δ] - p‖ ≤ s) ∧ ∃ q ∈ latVec τ, ‖v - t - q‖ ≤ s⟩)
    ⟨⟨hY.mono fun p hp => (hVm p hp).1, fun p hp => ?_, fun z => ?_, ?_⟩, fun p hp => (lv1 p).symm ▸ (hVm p hp).2.2, by change 1 ≤ ℓ; linarith, hR,
      by change R + 10 ≤ k; linarith, by positivity⟩ (by rw [zero_add])
  · rw [le_div_iff₀ (by change 0 < ℓ; linarith)] at hfin
    change _ ≤ X + _ + 48 * k at hfin
    linarith
  · rw [ps1, lv1]
    exact ⟨(hVm p hp).2.1, (hVm p hp).2.2.trans (by change _ ≤ 4 * k; linarith)⟩
  · obtain ⟨v, hv, ⟨p, hp, h1⟩, q, hq, h2⟩ := hmov τ hτ (-!₂[x₀, k + 1 + δ] - z) (t - z)
    exact ⟨v + z, by rwa [dist_eq_norm, add_sub_cancel_right], ⟨p, hp, by convert h1 using 2; abel⟩,
      q, hq, by convert h2 using 2; abel⟩
  · rintro v ⟨⟨p, hp, hvp⟩, q, hq, hvq⟩
    have hside : Side Q τ q v V δ (4 * s) (2 * ℓ) := mkSide rfl rfl rfl ho hs0 hs1 (by linarith) hx (by positivity) (by rw [hδ, mul_pow, hsq]; norm_num) (by linarith)
      hq hvq fun w hw => (Finset.mem_filter.1 hw).2.2
    obtain ⟨n0, n1⟩ := LatK.abs_coord_le (v - -!₂[x₀, k + 1 + δ] - p)
    have n0 := abs_le.1 (n0.trans hvp)
    have n1 := abs_le.1 (n1.trans hvp)
    simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at n0 n1
    have hb := bad_le hY hη hηs hs1 (by linarith) htop hrim (by linarith) hkℓ (by linarith) hc2 hside hd0 hdτ (fun w hw => ⟨(hVm w hw).1, (hVm w hw).2.1⟩) hin hp
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    change _ - √3 / 2 * (V.card : ℝ) + _ ≤ _ at hN'
    refine (hb.trans (add_le_add (sub_le_iff_le_add.1 (le_sub_iff_add_le.2 hN')) le_rfl)).trans ?_
    change _ ≤ √3 / 2 * (V.card : ℝ) + (X + _)
    linarith
end
end E99Hoop.Slim.S12
end

section -- E99Hoop.Block.Main
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
theorem blockPrice_of {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hE : BlockExists) (hP : Zigzag.PriceBounds b) (hZ : Zigzag.SawtoothWall) (hF : Box.PairFloor b) (hO : RimOther b)
    (hW : RimOwn) (hC : Calibration) (hV : VectorExists) (hU : PairSupply) : Rim.BlockPrice b := by
  obtain ⟨σ₁, hσ₁, C₁, hC₁, hE⟩ := hE
  obtain ⟨C, hC0, η₀, hη₀, hL⟩ := Pr.limit_price hb hb2 hP hZ hF hO hW hC hV hU hC₁
  refine ⟨C + 2, fun ι hι hι1 => ⟨min (min η₀ σ₁) 1, by positivity, fun η hη hη0 τ₀ hg hnc => ?_⟩⟩
  have e1 : η ≤ η₀ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ σ₁ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 := hη0.trans (min_le_right _ _)
  obtain ⟨r, hr, hL⟩ := hL τ₀ hg hnc η hη e1
  refine ⟨r, hr, 1, one_pos, fun K Λ B₀ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose A H a N i θ τ p h1 h2 h3 h4 _ h6 h7 h8 h9 h10 h11 h12 using fun n : ℕ => hcon n
  have hs : 0 < ι + √η := by positivity
  have h3b : 0 < √3 * b := by positivity
  have hD : ∀ n, 0 < (H n).D := fun n => lt_of_lt_of_le (by norm_num) (H n).big
  have hR : ∀ n, 0 < √(H n).D := fun n => Real.sqrt_pos.2 (hD n)
  have hΛ : 0 < Λ := by
    by_contra h
    have h5 : Λ * (N 0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Nat.cast_nonneg _)
    linarith [h2 0, hR 0]
  obtain ⟨⟨lam, u, W⟩, ⟨⟨hl1, -⟩, hu, -, hW2⟩, ψ₀, hψ₀, hlim⟩ := (isCompact_Icc.prod ((isCompact_sphere (0 : R2d) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := √3 * b)))).tendsto_subseq
    (x := fun n => ((N n : ℝ) / √(H n).D, e ((H n).α (i n) + π), min (w (τ n)) (√3 * b))) (s := Set.Icc (1 / Λ) Λ ×ˢ _) fun n => by
      refine ⟨⟨?_, ?_⟩, ?_, le_min (w_nonneg _) h3b.le, min_le_right _ _⟩
      · rw [div_le_div_iff₀ hΛ (hR n)]
        linarith [h2 n]
      · rw [div_le_iff₀ (hR n)]
        exact h3 n
      · rw [mem_sphere_zero_iff_norm, norm_e]
  obtain ⟨t1, t23⟩ := Prod.tendsto_iff _ _ |>.1 hlim
  obtain ⟨t2, t3⟩ := Prod.tendsto_iff _ _ |>.1 t23
  obtain ⟨φ, -, hφ⟩ := exists_e_eq (v := u) (by simpa using hu)
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hl1
  let S : Runs :=
    { A := fun n => A (ψ₀ n)
      H := fun n => H (ψ₀ n)
      a := fun n => a (ψ₀ n)
      N := fun n => N (ψ₀ n)
      i := fun n => i (ψ₀ n)
      φ := φ
      lam := lam
      K := K
      lam_pos := hlam
      top := tendsto_atTop_mono (fun n => (Nat.cast_le.2 (hψ₀.id_le n)).trans (h1 (ψ₀ n))) tendsto_natCast_atTop_atTop
      len := t1
      turn := fun n => h4 (ψ₀ n)
      lo := fun n => h7 (ψ₀ n)
      hi := fun n => h8 (ψ₀ n)
      dir := by
        rw [← hφ]
        exact t2 }
  obtain ⟨ψ, hψ, X, hX⟩ := hE S ι η (√3 * b * Λ) (fun n => θ (ψ₀ n)) (fun n => p (ψ₀ n)) hι hι1 hη e3
    ((mul_le_mul_of_nonneg_right (hι1.trans (by norm_num)) hη.le).trans ((one_mul η).le.trans e2)) (fun n => h6 (ψ₀ n)) fun n => by
      refine (h12 (ψ₀ n)).le.trans ?_
      have g1 : min (w (τ (ψ₀ n))) (√3 * b) - (C + 2) * (ι + √η) ≤ √3 * b := by
        have : 0 ≤ (C + 2) * (ι + √η) := by positivity
        linarith [min_le_right (w (τ (ψ₀ n))) (√3 * b)]
      calc _ ≤ √3 * b * (N (ψ₀ n) : ℝ) := mul_le_mul_of_nonneg_right g1 (Nat.cast_nonneg _)
        _ ≤ √3 * b * (Λ * √(H (ψ₀ n)).D) := mul_le_mul_of_nonneg_left (h3 _) h3b.le
        _ = _ := (mul_assoc _ _ _).symm
  have t1' : Tendsto (fun n => (N (ψ₀ (ψ n)) : ℝ) / √(H (ψ₀ (ψ n))).D) atTop (𝓝 lam) := t1.comp hψ.tendsto_atTop
  have t3' : Tendsto (fun n => min (w (τ (ψ₀ (ψ n)))) (√3 * b)) atTop (𝓝 W) := t3.comp hψ.tendsto_atTop
  have low := hL (S.comp hψ) ι ((fun n => θ (ψ₀ n)) ∘ ψ) (fun n => τ (ψ₀ (ψ n))) X (W - ι) B₀ hι hι1 hX (fun n => h9 _) (fun n => h10 _) (fun n => h11 _)
    ((t3'.eventually_const_lt (show W - ι < W by linarith)).mono fun n hn => hn.le.trans (min_le_left _ _)) (by linarith)
  have up : X.μ.real Set.univ ≤ (W - (C + 2) * (ι + √η)) * lam := by
    refine le_of_forall_pos_le_add fun ε hε => X.mass _ ?_
    filter_upwards [((t3'.sub_const ((C + 2) * (ι + √η))).mul t1').eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
    have g1 := hR (ψ₀ (ψ n))
    rw [← mul_div_assoc, div_lt_iff₀ g1] at hn
    exact (h12 (ψ₀ (ψ n))).le.trans hn.le
  have h13 : (W - ι - C * (ι + √η)) * lam ≤ (W - (C + 2) * (ι + √η)) * lam := low.trans up
  have h14 := le_of_mul_le_mul_right h13 hlam
  have h15 : 0 < √η := Real.sqrt_pos.2 hη
  linarith
theorem blockPrice_wave {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hw : ExistsWave b) : Rim.BlockPrice b :=
  blockPrice_of hb hb2 (blockExists_of hullLocal column) (Zigzag.priceBounds hb hw) (Zigzag.sawtoothWall hb hw) (Box.pairFloor hb hw) (rimOther hw) rimOwn calibration vectorExists pairSupply
theorem blockPrice (hw : ExistsWave 0.2044) : Rim.BlockPrice 0.2044 := blockPrice_wave (by norm_num) (by norm_num) hw
end
end E99Hoop.Block
end

section -- E99Hoop.Slim.S06.BoxB
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Slim.S06
noncomputable section
theorem star {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : b ≤ cStar := S12.cStarFloor_of (S12.wallWindow_of S12.skinCount) hb hw
section box
open Box
open Box.Mo in
theorem lemmaA_of' {b : ℝ} (hb19 : 19 / 100 ≤ b) (hz : ZigzagWall) (hw : ExistsWave b) (hs : SideFits) (hb : PairFloor b) : LemmaA := by
  intro G R Y o tri μ _ hL K P L x c hx hPL hc hdP hdL hflat hfL hfP
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hlow : b ≤ cStar := star (by linarith) hw
  have hup : cStar ≤ (3 - √3) / 4 := cStarUpper_holds
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = γ - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (φ + π / 2) := by rw [hγ, hφ, sub_add_cancel]
  have hc1 : c 1 = ‖c‖ * Real.cos φ := by
    have h1 := congrArg (fun v : R2d => v 1) hν
    simp only [PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two] at h1
    rw [← h1, mul_inv_cancel_left₀ hc0.ne']
  rcases le_total (Real.cos φ) (1 / 2) with hsmall | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : cStar * Real.cos φ ≤ b := by nlinarith
    rw [hc1]
    nlinarith
  · obtain ⟨η₁, hη₁, C, hC⟩ := zigzag_price hz
    have hcos := Real.cos_le_one φ
    have key : Real.cos φ * cStar ≤ 1 / ‖c‖ := by
      refine Price.density_ge (K := |C|) (k := 4) (by norm_num) hflat.dens fun h hh hh8 => ?_
      set η := min 1 η₁ * h ^ 2 with hηdef
      have hm : 0 < min 1 η₁ := lt_min one_pos hη₁
      have hh1 : h ^ 2 ≤ h := by nlinarith
      have hη : 0 < η := by positivity
      have hηh2 : η ≤ h ^ 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left 1 η₁) (sq_nonneg h)
        linarith
      have hηη : η ≤ η₁ := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 η₁) (sq_nonneg h)
        nlinarith
      have hsq : √η ≤ h := by
        rw [← Real.sqrt_sq hh.le]
        exact Real.sqrt_le_sqrt hηh2
      obtain ⟨ℓ₀, hW⟩ := hC η hη hηη
      filter_upwards [scale_price hs hL K hx hc hdP hdL hflat hfL hfP hν hbig hη (by linarith) hW, self_mem_nhdsWithin] with ρ h1 hρ
      have hρ : 0 < ρ := hρ
      have h2 : C * √η ≤ |C| * h := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg C))
      have h3 : Real.cos φ * (C * √η) ≤ |C| * h := by
        have h4 : 0 ≤ |C| * h := by positivity
        nlinarith
      calc (Real.cos φ * cStar - |C| * h) * ρ ≤ Real.cos φ * (cStar - C * √η) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
        _ ≤ _ := h1
        _ ≤ _ := measureReal_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) (measure_ne_top _ _)
    rw [le_div_iff₀ hc0] at key
    rw [hc1]
    linarith
theorem short_boxes' {b₀ : ℝ} (hb19 : 19 / 100 ≤ b₀) (hz : ZigzagWall) (hw : ExistsWave b₀) {c₂ : ℝ}
    (hlim : ∀ (κ b M η η₂ : ℝ), 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 ≤ M → 0 ≤ η → 0 ≤ η₂ → η₂ ≤ c₂ →
      ∀ (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (a : ℕ → R2d) (ℓ H x : ℕ → ℝ), (∀ n, Sep (Y n : Set R2d)) → (∀ n, IsDelaunay (Y n) (tri n)) →
        (∀ n, 1 ≤ ℓ n) → Tendsto ℓ atTop atTop → (∀ n, |x n| ≤ 1 / 100) → (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) →
        (∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure R2d), IsFiniteMeasure μ ∧
          Nonempty (BoxLim κ b M Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ))
    {κ ε η η₂ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hε : 0 < ε) (hε1 : ε < 1 / 100) (hη : 0 < η) (hη₂ : 0 < η₂) (hη₂c : η₂ ≤ c₂) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) (ℓ H x : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ 1 / 100 → ℓ * |x| ≤ η →
      GoodBox κ (κ * b₀ / 16) η₂ η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : b₀ ≤ cStar := star (by linarith) hw
  have hup := Fin.cStar_le
  by_contra hcon
  push Not at hcon
  choose Y 𝒯 a ℓ H x h1 h2 h3 h4 h5 h6 h7 using fun n : ℕ => hcon ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => by linarith [h3 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htop : Tendsto ℓ atTop atTop := tendsto_atTop_mono (fun n => by linarith [h3 n]) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ b₀ (cStar - ε) η η₂ hκ hκ1 (by linarith) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x h1 h2 hℓ1 htop h4 h6 h7
  have hdL : Limit.Near (ℓ ∘ φ) (BL.K.dir BL.L) fun _ => π / 6 := by
    refine BL.dirL.trans (BL.lim.pos.mono fun n hn => hn.le) ⟨η, Eventually.of_forall fun n => ?_⟩
    have h8 : tiltDist (π / 6 + (x ∘ φ) n) (π / 6) ≤ |x (φ n)| := (tiltDist_le_abs _ _).trans (le_of_eq (by simp))
    exact (mul_le_mul_of_nonneg_left h8 (by linarith [hℓ1 (φ n)] : 0 ≤ ℓ (φ n))).trans (h5 (φ n))
  have hpair : PairFloor b₀ := pairFloor (by linarith) hw
  have hV := Fin.vert (s := cStar) BL hκ (by linarith) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    lemmaA_of' hb19 hz hw sideFits hpair BL.lim BL.K BL.P BL.L z c hzr BL.ne hc BL.dirP hdL h8 h9 h10
  have h8 := vertFloor hV (by linarith)
  have h9 : μ.real (Box.rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  linarith [BL.mass]
theorem box_zero' {b₀ : ℝ} (hb19 : 19 / 100 ≤ b₀) (hz : ZigzagWall) (hw : ExistsWave b₀) : ∃ c₁ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∃ N₀ : ℝ, ∃ xB > 0, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) (ℓ H x : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ xB →
      GoodBox κ (κ * b₀ / 16) (c₁ * κ * η) η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : b₀ ≤ cStar := star (by linarith) hw
  have hup := Fin.cStar_le
  have hpair : PairFloor b₀ := pairFloor (by linarith) hw
  obtain ⟨c₂, hc₂, hlim⟩ := boxLimits
  obtain ⟨c₃, hc₃, hhalf⟩ := halves collarFits latticeUnique
  refine ⟨min c₂ c₃, lt_min hc₂ hc₃, fun κ hκ hκ1 ε hε hε1 η hη hη1 => ?_⟩
  have hκη : 0 < κ * η := mul_pos hκ hη
  have hη₂ : 0 < min c₂ c₃ * κ * η := by
    have := lt_min hc₂ hc₃
    positivity
  have hη₂c : min c₂ c₃ * κ * η ≤ c₂ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hκη.le).trans (mul_le_of_le_one_right hc₂.le (by nlinarith))
  have hη₂3 : min c₂ c₃ * κ * η ≤ c₃ * κ * η := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hκη.le
  generalize min c₂ c₃ * κ * η = η₂ at hη₂ hη₂c hη₂3 ⊢
  obtain ⟨N₀, hN₀, hshort⟩ := short_boxes' hb19 hz hw hlim hκ hκ1 hε hε1 hη hη₂ hη₂c
  refine ⟨N₀, ?_⟩
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (100 * ((n : ℝ) + 1)) := fun n => by positivity
  choose Y 𝒯 a₀ ℓ₀ H₀ x hsep hdel hℓ₀ hx hg₀ hb₀ using fun n : ℕ => hcon _ (hpos n)
  let Λ : ℕ → Set ℝ := fun n => {l | N₀ ≤ l ∧ ∃ (a : R2d) (H : ℝ), GoodBox κ (κ * b₀ / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H ∧
    exIn (𝒯 n) (boxPart a 0 l 0 H) ≤ (cStar - ε) * l}
  have hΛb : ∀ n, BddBelow (Λ n) := fun n => ⟨N₀, fun l hl => hl.1⟩
  have hΛn : ∀ n, (Λ n).Nonempty := fun n => ⟨ℓ₀ n, hℓ₀ n, a₀ n, H₀ n, hg₀ n, hb₀ n⟩
  have hΛ1 : ∀ n, 1 ≤ sInf (Λ n) := fun n => hN₀.trans (le_csInf (hΛn n) fun l hl => hl.1)
  choose ℓ hℓΛ hℓlt using fun n => exists_lt_of_csInf_lt (hΛn n) (show sInf (Λ n) < 1.01 * sInf (Λ n) by linarith [hΛ1 n])
  choose hℓN a H hgood hbad using hℓΛ
  have hmin : ∀ n l, N₀ ≤ l → l ≤ ℓ n / 2 → ∀ (a : R2d) (H : ℝ), GoodBox κ (κ * b₀ / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H →
      (cStar - ε) * l < exIn (𝒯 n) (boxPart a 0 l 0 H) := by
    intro n l h1 h2 a H h3
    by_contra h4
    have h5 := csInf_le (hΛb n) (show l ∈ Λ n from ⟨h1, a, H, h3, not_lt.1 h4⟩)
    linarith [hℓlt n, hΛ1 n]
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => hN₀.trans (hℓN n)
  have hx1 : ∀ n, |x n| ≤ 1 / 100 := fun n => (hx n).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have htop : Tendsto ℓ atTop atTop := by
    have h1 : ∀ n : ℕ, η * (100 * ((n : ℝ) + 1)) ≤ ℓ n := by
      intro n
      have h2 : η < ℓ n * |x n| := by
        by_contra h3
        exact absurd (hbad n) (not_le.2 (hshort _ _ _ _ _ _ (hsep n) (hdel n) (hℓN n) (hx1 n) (not_lt.1 h3) (hgood n)))
      have h3 : ℓ n * |x n| ≤ ℓ n * (1 / (100 * ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left (hx n) (by linarith [hℓ1 n])
      have h4 := h2.le.trans h3
      rwa [mul_one_div, le_div_iff₀ (by positivity)] at h4
    refine tendsto_atTop_mono h1 ?_
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 100) |>.const_mul_atTop hη
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ b₀ (cStar - ε) η η₂ hκ hκ1 (by linarith) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x hsep hdel hℓ1 htop hx1 hgood hbad
  have hV := Fin.vert (s := cStar - ε) BL hκ (by linarith) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    small_price sideFits hpair BL.lim BL.K BL.ne hzr hc BL.dirP BL.dirL h8 h9 h10 hκ hκ1 (ϑ := κ * b₀ / 16) (by have : 0 < κ * b₀ := mul_pos hκ (by linarith); linarith) hη₂ hη (by linarith) (by linarith)
      fun ρ hρ hρ1 => by
        filter_upwards [BL.lim.top.eventually_ge_atTop (N₀ / ρ), BL.lim.pos] with n h1 h2 a' h3
        rw [div_le_iff₀ hρ] at h1
        refine (hmin (φ n) _ h1 ?_ a' _ h3).le
        have : (ℓ ∘ φ) n * ρ ≤ (ℓ ∘ φ) n * (1 / 2) := mul_le_mul_of_nonneg_left hρ1 h2.le
        exact this.trans (le_of_eq (by simp [div_eq_mul_inv]))
  have h9 : μ.real (Box.rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h10 := vertFloor hV (by linarith)
  have hmass := BL.mass
  obtain ⟨lo, hi, g1, g2, g3, g4, g5, g6⟩ := vertStrip hV (by linarith) (by linarith)
  have hout : μ (Box.rect Hb)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, measureReal_compl BL.lim.isOpen.measurableSet]
    linarith
  have hgap : hi - lo ≤ 2 := g4.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  obtain ⟨n, ⟨u, w, hu, hwH, hhalves⟩, h11, h12⟩ := ((hhalf BL hκ hκ1 (by linarith) hη (by linarith) hη₂ hη₂3 (fun n => hgood (φ n)) g1 g2 g3 hgap g5 g6 hout).and
    ((BL.lim.top.eventually_ge_atTop (2 * N₀)).and BL.lim.pos)).exists
  simp only [Function.comp_apply] at hhalves h11 h12 hwH
  have hN : N₀ ≤ ℓ (φ n) / 2 := by linarith
  have b1 := hmin (φ n) _ hN le_rfl _ _ (hhalves 0 (Or.inl rfl))
  have b2 := hmin (φ n) _ hN le_rfl _ _ (hhalves (ℓ (φ n) / 2) (Or.inr rfl))
  have hsum : exIn (𝒯 (φ n)) (boxPart (a (φ n) + !₂[0, u]) 0 (ℓ (φ n) / 2) 0 (w - u)) +
      exIn (𝒯 (φ n)) (boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u)) ≤ exIn (𝒯 (φ n)) (boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n))) := by
    classical
    simp only [exIn, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T hT => ?_
    have hpos : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) → 0 ≤ exF T := fun hc =>
      ((hgood (φ n)).clean.1 T hT ⟨_, Price.centroid_mem_hull ((hdel (φ n)).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩).exF_nonneg
    by_cases c1 : centroid T ∈ boxPart (a (φ n) + !₂[0, u]) 0 (ℓ (φ n) / 2) 0 (w - u)
    · have c2 : centroid T ∉ boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u) := fun c2 => by
        have d1 := (Ha.mem_half.1 c1).2.1
        have d2 := (Ha.mem_half.1 c2).1
        linarith
      have c3 : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) := by
        obtain ⟨d1, d2, d3, d4⟩ := Ha.mem_half.1 c1
        exact Ha.mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [if_pos c1, if_neg c2, if_pos c3, add_zero]
    · by_cases c2 : centroid T ∈ boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u)
      · have c3 : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) := by
          obtain ⟨d1, d2, d3, d4⟩ := Ha.mem_half.1 c2
          exact Ha.mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
        rw [if_neg c1, if_pos c2, if_pos c3, zero_add]
      · rw [if_neg c1, if_neg c2, add_zero]
        split_ifs with c3
        · exact hpos c3
        · exact le_rfl
  have hb := hbad (φ n)
  linarith
theorem boxPrice_of' {b₀ : ℝ} (hb19 : 19 / 100 ≤ b₀) (hz : ZigzagWall) (hw : ExistsWave b₀) : BoxPrice b₀ := by
  obtain ⟨c₁, hc₁, h⟩ := box_zero' hb19 hz hw
  refine ⟨c₁, hc₁, fun κ hκ hκ1 ε hε hε1 => ⟨1 / 100, by norm_num, fun η hη hη1 => ?_⟩⟩
  obtain ⟨N₀, xB, hxB, h1⟩ := h κ hκ hκ1 ε hε hε1 η hη hη1
  refine ⟨N₀, xB, hxB, fun Y 𝒯 a β ℓ H x hsep hdel _ hℓ hx hg => ?_⟩
  have h2 := h1 _ _ _ ℓ H x (Mo.sep_mv hsep) (Mo.isDelaunay_mv hdel) hℓ hx (Mo.goodBox_zero hdel hg)
  rwa [Mo.exIn_box_zero hdel] at h2
theorem boxPrice' {b : ℝ} (hb : 19 / 100 ≤ b) (hw : ExistsWave b) : BoxPrice b := boxPrice_of' hb Zigzag.zigzagWall hw
end box
theorem eAt30 {b : ℝ} (hb : 19 / 100 ≤ b) (hw : ExistsWave b) : S12.EAt30 := S12.eAt30_of (S12.wallWindow_of S12.skinCount) (by linarith) (boxPrice' hb hw)
end
end E99Hoop.Slim.S06
end

section -- E99Hoop.Block.Closed
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Block
theorem rimPrice (hw : ExistsWave 0.2044) : RimPrice 0.2044 := ShortRun.rimPrice_of hw (blockPrice hw)
theorem blockPrice_real (hw : ExistsWave 0.2044) : ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η τ₀ M : ℝ, 0 < η → η ≤ η₀ → GoodTilt τ₀ →
    NoCoincidence τ₀ → ∃ (A : Finset R2d) (H : Rim.RimData A) (a : ℤ) (N : ℕ), M ≤ H.D ∧ (min (w τ₀) (√3 * 0.2044) - C * (ι + √η)) * N ≤ H.cost ι a N :=
  Rim.Ex.blockPrice_applies (blockPrice hw)
end E99Hoop.Block
end
