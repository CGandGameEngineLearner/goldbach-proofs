import Conjectures.TriangleLogSaving.Gi03.HDefs

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Group I: low zeros, arithmetic part (zero packing) -/

/-- A unit-window multiplicity bound controls the Poisson row at every scale up to one. -/
theorem I_poisson_packing {ι : Type*} (S : Finset ι) (γ w : ι → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) {M : ℝ} (hM : 0 ≤ M)
    (localMass : ∀ c : ℝ, Finset.sum (S.filter (fun j => |γ j - c| ≤ 1)) (fun j => w j) ≤ M)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) :
    Finset.sum S (fun j => w j * (4 / (4 + (a * (t - γ j)) ^ 2))) ≤ 32 * M / a := by
  classical
  let b (j : ι) := ⌊|γ j - t|⌋₊
  let K := S.sup b + 1
  let f (k : ℕ) : ℝ := 1 / (1 + a * k)
  have dec (k : ℕ) : 0 ≤ f k - f (k + 1) := by
    apply sub_nonneg.mpr
    dsimp [f]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have telesc (n : ℕ) : Finset.sum (Finset.range n) (fun k => f k - f (k + 1)) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have inside {j : ι} {k : ℕ} (hj : b j = k) :
      (k : ℝ) ≤ |γ j - t| ∧ |γ j - t| < k + 1 := by
    subst k
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have layer (k : ℕ) :
      Finset.sum (S.filter (fun j => b j = k)) (fun j => w j) ≤ 2 * M := by
    let L := S.filter (fun j => |γ j - (t - k)| ≤ 1)
    let R := S.filter (fun j => |γ j - (t + k)| ≤ 1)
    have sub : S.filter (fun j => b j = k) ⊆ L ∪ R := by
      intro j hj
      obtain ⟨hj, hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨lo, hi⟩ := inside hb
      by_cases dir : 0 ≤ γ j - t
      · rw [abs_of_nonneg dir] at lo hi
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hj, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · rw [abs_of_neg (lt_of_not_ge dir)] at lo hi
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    have un (j) (hj : j ∈ L ∪ R) : j ∈ S := by
      rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).1
    calc
      _ ≤ Finset.sum (L ∪ R) (fun j => w j) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hw _ (un j hj))
      _ ≤ Finset.sum L (fun j => w j) + Finset.sum R (fun j => w j) := by
        have h0 : 0 ≤ Finset.sum (L ∩ R) (fun j => w j) :=
          Finset.sum_nonneg (fun j hj => hw _ (Finset.mem_filter.mp ((Finset.mem_inter.mp hj).1)).1)
        have he : Finset.sum (L ∪ R) (fun j => w j) + Finset.sum (L ∩ R) (fun j => w j) =
            Finset.sum L (fun j => w j) + Finset.sum R (fun j => w j) := Finset.sum_union_inter
        linarith only [he, h0]
      _ ≤ 2 * M := by linarith only [localMass (t - k), localMass (t + k)]
  have point {j : ι} {k : ℕ} (hb : b j = k) :
      4 / (4 + (a * (t - γ j)) ^ 2) ≤ 16 / a * (f k - f (k + 1)) := by
    obtain ⟨lo, _⟩ := inside hb
    let v := a * |γ j - t|
    have hv : 0 ≤ v := mul_nonneg ha.le (abs_nonneg _)
    have hsq : (a * (t - γ j)) ^ 2 = v ^ 2 := by
      dsimp [v]; rw [mul_pow, mul_pow, sq_abs]; ring
    have u : a * k ≤ v := mul_le_mul_of_nonneg_left lo ha.le
    have ku : 0 ≤ a * k := by positivity
    have h₁ : 0 < 1 + a * k := by positivity
    have h₂ : 0 < 1 + a * ((k : ℝ) + 1) := by positivity
    have hprod : (1 + a * k) * (1 + a * ((k : ℝ) + 1)) ≤ (1 + v) * (2 + v) := by
      apply mul_le_mul (by linarith) (by nlinarith only [u, ha1]) h₂.le (by linarith)
    rw [hsq]
    have eq : 16 / a * (f k - f (k + 1)) = 16 / ((1 + a * k) * (1 + a * ((k : ℝ) + 1))) := by
      dsimp [f]
      push_cast
      field_simp [ha.ne', h₁.ne', h₂.ne']
      ring
    rw [eq, div_le_div_iff₀ (by positivity) (mul_pos h₁ h₂)]
    nlinarith only [hprod, sq_nonneg (v - 1)]
  have hm : ∀ j ∈ S, b j ∈ Finset.range K :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ Finset.sum (Finset.range K) (fun k => (2 * M) * (16 / a * (f k - f (k + 1)))) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ Finset.sum (S.filter (fun j => b j = k))
              (fun j => w j * (16 / a * (f k - f (k + 1)))) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (point (Finset.mem_filter.mp hj).2)
            (hw _ (Finset.mem_filter.mp hj).1)
        _ = (Finset.sum (S.filter (fun j => b j = k)) (fun j => w j)) *
              (16 / a * (f k - f (k + 1))) := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (layer k) (mul_nonneg (by positivity) (dec k))
    _ = (2 * M * (16 / a)) * (f 0 - f K) := by
      simp_rw [← mul_assoc]; rw [← Finset.mul_sum, telesc]
    _ ≤ 32 * M / a := by
      have hp : 0 ≤ f K := by dsimp [f]; positivity
      have hle : f 0 - f K ≤ 1 := by simpa [f] using hp
      calc _ ≤ (2 * M * (16 / a)) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
           _ = _ := by ring

/-- In the half plane re < 1 the signed order is the analytic order. -/
theorem I_dirichletOrder_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    GoldbachR581.dirichletOrder χ z =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℤ) := by
  have ha : AnalyticAt ℂ (DirichletCharacter.LFunction χ) z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      norm_num [he] at hz))
  have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

/-- Away from the zeros (and from the possible pole) the analytic order vanishes. -/
theorem I_order_eq_zero_of_ne_zero {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) {z : ℂ}
    (hz : z ≠ 1) (h : DirichletCharacter.LFunction ψ z ≠ 0) :
    analyticOrderNatAt (DirichletCharacter.LFunction ψ) z = 0 := by
  have ha : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl hz)
  have horder := (ha.analyticOrderAt_eq_zero).2 h
  simp [analyticOrderNatAt, horder]

end GIB.Harmonic
