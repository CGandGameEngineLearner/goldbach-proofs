import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Heat

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs TothBrownianWindowIntensity at 3ce03507647e.
   Fourier inversion at a general endpoint retains the phase of the rotation. -/

namespace DistantBridge.Fdd

open TothFarBridge TothHeatLine MeasureTheory
open scoped Topology Real NNReal ComplexConjugate
noncomputable section

variable {M d n : ℕ}

lemma signed_fourier {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    (∫ x in Set.Ioc (-π) π, wave (-(z:ℝ)*x) * (Real.exp (-t*energy x):ℂ)) =
      ((2*π*q t z.natAbs:ℝ):ℂ) := by
  have h := mass_fourier ⟨t,ht⟩ ⟨t,ht⟩ z.natAbs
  rw [self_rates ht]
  simp_rw [self_symbol ht] at h
  rcases le_total 0 z with hz|hz
  · have he : (z.natAbs:ℝ) = z := by rw [Nat.cast_natAbs,abs_of_nonneg hz]
    simp_rw [he] at h
    exact h
  have he (x : ℝ) : wave (-(z:ℝ)*x) * (Real.exp (-t*energy x):ℂ) =
      conj (wave (-(z.natAbs:ℝ)*x) * (Real.exp (-t*energy x):ℂ)) := by
    rw [Nat.cast_natAbs,abs_of_nonpos hz,Int.cast_neg,neg_neg]
    simp [wave,← Complex.exp_conj]
  simp_rw [he]
  rw [integral_conj,h,Complex.conj_ofReal]

def markZ (z : ℤ) (θ : Fin M → ℝ) (w : Counts M) :=
  if total w = z then wave (phase θ w) else 0

def ampZ (z : ℤ) (a : ℝ) (θ : Fin M → ℝ) : ℂ :=
  wave ((z:ℝ)*(angle θ).arg) * (Real.exp (-2*a*(M-‖angle θ‖)) : ℂ) *
    (q (a * ‖angle θ‖) z.natAbs : ℂ)

lemma cells_Z (a : ℝ≥0) (θ : Fin M → ℝ) (z : ℤ) :
    (∫ w, markZ z θ w ∂cells a M) = ampZ z a θ := by
  let Y := fun w : Counts M => wave ((total w:ℝ)*(-(angle θ).arg)) * wave (phase θ w)
  let c := wave ((z:ℝ) * (angle θ).arg)
  let t := (a:ℝ) * ‖angle θ‖
  let E := (Real.exp (-2*(a:ℝ)*(M-‖angle θ‖)):ℂ)
  have ht : 0 ≤ t := by unfold t; positivity
  have h := marked (cells a M) (fun w => total w - z) Y .of_discrete .of_discrete (by simp [Y])
  have hy (w : Counts M) : c * (if total w - z = 0 then Y w else 0) = markZ z θ w := by
    unfold markZ
    simp only [sub_eq_zero]
    split
    · next he =>
      unfold c Y
      rw [he, ← mul_assoc, ← wave_add, mul_neg, add_neg_cancel]
      simp [wave]
    · rw [mul_zero]
  have hx (x : ℝ) :
      (∫ w, wave (((total w - z:ℤ):ℝ)*x) * Y w ∂cells a M) =
        E * (wave (-(z:ℝ)*x) * (Real.exp (-t*energy x) : ℂ)) := by
    have he (w : Counts M) : wave (((total w - z:ℤ):ℝ)*x) * Y w =
        wave (-(z:ℝ)*x) * (wave ((total w:ℝ)*x) * Y w) := by
      rw [Int.cast_sub,sub_mul,sub_eq_neg_add,wave_add,neg_mul,mul_assoc]
    simp_rw [he]
    rw [integral_const_mul]
    unfold Y
    rw [rotated_char, self_symbol ht]
    simp only [Nat.cast_zero,neg_zero,zero_mul,show wave 0 = 1 by simp [wave],one_mul]
    unfold E
    ring
  simp_rw [hx] at h
  rw [integral_const_mul, signed_fourier ht] at h
  simp_rw [← hy]
  rw [integral_const_mul]
  apply mul_left_cancel₀ (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity) :
    ((2*π:ℝ):ℂ) ≠ 0)
  rw [mul_left_comm,← h]
  unfold c E t ampZ
  push_cast
  ring

variable {Ξ : Type} [MeasurableSpace Ξ]

omit [MeasurableSpace Ξ] in
lemma factor_Z {t : Fin n → ℚ} (g : Mesh 1 t) {N : Dir d → ℝ → Ξ → ℕ}
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    {b : ℝ} (hb : 0 < b) (u : Fin n → Fin d → ℝ) (ξ : Ξ) (z : Fin d → ℤ) :
    (if disp N ξ b = z then test t u (path N b ξ) else 0) =
      ∏ i, markZ (z i) (shifted b (coeff g.count g.index (fun j => u j i)))
        (increments N (b*g.width) g.count ξ i) := by
  simp only [markZ, endpoint g h0 hmono hb, Nat.cast_one,one_mul, marked_phase g h0 hmono hb,
    Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
  rw [← wave_sum, Finset.sum_comm, test, wave, mul_comm Complex.I]

lemma integral_Z {t : Fin n → ℚ} (g : Mesh 1 t) (u : Fin n → Fin d → ℝ)
    {b : ℝ} (hb : 0 < b) {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {N : Dir d → ℝ → Ξ → ℕ} (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun s => N i s ξ))
    (hlaw : JointLaw ν N) (z : Fin d → ℤ) :
    (∫ ξ, if disp N ξ b = z then test t u (path N b ξ) else 0 ∂ν) =
      ∏ i, ampZ (z i) (b*g.width) (shifted b (coeff g.count g.index (fun j => u j i))) := by
  let a : ℝ≥0 := ⟨b*g.width, (mul_pos hb g.hw).le⟩
  let f := fun i => markZ (z i) (shifted b (coeff g.count g.index (fun j => u j i)))
  let F := fun w : Fin d → Counts g.count => ∏ i, f i (w i)
  have hf : AEStronglyMeasurable F (ν.map (increments N a g.count)) :=
    Measurable.of_discrete.aestronglyMeasurable
  simp_rw [factor_Z g h0 hmono hb]
  change (∫ ξ, F (increments N a g.count ξ) ∂ν) = _
  rw [← integral_map (increments_measurable hN _ _).aemeasurable hf,
    map_increments hN hlaw a (mul_pos hb g.hw)]
  unfold F
  rw [integral_fintype_prod_eq_prod f]
  exact Finset.prod_congr rfl fun _ _ => cells_Z _ _ _

end
end DistantBridge.Fdd
