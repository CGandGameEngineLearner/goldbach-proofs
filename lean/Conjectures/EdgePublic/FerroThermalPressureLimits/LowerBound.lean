import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### 1D & 3D Discrete Dirichlet Sine Basis -/

/-- Normalized 1D Dirichlet sine mode on `{0, ..., m - 1}` with zero boundary at `-1` and `m`. -/
noncomputable def dirSin (m a x : ℕ) : ℝ :=
  Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sin (Real.pi * ((a : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1))

/-- Extended to `ℤ` with zero outside `[0, m)`. -/
noncomputable def dirSinExt (m a : ℕ) (x : ℤ) : ℝ :=
  if 0 ≤ x ∧ x < (m : ℤ) then dirSin m a x.toNat else 0

lemma dirSin_abs_le (m a x : ℕ) : |dirSin m a x| ≤ Real.sqrt (2 / ((m : ℝ) + 1)) := by
  unfold dirSin
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma sum_cos_dirichlet (m : ℕ) (k : ℤ) (hk0 : k ≠ 0) (hk_lt : k.natAbs < 2 * (m + 1)) :
    ∑ x ∈ Finset.range m, Real.cos (Real.pi * (k : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) =
      if Even k then (-1 : ℝ) else 0 := by
  set θ : ℝ := Real.pi * (k : ℝ) / ((m : ℝ) + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨n, hn⟩
    have heq : (k : ℝ) = (2 * n : ℤ) * ((m : ℝ) + 1) := by
      dsimp [θ] at hn
      field_simp [hm1_pos.ne', Real.pi_ne_zero] at hn
      push_cast; linarith
    have hint : k = (2 * n) * (m + 1 : ℤ) := by exact_mod_cast heq
    have hnab : k.natAbs = (2 * n).natAbs * (m + 1) := by
      rw [hint, Int.natAbs_mul]; congr 1
    have hdiv : 2 * (m + 1) ∣ k.natAbs := by
      rw [hnab, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl]; exact ⟨n.natAbs, by ring⟩
    have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    have := Nat.le_of_dvd hpos hdiv
    omega
  have hstep : ∀ x : ℕ, 2 * Real.sin (θ / 2) * Real.cos (θ * ((x : ℝ) + 1)) =
      Real.sin (θ * ((x : ℝ) + 3 / 2)) - Real.sin (θ * ((x : ℝ) + 1 / 2)) := by
    intro x
    have h := Real.sin_sub_sin (θ * ((x : ℝ) + 3 / 2)) (θ * ((x : ℝ) + 1 / 2))
    rw [show (θ * ((x : ℝ) + 3 / 2) + θ * ((x : ℝ) + 1 / 2)) / 2 = θ * ((x : ℝ) + 1) by ring,
        show (θ * ((x : ℝ) + 3 / 2) - θ * ((x : ℝ) + 1 / 2)) / 2 = θ / 2 by ring] at h
    linarith
  have htele : ∑ x ∈ Finset.range m, (Real.sin (θ * ((x : ℝ) + 3 / 2)) - Real.sin (θ * ((x : ℝ) + 1 / 2))) =
      Real.sin (θ * ((m : ℝ) + 1 / 2)) - Real.sin (θ / 2) := by
    have hg : ∀ N : ℕ, ∑ x ∈ Finset.range N, (Real.sin (θ * ((x : ℝ) + 3 / 2)) - Real.sin (θ * ((x : ℝ) + 1 / 2))) =
        Real.sin (θ * ((N : ℝ) + 1 / 2)) - Real.sin (θ / 2) := fun N => by
      induction N with
      | zero => simp; ring_nf
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    exact hg m
  have hmul : 2 * Real.sin (θ / 2) *
      ∑ x ∈ Finset.range m, Real.cos (Real.pi * (k : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) =
      Real.sin (θ * ((m : ℝ) + 1 / 2)) - Real.sin (θ / 2) := by
    rw [Finset.mul_sum, ← htele]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show Real.pi * (k : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1) = θ * ((x : ℝ) + 1) by dsimp [θ]; ring]
    exact hstep x
  have htop : Real.sin (θ * ((m : ℝ) + 1 / 2)) = Real.sin ((k : ℝ) * Real.pi - θ / 2) := by
    congr 1; dsimp [θ]; field_simp [hm1_pos.ne']; ring
  rw [htop] at hmul
  have hval : Real.sin ((k : ℝ) * Real.pi - θ / 2) = (if Even k then -1 else 1) * Real.sin (θ / 2) := by
    have hshift : Real.sin ((k : ℝ) * Real.pi - θ / 2) = Real.sin (-(θ / 2) + (k : ℝ) * Real.pi) := by ring_nf
    rw [hshift, Real.sin_add_int_mul_pi, Real.sin_neg]
    by_cases he : Even k
    · rcases he with ⟨r, rfl⟩
      rw [ite_eq_left ⟨r, rfl⟩]
      have : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, zpow_mul]; norm_num
      rw [this]; ring
    · rw [ite_eq_right he]
      have ho : Odd k := Int.not_even_iff_odd.mp he
      rcases ho with ⟨r, rfl⟩
      have : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
      rw [this]; ring
  rw [hval] at hmul
  split_ifs at hmul ⊢
  · exact mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℝ)) hsin_ne) (by linarith)
  · exact mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℝ)) hsin_ne) (by linarith)

lemma dirSin_orthonormal (m : ℕ) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ x : Fin m, dirSin m a x.val * dirSin m b x.val = if a = b then 1 else 0 := by
  have hprod : ∀ x : ℕ, 2 * (Real.sin (Real.pi * ((a : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) *
      Real.sin (Real.pi * ((b : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1))) =
      Real.cos (Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) -
      Real.cos (Real.pi * (((a : ℤ) + (b : ℤ) + 2 : ℤ) : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) := by
    intro x
    set α := Real.pi * ((a : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1)
    set β := Real.pi * ((b : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1)
    have h1 := Real.cos_sub α β
    have h2 := Real.cos_add α β
    have e1 : α - β = Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1) := by
      dsimp [α, β]; push_cast; ring
    have e2 : α + β = Real.pi * (((a : ℤ) + (b : ℤ) + 2 : ℤ) : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1) := by
      dsimp [α, β]; push_cast; ring
    rw [← e1, ← e2]; linarith
  rw [Fin.sum_univ_eq_sum_range (fun x => dirSin m a x * dirSin m b x) m]
  have hpull : ∑ x ∈ Finset.range m, dirSin m a x * dirSin m b x =
      (1 / ((m : ℝ) + 1)) * ∑ x ∈ Finset.range m,
        (Real.cos (Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) -
         Real.cos (Real.pi * (((a : ℤ) + (b : ℤ) + 2 : ℤ) : ℝ) * ((x : ℝ) + 1) / ((m : ℝ) + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold dirSin
    have hsq : Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) :=
      Real.mul_self_sqrt (by positivity)
    calc dirSin m a x * dirSin m b x
        = (Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1))) *
            (Real.sin (Real.pi * ((a : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) *
             Real.sin (Real.pi * ((b : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1))) := by dsimp only [dirSin]; ring
      _ = (1 / ((m : ℝ) + 1)) * (2 * (Real.sin (Real.pi * ((a : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1)) *
            Real.sin (Real.pi * ((b : ℝ) + 1) * ((x : ℝ) + 1) / ((m : ℝ) + 1)))) := by rw [hsq]; ring
      _ = _ := by rw [hprod x]
  rw [hpull, Finset.sum_sub_distrib]
  have h2_sum := sum_cos_dirichlet m ((a : ℤ) + (b : ℤ) + 2) (by omega) (by omega)
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    have hev : Even ((a : ℤ) + (a : ℤ) + 2) := ⟨(a : ℤ) + 1, by ring⟩
    rw [h2_sum, ite_eq_left hev]
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]; ring
  · rw [ite_eq_right hab]
    have h1_sum := sum_cos_dirichlet m ((a : ℤ) - (b : ℤ)) (by omega) (by omega)
    rw [h1_sum, h2_sum]
    have hpar : Even ((a : ℤ) - (b : ℤ)) ↔ Even ((a : ℤ) + (b : ℤ) + 2) := by
      constructor <;> rintro ⟨r, hr⟩
      · exact ⟨r + (b : ℤ) + 1, by omega⟩
      · exact ⟨r - (b : ℤ) - 1, by omega⟩
    by_cases he : Even ((a : ℤ) - (b : ℤ))
    · rw [ite_eq_left he, ite_eq_left (hpar.mp he)]; simp
    · rw [ite_eq_right he, ite_eq_right (fun h => he (hpar.mpr h))]; simp

lemma dirSinExt_energy (m a : ℕ) (ha : a < m) :
    ∑ k ∈ Finset.range (m + 1), (dirSinExt m a (k : ℤ) - dirSinExt m a ((k : ℤ) - 1)) ^ 2 =
      2 * (1 - Real.cos (Real.pi * ((a : ℝ) + 1) / ((m : ℝ) + 1))) := by
  set θ := Real.pi * ((a : ℝ) + 1) / ((m : ℝ) + 1)
  have hrec : ∀ k : ℕ, k < m →
      dirSinExt m a ((k : ℤ) + 1) + dirSinExt m a ((k : ℤ) - 1) =
        2 * Real.cos θ * dirSin m a k := by
    intro k hk
    have h1 : dirSinExt m a ((k : ℤ) + 1) = dirSin m a (k + 1) := by
      unfold dirSinExt
      by_cases hkm : k + 1 < m
      · rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1
      · rw [ite_eq_right (by omega)]
        have hk1 : k + 1 = m := by omega
        unfold dirSin; rw [hk1, show Real.pi * ((a : ℝ) + 1) * ((m : ℝ) + 1) / ((m : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) * Real.pi by
          push_cast; field_simp]
        rw [Real.sin_nat_mul_pi, mul_zero]
    have h2 : dirSinExt m a ((k : ℤ) - 1) =
        Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sin (θ * (k : ℝ)) := by
      unfold dirSinExt
      by_cases hk0 : k = 0
      · subst hk0; rw [ite_eq_right (by omega)]; simp
      · rw [ite_eq_left ⟨by omega, by omega⟩]
        unfold dirSin; congr 2; dsimp [θ]
        have : (((k : ℤ) - 1).toNat : ℝ) + 1 = (k : ℝ) := by
          have : ((k : ℤ) - 1).toNat + 1 = k := by omega
          exact_mod_cast this
        rw [this]; ring
    have h3 : dirSin m a (k + 1) = Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sin (θ * ((k : ℝ) + 2)) := by
      unfold dirSin; congr 2; dsimp [θ]; push_cast; ring
    have h4 : dirSin m a k = Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sin (θ * ((k : ℝ) + 1)) := by
      unfold dirSin; congr 2; dsimp [θ]; ring
    rw [h1, h2, h3, h4]
    have hadd : Real.sin (θ * ((k : ℝ) + 2)) + Real.sin (θ * (k : ℝ)) =
        2 * Real.sin (θ * ((k : ℝ) + 1)) * Real.cos θ := by
      rw [show θ * ((k : ℝ) + 2) = θ * ((k : ℝ) + 1) + θ by ring,
          show θ * (k : ℝ) = θ * ((k : ℝ) + 1) - θ by ring,
          Real.sin_add, Real.sin_sub]; ring
    linarith [congr_arg (Real.sqrt (2 / ((m : ℝ) + 1)) * ·) hadd]
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), (dirSinExt m a (k : ℤ) - dirSinExt m a ((k : ℤ) - 1)) ^ 2 =
      ∑ k ∈ Finset.range m, dirSin m a k *
        (2 * dirSin m a k - dirSinExt m a ((k : ℤ) + 1) - dirSinExt m a ((k : ℤ) - 1)) := by
    have hbd0 : dirSinExt m a (-1 : ℤ) = 0 := by unfold dirSinExt; simp
    have hbdm : dirSinExt m a (m : ℤ) = 0 := by unfold dirSinExt; simp
    have hsq_exp : ∑ k ∈ Finset.range (m + 1), (dirSinExt m a (k : ℤ) - dirSinExt m a ((k : ℤ) - 1)) ^ 2 =
        2 * (∑ k ∈ Finset.range m, dirSin m a k ^ 2) -
        2 * (∑ k ∈ Finset.range m, dirSin m a k * dirSinExt m a ((k : ℤ) + 1)) := by
      have h1 : ∀ k ∈ Finset.range (m + 1), (dirSinExt m a (k : ℤ) - dirSinExt m a ((k : ℤ) - 1)) ^ 2 =
          dirSinExt m a (k : ℤ) ^ 2 + dirSinExt m a ((k : ℤ) - 1) ^ 2 -
          2 * (dirSinExt m a (k : ℤ) * dirSinExt m a ((k : ℤ) - 1)) := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ k ∈ Finset.range (m + 1), dirSinExt m a (k : ℤ) ^ 2 = ∑ k ∈ Finset.range m, dirSin m a k ^ 2 := by
        rw [Finset.sum_range_succ, hbdm]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        unfold dirSinExt; rw [ite_eq_left ⟨by omega, by omega⟩]; simp
      have hs2 : ∑ k ∈ Finset.range (m + 1), dirSinExt m a ((k : ℤ) - 1) ^ 2 = ∑ k ∈ Finset.range m, dirSin m a k ^ 2 := by
        rw [Finset.sum_range_succ', show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, hbd0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        unfold dirSinExt; rw [ite_eq_left ⟨by omega, by omega⟩]
        have : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
        rw [this]
      have hs3 : ∑ k ∈ Finset.range (m + 1), dirSinExt m a (k : ℤ) * dirSinExt m a ((k : ℤ) - 1) =
          ∑ k ∈ Finset.range m, dirSin m a k * dirSinExt m a ((k : ℤ) + 1) := by
        rw [Finset.sum_range_succ', show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, hbd0, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hlk : dirSinExt m a (((k + 1 : ℕ) : ℤ) - 1) = dirSin m a k := by
          unfold dirSinExt; rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega
        rw [hlk, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, mul_comm]
      rw [hs1, hs2, hs3]; ring
    rw [hsq_exp]
    have hshift : ∑ k ∈ Finset.range m, dirSin m a k * dirSinExt m a ((k : ℤ) - 1) =
        ∑ k ∈ Finset.range m, dirSin m a k * dirSinExt m a ((k : ℤ) + 1) := by
      cases hm : m with
      | zero => simp
      | succ r =>
        subst hm
        rw [Finset.sum_range_succ', show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, hbd0, mul_zero, add_zero,
            Finset.sum_range_succ, show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring, hbdm, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : k < r := Finset.mem_range.mp hk
        have h1 : dirSinExt (r + 1) a ((k : ℤ) + 1) = dirSin (r + 1) a (k + 1) := by
          unfold dirSinExt; rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1
        have h2 : dirSinExt (r + 1) a (((k + 1 : ℕ) : ℤ) - 1) = dirSin (r + 1) a k := by
          unfold dirSinExt; rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega
        rw [h1, h2, mul_comm]
    have hrhs : ∑ k ∈ Finset.range m, dirSin m a k *
        (2 * dirSin m a k - dirSinExt m a ((k : ℤ) + 1) - dirSinExt m a ((k : ℤ) - 1)) =
        2 * (∑ k ∈ Finset.range m, dirSin m a k ^ 2) -
        (∑ k ∈ Finset.range m, dirSin m a k * dirSinExt m a ((k : ℤ) + 1)) -
        (∑ k ∈ Finset.range m, dirSin m a k * dirSinExt m a ((k : ℤ) - 1)) := by
      have : ∀ k, dirSin m a k * (2 * dirSin m a k - dirSinExt m a ((k : ℤ) + 1) - dirSinExt m a ((k : ℤ) - 1)) =
          2 * dirSin m a k ^ 2 - dirSin m a k * dirSinExt m a ((k : ℤ) + 1) - dirSin m a k * dirSinExt m a ((k : ℤ) - 1) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrhs, hshift]; ring
  rw [hsum_eq]
  have hnorm : ∑ k ∈ Finset.range m, dirSin m a k ^ 2 = 1 := by
    have h := dirSin_orthonormal m ha ha
    rw [Fin.sum_univ_eq_sum_range (fun k => dirSin m a k * dirSin m a k) m] at h
    simpa [sq] using h
  calc ∑ k ∈ Finset.range m, dirSin m a k *
          (2 * dirSin m a k - dirSinExt m a ((k : ℤ) + 1) - dirSinExt m a ((k : ℤ) - 1))
      = ∑ k ∈ Finset.range m, 2 * (1 - Real.cos θ) * dirSin m a k ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hr := hrec k (Finset.mem_range.mp hk)
          have hsub : 2 * dirSin m a k - dirSinExt m a ((k : ℤ) + 1) - dirSinExt m a ((k : ℤ) - 1) =
              2 * (1 - Real.cos θ) * dirSin m a k := by linarith
          rw [hsub]; ring
    _ = 2 * (1 - Real.cos θ) * ∑ k ∈ Finset.range m, dirSin m a k ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = 2 * (1 - Real.cos θ) := by rw [hnorm, mul_one]

/-- 3D Dirichlet sine mode on an inner box `C = boxSet l c_lo c_hi` with side lengths `L' i = c_hi i - c_lo i`. -/
noncomputable def dirPhiBox {l : ℕ} (c_lo c_hi : Fin 3 → ℕ) (q : Fin 3 → ℕ) (x : ferroX l) : ℝ :=
  if ∀ i : Fin 3, c_lo i ≤ (x i).val ∧ (x i).val < c_hi i then
    ∏ i : Fin 3, dirSin (c_hi i - c_lo i) (q i) ((x i).val - c_lo i)
  else 0

lemma dirPhiBox_orthonormal {l : ℕ} {c_lo c_hi : Fin 3 → ℕ} (hhi : ∀ i, c_hi i ≤ l + 3)
    {q₁ q₂ : Fin 3 → ℕ} (hq₁ : ∀ i, q₁ i < c_hi i - c_lo i) (hq₂ : ∀ i, q₂ i < c_hi i - c_lo i) :
    ∑ x ∈ boxSet l c_lo c_hi, dirPhiBox c_lo c_hi q₁ x * dirPhiBox c_lo c_hi q₂ x =
      if q₁ = q₂ then 1 else 0 := by
  have : NeZero (l + 3) := ⟨by omega⟩
  let φ : (∀ i : Fin 3, Fin (c_hi i - c_lo i)) ≃ boxSet l c_lo c_hi :=
    { toFun := fun t => ⟨fun i => ((c_lo i + (t i).val : ℕ) : ZMod (l + 3)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          have hv : (((c_lo i + (t i).val : ℕ) : ZMod (l + 3))).val = c_lo i + (t i).val :=
            ZMod.val_natCast_of_lt (by have := hhi i; have := (t i).isLt; omega)
          rw [hv]; exact ⟨by omega, by have := (t i).isLt; omega⟩⟩⟩
      invFun := fun x i => ⟨(x.1 i).val - c_lo i, by
        have hx := (Finset.mem_filter.mp x.2).2 i; omega⟩
      left_inv := fun t => by
        ext i; dsimp only
        rw [ZMod.val_natCast_of_lt (by have := hhi i; have := (t i).isLt; omega)]; omega
      right_inv := fun x => by
        apply Subtype.ext; ext i; dsimp only
        have hx := (Finset.mem_filter.mp x.2).2 i
        rw [show c_lo i + ((x.1 i).val - c_lo i) = (x.1 i).val by omega, ZMod.natCast_zmod_val] }
  rw [← Finset.sum_coe_sort (boxSet l c_lo c_hi)]
  trans ∑ t : (∀ i : Fin 3, Fin (c_hi i - c_lo i)),
      ∏ i : Fin 3, dirSin (c_hi i - c_lo i) (q₁ i) (t i).val * dirSin (c_hi i - c_lo i) (q₂ i) (t i).val
  · symm
    refine Fintype.sum_equiv φ _ _ fun t => ?_
    have hmem : ∀ i : Fin 3, c_lo i ≤ ((φ t).1 i).val ∧ ((φ t).1 i).val < c_hi i :=
      (Finset.mem_filter.mp (φ t).2).2
    have hval : ∀ i : Fin 3, ((φ t).1 i).val - c_lo i = (t i).val := fun i => by
      dsimp [φ]
      rw [ZMod.val_natCast_of_lt (by have := hhi i; have := (t i).isLt; omega)]; omega
    simp only [dirPhiBox, ite_eq_left hmem, hval, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (k : Fin (c_hi i - c_lo i)) =>
    dirSin (c_hi i - c_lo i) (q₁ i) k.val * dirSin (c_hi i - c_lo i) (q₂ i) k.val)]
  simp_rw [fun i => dirSin_orthonormal (c_hi i - c_lo i) (hq₁ i) (hq₂ i)]
  by_cases h : q₁ = q₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i, q₁ i ≠ q₂ i := by by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma dirPhiBox_abs_le {l : ℕ} (c_lo c_hi : Fin 3 → ℕ) (q : Fin 3 → ℕ) (x : ferroX l) :
    |dirPhiBox c_lo c_hi q x| ≤ ∏ i : Fin 3, Real.sqrt (2 / (((c_hi i - c_lo i : ℕ) : ℝ) + 1)) := by
  unfold dirPhiBox
  split_ifs
  · rw [Finset.abs_prod]
    gcongr with i _
    exact dirSin_abs_le _ _ _
  · rw [abs_zero]; exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma dirPhiBox_term_factor {l : ℕ} (a b : Fin 3 → ℕ) (hb : ∀ i, b i ≤ l + 3)
    (hab : ∀ i, a i + 2 < b i)
    (q : Fin 3 → ℕ) (d : Fin 3) (k : ℕ) (hk : k < (b d - 1) - (a d + 1) + 1)
    (t : ∀ i : {i : Fin 3 // i ≠ d}, Fin ((b i.1 - 1) - (a i.1 + 1)))
    (x : ferroX l)
    (hx_d : (x d).val = a d + k)
    (hx_oth : ∀ (i : {i : Fin 3 // i ≠ d}), (x i.1).val = (a i.1 + 1) + (t i).val) :
    (dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q x -
     dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q (ferroTip (x, d))) ^ 2 =
    (dirSinExt ((b d - 1) - (a d + 1)) (q d) (k : ℤ) -
     dirSinExt ((b d - 1) - (a d + 1)) (q d) ((k : ℤ) - 1)) ^ 2 *
    ∏ i : {i : Fin 3 // i ≠ d}, dirSin ((b i.1 - 1) - (a i.1 + 1)) (q i.1) (t i).val ^ 2 := by
  have hlt_bd : a d + k + 1 < l + 3 := by have := hb d; have := hab d; omega
  have : NeZero (l + 3) := ⟨by omega⟩
  have hval_tip_d : (ferroTip (x, d) d).val = a d + k + 1 := by
    simp only [ferroTip, ↓reduceIte]
    rw [ZMod.val_add, hx_d, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3),
      Nat.mod_eq_of_lt hlt_bd]
  have hoth_mem : ∀ i, i ≠ d → a i + 1 ≤ (x i).val ∧ (x i).val < b i - 1 := fun i hi => by
    have ht : (t ⟨i, hi⟩).val < (b i - 1) - (a i + 1) := (t ⟨i, hi⟩).isLt
    have hx_eq : (x i).val = (a i + 1) + (t ⟨i, hi⟩).val := hx_oth ⟨i, hi⟩
    omega
  have herase_eq : ∀ f : Fin 3 → ℝ,
      ∏ i ∈ Finset.univ.erase d, f i = ∏ i : {i : Fin 3 // i ≠ d}, f i.1 := fun f =>
    Finset.prod_subtype (Finset.univ.erase d) (fun i => by simp) f
  have hphi_eval : ∀ (y : ferroX l) (m : ℤ),
      (y d).val = a d + 1 + m.toNat →
      (∀ i, i ≠ d → a i + 1 ≤ (y i).val ∧ (y i).val < b i - 1) →
      (∀ (i : {i : Fin 3 // i ≠ d}), (y i.1).val = (a i.1 + 1) + (t i).val) →
      (0 ≤ m ∧ m < ((b d - 1) - (a d + 1) : ℕ) ↔ a d + 1 ≤ (y d).val ∧ (y d).val < b d - 1) →
      dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q y =
        dirSinExt ((b d - 1) - (a d + 1)) (q d) m *
        ∏ i : {i : Fin 3 // i ≠ d}, dirSin ((b i.1 - 1) - (a i.1 + 1)) (q i.1) (t i).val := by
    intro y m hyd hyo hyt hiff
    unfold dirPhiBox dirSinExt
    by_cases hm : 0 ≤ m ∧ m < ((b d - 1) - (a d + 1) : ℕ)
    · have hall : ∀ i : Fin 3, a i + 1 ≤ (y i).val ∧ (y i).val < b i - 1 := fun i => by
        by_cases hi : i = d
        · subst hi; exact hiff.mp hm
        · exact hyo i hi
      rw [ite_eq_left hall, ite_eq_left hm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), herase_eq]
      exact congr_arg₂ (· * ·)
        (congr_arg (dirSin ((b d - 1) - (a d + 1)) (q d)) (by dsimp only; omega))
        (Finset.prod_congr rfl fun i _ => congr_arg (dirSin ((b i.1 - 1) - (a i.1 + 1)) (q i.1)) (by dsimp only; rw [hyt i]; omega))
    · have hnot : ¬ ∀ i : Fin 3, a i + 1 ≤ (y i).val ∧ (y i).val < b i - 1 := fun hall =>
        hm (hiff.mpr (hall d))
      rw [ite_eq_right hnot, ite_eq_right hm, zero_mul]
  have hphi1 : dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q x =
      dirSinExt ((b d - 1) - (a d + 1)) (q d) ((k : ℤ) - 1) *
      ∏ i : {i : Fin 3 // i ≠ d}, dirSin ((b i.1 - 1) - (a i.1 + 1)) (q i.1) (t i).val := by
    by_cases hk0 : k = 0
    · subst hk0
      unfold dirPhiBox dirSinExt
      have hnot1 : ¬ ∀ i : Fin 3, a i + 1 ≤ (x i).val ∧ (x i).val < b i - 1 := fun hall => by
        have := hall d; omega
      have hnot2 : ¬ (0 ≤ ((0 : ℕ) : ℤ) - 1 ∧ ((0 : ℕ) : ℤ) - 1 < (((b d - 1) - (a d + 1) : ℕ) : ℤ)) := by omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2, zero_mul]
    · exact hphi_eval x ((k : ℤ) - 1) (by omega) hoth_mem hx_oth (by omega)
  have hphi2 : dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q (ferroTip (x, d)) =
      dirSinExt ((b d - 1) - (a d + 1)) (q d) (k : ℤ) *
      ∏ i : {i : Fin 3 // i ≠ d}, dirSin ((b i.1 - 1) - (a i.1 + 1)) (q i.1) (t i).val := by
    by_cases hk0 : k < (b d - 1) - (a d + 1)
    · have hm : 0 ≤ (k : ℤ) ∧ (k : ℤ) < (((b d - 1) - (a d + 1) : ℕ) : ℤ) := by omega
      have hall : ∀ i : Fin 3, a i + 1 ≤ (ferroTip (x, d) i).val ∧ (ferroTip (x, d) i).val < b i - 1 := fun i => by
        by_cases hi : i = d
        · subst hi; rw [hval_tip_d]; omega
        · simp only [ferroTip, hi, ↓reduceIte, add_zero]; exact hoth_mem i hi
      unfold dirPhiBox dirSinExt
      rw [ite_eq_left hall, ite_eq_left hm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), herase_eq]
      exact congr_arg₂ (· * ·)
        (congr_arg (dirSin ((b d - 1) - (a d + 1)) (q d)) (by dsimp only; rw [hval_tip_d]; omega))
        (Finset.prod_congr rfl fun i _ => congr_arg (dirSin ((b i.1 - 1) - (a i.1 + 1)) (q i.1))
          (by dsimp only; simp only [ferroTip, i.2, ↓reduceIte, add_zero, hx_oth i]; omega))
    · unfold dirPhiBox dirSinExt
      have hnot1 : ¬ ∀ i : Fin 3, a i + 1 ≤ (ferroTip (x, d) i).val ∧ (ferroTip (x, d) i).val < b i - 1 := fun hall => by
        have := hall d; rw [hval_tip_d] at this; omega
      have hnot2 : ¬ (0 ≤ (k : ℤ) ∧ (k : ℤ) < (((b d - 1) - (a d + 1) : ℕ) : ℤ)) := by omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2, zero_mul]
  rw [hphi1, hphi2, ← sub_mul, mul_pow, Finset.prod_pow]
  congr 1; ring

lemma dirPhiBox_energy {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    (hab : ∀ i, a i + 2 < b i)
    {q : Fin 3 → ℕ} (hq : ∀ i, q i < (b i - 1) - (a i + 1)) :
    ∑ e ∈ boxEdges l a b,
      (dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q e.1 -
       dirPhiBox (fun i => a i + 1) (fun i => b i - 1) q (ferroTip e)) ^ 2 =
    2 * ∑ d : Fin 3, (1 - Real.cos (Real.pi * ((q d : ℝ) + 1) / ((((b d - 1) - (a d + 1) : ℕ) : ℝ) + 1))) := by
  have : NeZero (l + 3) := ⟨by omega⟩
  set c_lo : Fin 3 → ℕ := fun i => a i + 1
  set c_hi : Fin 3 → ℕ := fun i => b i - 1
  set L' : Fin 3 → ℕ := fun i => c_hi i - c_lo i
  have hL'_pos : ∀ i, 0 < L' i := fun i => by have := hab i; dsimp [L', c_lo, c_hi]; omega
  -- Split `boxEdges l a b` by direction `d : Fin 3`
  have hsplit_d : ∑ e ∈ boxEdges l a b, (dirPhiBox c_lo c_hi q e.1 - dirPhiBox c_lo c_hi q (ferroTip e)) ^ 2 =
      ∑ d : Fin 3, ∑ x ∈ (boxSet l a b).filter (fun x => (x d).val + 1 < b d),
        (dirPhiBox c_lo c_hi q x - dirPhiBox c_lo c_hi q (ferroTip (x, d))) ^ 2 := by
    have hbij : boxEdges l a b = Finset.univ.biUnion fun d : Fin 3 =>
        ((boxSet l a b).filter (fun x => (x d).val + 1 < b d)).image (fun x => (x, d)) := by
      ext ⟨x, d⟩
      simp only [boxEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun h => ⟨d, x, h, rfl, rfl⟩, fun ⟨_, _, h, h1, h2⟩ => by subst h1; subst h2; exact h⟩
    rw [hbij, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_image (fun x₁ _ x₂ _ h => congr_arg Prod.fst h)]
    · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2; simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; exact hne (congr_arg Prod.snd h).symm
  rw [hsplit_d, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  -- Only terms where the two orthogonal coordinates lie in `[c_lo j, c_hi j)` contribute!
  let box_d := boxSet l (fun i => if i = d then a d else c_lo i) (fun i => if i = d then b d - 1 else c_hi i)
  have hsub_d : ∑ x ∈ (boxSet l a b).filter (fun x => (x d).val + 1 < b d),
        (dirPhiBox c_lo c_hi q x - dirPhiBox c_lo c_hi q (ferroTip (x, d))) ^ 2 =
      ∑ x ∈ box_d, (dirPhiBox c_lo c_hi q x - dirPhiBox c_lo c_hi q (ferroTip (x, d))) ^ 2 := by
    symm
    refine Finset.sum_subset (fun x hx => ?_) (fun x hx hnot => ?_)
    · simp only [box_d, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨fun i => ?_, ?_⟩
      · have hxi := hx i; by_cases hi : i = d
        · subst hi; simp only [↓reduceIte] at hxi; exact ⟨hxi.1, by omega⟩
        · simp only [hi, ↓reduceIte, c_lo, c_hi] at hxi; omega
      · have hxd := hx d; simp only [↓reduceIte] at hxd; omega
    · simp only [boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [box_d, boxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      rcases hnot with ⟨j, hj⟩
      have hjd : j ≠ d := fun h => by subst h; simp only [↓reduceIte] at hj; have := hx.1 j; omega
      simp only [hjd, ↓reduceIte] at hj
      have h1 : dirPhiBox c_lo c_hi q x = 0 := by
        unfold dirPhiBox; rw [ite_eq_right (fun hall => hj (hall j))]
      have h2 : dirPhiBox c_lo c_hi q (ferroTip (x, d)) = 0 := by
        unfold dirPhiBox; rw [ite_eq_right (fun hall => hj (by simpa [ferroTip, hjd] using hall j))]
      rw [h1, h2, sub_self, zero_pow (by norm_num)]
  rw [hsub_d]
  -- Parameterize `box_d` by `(k : Fin (L' d + 1)) × (other coords : Fin (L' j))`!
  have hlen_eq : b d - 1 - a d = L' d + 1 := by
    have := hab d; dsimp [L', c_lo, c_hi]; omega
  let e_box : Fin (L' d + 1) × (∀ i : {i : Fin 3 // i ≠ d}, Fin (L' i.1)) ≃ box_d :=
    { toFun := fun ⟨k, t⟩ =>
        ⟨fun i => if h : i = d then ((a d + k.val : ℕ) : ZMod (l + 3))
          else ((c_lo i + (t ⟨i, h⟩).val : ℕ) : ZMod (l + 3)),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          by_cases h : i = d
          · subst h; simp only [↓reduceDIte, ↓reduceIte]
            rw [ZMod.val_natCast_of_lt (by have := hb i; have := k.isLt; omega)]
            have := k.isLt; omega
          · simp only [h, ↓reduceDIte, ↓reduceIte]
            have htl := (t ⟨i, h⟩).isLt
            rw [ZMod.val_natCast_of_lt (by have := hb i; dsimp [L', c_lo, c_hi] at htl ⊢; omega)]
            dsimp [L', c_lo, c_hi] at htl ⊢; omega⟩⟩
      invFun := fun x =>
        (⟨(x.1 d).val - a d, by
            have := (Finset.mem_filter.mp x.2).2 d; simp only [↓reduceIte] at this; omega⟩,
         fun ⟨i, hi⟩ => ⟨(x.1 i).val - c_lo i, by
            have := (Finset.mem_filter.mp x.2).2 i; simp only [hi, ↓reduceIte] at this; dsimp [L']; omega⟩)
      left_inv := fun ⟨k, t⟩ => by
        refine Prod.ext (Fin.ext ?_) (funext fun ⟨i, hi⟩ => Fin.ext ?_)
        · dsimp only; simp only [↓reduceDIte]
          rw [ZMod.val_natCast_of_lt (by have := hb d; have := k.isLt; omega)]; omega
        · dsimp only; simp only [hi, ↓reduceDIte]
          have htl := (t ⟨i, hi⟩).isLt
          rw [ZMod.val_natCast_of_lt (by have := hb i; dsimp [L', c_lo, c_hi] at htl ⊢; omega)]; omega
      right_inv := fun x => Subtype.ext (funext fun i => by
        dsimp only; by_cases h : i = d
        · subst h; simp only [↓reduceDIte]
          have := (Finset.mem_filter.mp x.2).2 i; simp only [↓reduceIte] at this
          rw [show a i + ((x.1 i).val - a i) = (x.1 i).val by omega, ZMod.natCast_zmod_val]
        · simp only [h, ↓reduceDIte]
          have := (Finset.mem_filter.mp x.2).2 i; simp only [h, ↓reduceIte] at this
          rw [show c_lo i + ((x.1 i).val - c_lo i) = (x.1 i).val by omega, ZMod.natCast_zmod_val]) }
  rw [← Finset.sum_coe_sort box_d, ← Fintype.sum_equiv e_box _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hfactor : ∀ (k : Fin (L' d + 1)) (t : ∀ i : {i : Fin 3 // i ≠ d}, Fin (L' i.1)),
      (dirPhiBox c_lo c_hi q (e_box (k, t)).1 - dirPhiBox c_lo c_hi q (ferroTip ((e_box (k, t)).1, d))) ^ 2 =
      (dirSinExt (L' d) (q d) (k.val : ℤ) - dirSinExt (L' d) (q d) ((k.val : ℤ) - 1)) ^ 2 *
      ∏ i : {i : Fin 3 // i ≠ d}, dirSin (L' i.1) (q i.1) (t i).val ^ 2 := fun k t =>
    dirPhiBox_term_factor a b hb hab q d k.val k.isLt t (e_box (k, t)).1
      (by
        have hval_d' : (e_box (k, t)).1 d = ((a d + k.val : ℕ) : ZMod (l + 3)) := by
          change (if h : d = d then _ else _) = _; simp only [↓reduceDIte]
        rw [hval_d', ZMod.val_natCast_of_lt (by have := hb d; have := k.isLt; omega)])
      (fun ⟨i, hi⟩ => by
        have hval_i : (e_box (k, t)).1 i = ((c_lo i + (t ⟨i, hi⟩).val : ℕ) : ZMod (l + 3)) := by
          change (if h : i = d then _ else _) = _; simp only [hi, ↓reduceDIte]
        rw [hval_i]
        have htl := (t ⟨i, hi⟩).isLt
        rw [ZMod.val_natCast_of_lt (by have := hb i; dsimp [L', c_lo, c_hi] at htl ⊢; omega)])
  simp_rw [hfactor, ← Finset.mul_sum]
  have hsum_t : ∑ t : (∀ i : {i : Fin 3 // i ≠ d}, Fin (L' i.1)),
      ∏ i : {i : Fin 3 // i ≠ d}, dirSin (L' i.1) (q i.1) (t i).val ^ 2 = 1 := by
    rw [← Fintype.prod_sum fun (i : {i : Fin 3 // i ≠ d}) (k : Fin (L' i.1)) => dirSin (L' i.1) (q i.1) k.val ^ 2]
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 := dirSin_orthonormal (L' i.1) (hq i.1) (hq i.1)
    simp only [↓reduceIte] at h1
    simpa [sq] using h1
  rw [hsum_t]; simp only [mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun k => (dirSinExt (L' d) (q d) (k : ℤ) - dirSinExt (L' d) (q d) ((k : ℤ) - 1)) ^ 2)]
  exact dirSinExt_energy (L' d) (q d) (hq d)

end Conjectures.EdgePublic.FerroThermalPressureLimits
