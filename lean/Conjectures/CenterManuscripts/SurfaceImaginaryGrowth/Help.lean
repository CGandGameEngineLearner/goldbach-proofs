import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.FibT
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Ex
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Families
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Fam
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Main2

/-! Helpers for the final count: the substitution polynomial in t, orders, logarithms. -/

namespace SurfaceImaginaryGrowth

open Polynomial SurfaceCore SurfaceDigitLength SIO

lemma polylog (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → (1 + Real.log H) ^ k ≤ C * H ^ ε := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨1, zero_le_one, fun H hH => ?_⟩
    subst hk
    simpa using Real.one_le_rpow hH hε.le
  set δ := ε / k with hδ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ0 : 0 < δ := div_pos hε hk'
  refine ⟨(1 + 1 / δ) ^ k, by positivity, fun H hH => ?_⟩
  have h0 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h1 : Real.log H ≤ H ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ0
  have h2 : 1 ≤ H ^ δ := Real.one_le_rpow hH hδ0.le
  have h3 : 1 + Real.log H ≤ (1 + 1 / δ) * H ^ δ := by
    have : H ^ δ / δ = (1 / δ) * H ^ δ := by ring
    nlinarith [one_div_pos.mpr hδ0]
  have h4 : (1 + Real.log H) ^ k ≤ ((1 + 1 / δ) * H ^ δ) ^ k :=
    pow_le_pow_left₀ (by linarith) h3 k
  have h5 : (H ^ δ) ^ k = H ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hδ]
    congr 1; field_simp
  rw [mul_pow, h5] at h4
  exact h4

lemma ev_eq_map (p : ℤ[X]) (T : ℂ) : ev p T = (p.map (Int.castRingHom ℂ)).eval T := by
  simp [ev, aeval_def, eval_map]

/-- The substitution polynomial T(t) for fixed e and b. -/
noncomputable def Tpoly (C' rr e b : ℕ) : ℤ[X] :=
  Polynomial.C (C' : ℤ) * (Polynomial.C ((2 + e + b : ℕ) : ℤ)
    + Polynomial.C (((2 + e + b : ℕ) : ℤ) ^ 2) * (2 * Polynomial.X + 1) ^ 2) ^ rr

lemma Tpoly_eval (C' rr e b : ℕ) (t : ℂ) :
    ((Tpoly C' rr e b).map (Int.castRingHom ℂ)).eval t = Tc C' rr e b t := by
  simp [Tpoly, Tc]

lemma Tpoly_deg (C' rr e b : ℕ) (hC : 1 ≤ C') : (Tpoly C' rr e b).natDegree = 2 * rr := by
  set h : ℤ := ((2 + e + b : ℕ) : ℤ) with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have e1 : Polynomial.C h + Polynomial.C (h ^ 2) * (2 * Polynomial.X + 1) ^ 2 =
      Polynomial.C (4 * h ^ 2) * Polynomial.X ^ 2 + Polynomial.C (4 * h ^ 2) * Polynomial.X
        + Polynomial.C (h ^ 2 + h) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hq : (Polynomial.C (4 * h ^ 2) * Polynomial.X ^ 2 + Polynomial.C (4 * h ^ 2) * Polynomial.X
      + Polynomial.C (h ^ 2 + h)).natDegree = 2 :=
    natDegree_quadratic (by positivity)
  unfold Tpoly
  rw [← hh, e1, natDegree_C_mul (by exact_mod_cast (show C' ≠ 0 by omega)), natDegree_pow, hq]
  ring

lemma inl_O {ω : ℂ} {q : Qd} (hω : q.ω = ω) {z : ℂ} (hz : InL ω z) : IsO q z := by
  obtain ⟨x, y, rfl⟩ := hz
  rw [← hω]
  exact (IsO.intCast x).add ((IsO.intCast y).mul IsO.ω)

lemma inl_two_ne {ω : ℂ} (him : ω.im ≠ 0) {z : ℂ} (hz : InL ω z) : 2 * z + 1 ≠ 0 := by
  obtain ⟨x, y, rfl⟩ := hz
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hy : (y : ℝ) = 0 := by
    rcases h1 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 him
  have hy' : y = 0 := by exact_mod_cast hy
  rw [hy'] at h2
  simp at h2
  have : (2 * x + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (x : ℝ) + 1) = 0)
  omega

lemma Tc_O {q : Qd} (C' rr e b : ℕ) {t : ℂ} (ht : IsO q t) : IsO q (Tc C' rr e b t) := by
  rw [Tc]
  exact (IsO.natCast _).mul ((((IsO.natCast 2).add (IsO.natCast e)).add (IsO.natCast b)).add
    (((((IsO.natCast 2).add (IsO.natCast e)).add (IsO.natCast b)).pow 2).mul
      ((((IsO.natCast 2).mul ht).add IsO.one).pow 2)) |>.pow rr) |> fun h => by
        simpa using h

lemma natlog_le (m : ℕ) (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 m)) ≤ Real.log m :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h4 : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  nlinarith

/-- The fibre size bound turned into a power of H. -/
lemma fib_pow (C5 : ℕ) (c4 : ℝ) (hc4 : 1 ≤ c4) (β : ℝ) (hβ : 0 < β) :
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧ ∀ H : ℝ, 1 ≤ H →
      (((C5 + Nat.log 2 ⌊c4 * H⌋₊ + 1) ^ 3 : ℕ) : ℝ) ≤ Cβ * H ^ β := by
  obtain ⟨Cp, hCp, hp⟩ := polylog 3 β hβ
  set A := (C5 : ℝ) + 1 + 2 * Real.log c4 + 2 with hA
  have hlc : 0 ≤ Real.log c4 := Real.log_nonneg hc4
  refine ⟨A ^ 3 * Cp, by positivity, fun H hH => ?_⟩
  have hm : 1 ≤ ⌊c4 * H⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have hfl : (⌊c4 * H⌋₊ : ℝ) ≤ c4 * H := Nat.floor_le (by positivity)
  have hl1 := natlog_le _ hm
  have hl2 : Real.log (⌊c4 * H⌋₊ : ℝ) ≤ Real.log c4 + Real.log H := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast hm) hfl
  have hlH : 0 ≤ Real.log H := Real.log_nonneg hH
  have hb : ((C5 + Nat.log 2 ⌊c4 * H⌋₊ + 1 : ℕ) : ℝ) ≤ A * (1 + Real.log H) := by
    push_cast
    rw [hA]; nlinarith
  have h0 : (0 : ℝ) ≤ ((C5 + Nat.log 2 ⌊c4 * H⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : ((C5 + Nat.log 2 ⌊c4 * H⌋₊ + 1 : ℕ) : ℝ) ^ 3 ≤ (A * (1 + Real.log H)) ^ 3 :=
    pow_le_pow_left₀ h0 hb 3
  push_cast at h3 ⊢
  rw [mul_pow] at h3
  have := hp H hH
  calc _ ≤ A ^ 3 * (1 + Real.log H) ^ 3 := h3
    _ ≤ A ^ 3 * (Cp * H ^ β) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end SurfaceImaginaryGrowth
