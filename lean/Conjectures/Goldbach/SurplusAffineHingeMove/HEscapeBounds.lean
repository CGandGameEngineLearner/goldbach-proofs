import Conjectures.Goldbach.SurplusAffineHingeMove.HHarmonicOuter
import Mathlib.Analysis.Complex.ExponentialBounds

namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical

lemma logEscapes (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 2 ≤ Real.log (N:ℝ) ∧
      26*Real.log (Real.log N) ≤ Real.sqrt (Real.log N) ∧
      13*Real.log (Real.log N) ≤ (δ/2)*Real.sqrt (Real.log N) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)
  have h1 := h.bound (show 0 < min (1/26:ℝ) (δ/26) from lt_min (by norm_num) (by positivity))
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop 2,ht.eventually h1] with N hn hl hh
  change 2 ≤ Real.log N at hl
  change ‖Real.log (Real.log N)‖ ≤ _ * ‖(Real.log N)^(1/2:ℝ)‖ at hh
  rw [←Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  have q := (le_abs_self _).trans hh
  have z := Real.sqrt_nonneg (Real.log N)
  refine ⟨hn,hl,?_,?_⟩
  · linarith only [q,mul_le_mul_of_nonneg_right (min_le_left (1/26:ℝ) (δ/26)) z]
  · linarith only [q,mul_le_mul_of_nonneg_right (min_le_right (1/26:ℝ) (δ/26)) z]

lemma rep_large {N m : ℕ} (hL : 2 ≤ Real.log N)
    (he : 26*Real.log (Real.log N) ≤ Real.sqrt (Real.log N))
    (hm : Real.sqrt (Real.log N) < Real.log (rep m)) :
    ⌈(Real.log N)^12⌉₊^2 < rep m := by
  let L := Real.log N
  let J := ⌈L^12⌉₊
  have h0 : 0 < L := by unfold L; linarith
  have h1 : 1 ≤ L := by unfold L; linarith
  have hp : (0:ℝ) < J := lt_of_lt_of_le (pow_pos h0 _) (Nat.le_ceil _)
  have hJ : (J:ℝ) ≤ L^13 := by
    have hv : (J:ℝ) < L^12+1 := Nat.ceil_lt_add_one (by positivity)
    have h12 := one_le_pow₀ h1 (n:=12)
    have ha : 2 ≤ L := hL
    rw [show 13=12+1 by rfl,pow_succ]
    nlinarith only [hv,h12,mul_le_mul_of_nonneg_left ha (pow_pos h0 12).le]
  have hh := Real.log_le_log hp hJ
  rw [Real.log_pow] at hh
  push_cast at hh
  have hj : Real.log ((J:ℝ)^2) < Real.log (rep m) := by
    rw [Real.log_pow]; push_cast
    change 26*Real.log L ≤ Real.sqrt L at he
    change Real.sqrt L < _ at hm
    linarith only [he,hm,hh]
  by_contra! h
  have hle : (rep m:ℝ) ≤ (J:ℝ)^2 := by exact_mod_cast h
  have hm0 : (0:ℝ) < rep m := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hm
    exact (Real.sqrt_nonneg _).not_gt hm
  exact hj.not_ge (Real.log_le_log hm0 hle)

lemma tiny_large {N m : ℕ} {δ : ℝ}
    (hL : 2 ≤ Real.log N) (he : 13*Real.log (Real.log N) ≤ (δ/2)*Real.sqrt (Real.log N))
    (hm : δ/2 ≤ u N (tiny N m)) :
    (Real.log N)^13 ≤ Real.exp (Real.log (tiny N m)/Real.sqrt (Real.log N)) := by
  have h0 : 0 < Real.log N := by linarith
  have hp := Real.sqrt_pos.mpr h0
  rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp,
    le_div_iff₀ hp]
  push_cast
  unfold u at hm
  rw [le_div_iff₀ h0] at hm
  have k := mul_le_mul_of_nonneg_right he hp.le
  rw [mul_assoc (δ/2),Real.mul_self_sqrt h0.le] at k
  exact k.trans hm

lemma tiny_count {N : ℕ} {M K δ : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ Real.log N)
    (he : 13*Real.log (Real.log N) ≤ (δ/2)*Real.sqrt (Real.log N))
    (hM : 1 ≤ M) (hMN : M ≤ N)
    (hK : ∀ A : Finset ℕ, 2 ≤ N → 1 ≤ Real.log N → (∀ w ∈ A, 1 ≤ w ∧ w ≤ N) →
      (∑ w ∈ A, Real.exp (Real.log (tiny N w)/Real.sqrt (Real.log N)) / (w:ℝ)) ≤ K*Real.log N)
    (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ ⌊M⌋₊ ∧ δ/2 ≤ u N (tiny N m)) :
    (A.card:ℝ) ≤ K*M/(Real.log N)^12 := by
  have h0 : 0 < Real.log N := by linarith
  have hp : 0 < M := by linarith
  have hm (m : ℕ) (h : m ∈ A) : (m:ℝ) ≤ M :=
    (Nat.cast_le.mpr (hA m h).2.1).trans (Nat.floor_le hp.le)
  have hq : ∀ m ∈ A, 1 ≤ m ∧ m ≤ N :=
    fun m h => ⟨(hA m h).1,Nat.cast_le.mp ((hm m h).trans hMN)⟩
  have hx := hK A hN (by linarith) hq
  have hh : (∑ _m ∈ A, (Real.log N)^13/M) ≤ K*Real.log N := by
    refine le_trans (sum_le_sum fun m h => ?_) hx
    have mp : (0:ℝ) < m := Nat.cast_pos.mpr (hA m h).1
    exact (div_le_div_of_nonneg_right (tiny_large hL he (hA m h).2.2) hp.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le mp (hm m h))
  rw [sum_const,nsmul_eq_mul] at hh
  calc
    _ = ((A.card:ℝ) * ((Real.log N)^13/M)) * (M/(Real.log N)^13) := by field_simp
    _ ≤ (K*Real.log N) * (M/(Real.log N)^13) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp
end
end NianAffineMove
