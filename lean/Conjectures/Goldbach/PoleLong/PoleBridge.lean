import Conjectures.Goldbach.PoleLong.PoleRate
import Conjectures.Goldbach.PoleLong.PolePowers

/-! The arithmetic Abel series, a limitation of the integer spacing estimate,
and an averaged finite sufficient condition supported on high powers. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi

theorem power_series {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (hp : 0 < S.card) :
    HasSum (fun m : ℕ => (1-r)*r^m * (powerGap S m)^2)
      (trace S r / (S.card:ℝ)^2 - (1-r)) := by
  have hn : (S.card:ℝ) ≠ 0 := by positivity
  have h := ((two_traces hr hu S).div_const ((S.card:ℝ)^2)).sub
    (hasSum_ite_eq (0:ℕ) (1-r))
  refine h.congr_fun fun m => ?_
  by_cases he : m = 0
  · subst m
    simp [powerGap,coeff,EvenKernel.wave,mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]
  · simp only [powerGap_eq hs (Nat.pos_of_ne_zero he),ite_eq_right he,sub_zero,div_pow,
      mul_div_assoc]

/-- At the required scale the explicit upper bound in effective is at least N². -/
theorem spacing_cost {n : ℕ} (hn : 1 ≤ Real.log n) {a : Fin 30}
    (ha : a.val.Coprime 30) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ht : 64 ≤ cutoff n * (1-r)^2) :
    let N := ((samples n a).card:ℝ)
    N^2 ≤ (1-r)/2*N^2 + 16*(n:ℝ)^22*(1-r)*N := by
  have hnat : 0 < n := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hn
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hnat
  have hc : cutoff n ≤ (n:ℝ) := by
    rw [cutoff,← Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.rpow_le_self_of_one_le hn (by norm_num : (7/8:ℝ) ≤ 1)]
  have he : 0 < 1-r := sub_pos.mpr hu
  have hb : 64 ≤ (n:ℝ)*(1-r) := by
    have hsq : (1-r)^2 ≤ 1-r := by nlinarith
    exact ht.trans (mul_le_mul hc hsq (sq_nonneg _) (by positivity))
  have hc' : ((samples n a).card:ℝ) ≤ n := by
    have hs : samples n a ⊆ Icc 1 n := by
      intro p hp
      obtain ⟨hpr,hle,_⟩ := pool_mem (sample_subset ha hp)
      exact mem_Icc.mpr ⟨hpr.pos,hle⟩
    exact_mod_cast (show (samples n a).card ≤ n by simpa using card_le_card hs)
  have hd : ((samples n a).card:ℝ) ≤ 16*(n:ℝ)^22*(1-r) := by
    have hh : (n:ℝ)^2 ≤ (n:ℝ)^22 := pow_le_pow_right₀ h₁ (by decide)
    linarith only [hc',mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right hh he.le,h₁]
  dsimp only
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

def steps (n : ℕ) := Ioc (length n/2) (length n)

def Averaged : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 →
    ∑ d ∈ steps n, mass (samples n a) (length n) d < 2 * ((steps n).card:ℝ)

theorem from_average (h : Averaged) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_powers,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,hb⟩ := hf he hn
  apply (hs he a ha).not_ge
  calc
    _ = ∑ _d ∈ steps n, (2:ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
      exact hb d (by omega) hu

end HeckeShadow.Pole
