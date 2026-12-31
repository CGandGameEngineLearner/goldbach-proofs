import Conjectures.TriangleLogSaving.Gi02.PriorBase
import Conjectures.TriangleLogSaving.Dc04.Minor

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Adapted from our verified DC04 minor arc argument.
open Finset Filter Real DR AreaH
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace FArc.MinorAux

theorem dyadic {p i : ℕ} (hp : 0 < p) (hi : Nat.log 2 p = i) :
    p < 2^(i+1) ∧ 2^(i+1) ≤ 2*p := by
  subst i
  exact ⟨Nat.lt_pow_succ_log_self (by decide) _, by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')⟩

theorem depth {T n p : ℕ} (g : big T n) (hp : 0 < p) (hn : p ≤ n) :
    Nat.log 2 p ∈ range (2*T+1) := by
  have h : (2:ℝ)^(Nat.log 2 p) ≤ n := by
    exact_mod_cast (Nat.pow_log_le_self 2 hp.ne').trans hn
  have hl := (log_le_log (by positivity) h).trans g.2.1
  rw [log_pow] at hl
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  have h₂ : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have : (Nat.log 2 p : ℝ) ≤ 2*T := by
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 p) (α := ℝ))]
  exact_mod_cast this

theorem scale {T n p u B : ℕ} (g : big T n) (hp : 0 < p) (h : n < p^3)
    (hu : p ≤ u) (hr : 2*(p*u) < n) (hb : p < B) (hb' : B ≤ 2*p) :
    Okay T n (n/B) B := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by have := g.1; omega)
  have hs : T^10000 ≤ p := by
    have hh : ((T:ℝ)^10000)^3 ≤ n := by
      rw [← pow_mul]
      exact (pow_le_pow_right₀ ht (by decide : 10000*3 ≤ 1000000)).trans g.2.2.2
    have hc : (T^10000)^3 < p^3 := lt_of_le_of_lt (by exact_mod_cast hh) h
    exact le_of_not_gt fun h' => (not_le_of_gt hc) (by gcongr)
  have hb0 : 0 < B := by omega
  have hpn : p ≤ n/B := by
    rw [Nat.le_div_iff_mul_le hb0]
    calc
      _ ≤ u*(2*p) := by gcongr
      _ = 2*(p*u) := by ring
      _ ≤ _ := hr.le
  have hd := Nat.div_mul_le_self n B
  have hbn : B ≤ n := (Nat.le_mul_of_pos_left B (hp.trans_le hpn)).trans hd
  have sc (x : ℕ) (hx : p ≤ x) (hx' : x ≤ n) : Scale T x :=
    ⟨g.1, by exact_mod_cast hs.trans hx,
      (log_le_log (by exact_mod_cast hp.trans_le hx) (by exact_mod_cast hx')).trans g.2.1⟩
  refine ⟨sc n (hb.le.trans hbn) le_rfl, sc _ hpn (Nat.div_le_self _ _),
    sc B hb.le hbn, ?_, hd⟩
  have hq := Nat.mod_add_div n B
  rw [mul_comm B] at hq
  have hm := Nat.mod_lt n hb0
  have := Nat.le_mul_of_pos_left B (hp.trans_le hpn)
  omega

end FArc.MinorAux
