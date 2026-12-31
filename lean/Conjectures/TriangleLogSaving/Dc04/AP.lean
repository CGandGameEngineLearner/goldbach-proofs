import Conjectures.TriangleLogSaving.Dc04.Scale

import Conjectures.TriangleLogSaving.Gv03.Progress

-- Uses our earlier CellP.progress, the community GRH progression estimate and the GRH proof by Levent Alpöge with Claude.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology


theorem wt_bound {T X : ℕ} (h : Scale T X) {m : ℕ} (hm : m ≤ X) : |wt m| ≤ T := by
  unfold wt
  split
  next hp =>
    have hp' : (1:ℝ) ≤ m := by exact_mod_cast hp.one_lt.le
    rw [abs_of_nonneg (Real.log_nonneg hp')]
    exact (Real.log_le_log (by linarith) (by exact_mod_cast hm)).trans h.logs
  next => simp

private theorem lone {T X : ℕ} (h : Scale T X) (b a l u : ℕ) (hu : u ≤ X)
    (ha : ¬Nat.Coprime a b) :
    |∑ n ∈ (Ico l u).filter (fun n => n % b = a % b), wt n| ≤ T := by
  let d := a.gcd b
  have hd : d ≠ 1 := ha
  let S := (Ico l u).filter (fun n => n % b = a % b)
  have hz (n : ℕ) (hn : n ∈ S) (hne : n ≠ d) : wt n = 0 := by
    apply ite_eq_right
    intro hp
    have he : n ≡ a [MOD b] := (mem_filter.mp hn).2
    have hn' : d ∣ n := by
      rw [Nat.dvd_iff_mod_eq_zero, (he.of_dvd (Nat.gcd_dvd_right a b) : n % d = a % d)]
      exact Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)
    exact hne ((hp.eq_one_or_self_of_dvd d hn').resolve_left hd).symm
  by_cases hm : d ∈ S
  · rw [sum_eq_single_of_mem d hm hz]
    exact wt_bound h ((mem_Ico.mp (mem_filter.mp hm).1).2.le.trans hu)
  · have hz' : ∀ n ∈ S, wt n = 0 := fun n hn => hz n hn (by rintro rfl; contradiction)
    rw [sum_eq_zero hz', abs_zero]
    positivity

def AP (T X : ℕ) := ∀ (b a l u : ℕ), 1 ≤ b → b ≤ T^400 → l ≤ u → u ≤ X →
    |(∑ n ∈ (Ico l u).filter (fun n => n % b = a % b), wt n) -
       (if Nat.Coprime a b then ((u-l:ℕ):ℝ)/b.totient else 0)| * (T:ℝ)^4000 ≤ X

theorem uniformAP : ∀ᶠ T : ℕ in atTop, ∀ X : ℕ, Scale T X → AP T X := by
  obtain ⟨C,hc,hp⟩ := CellP.progress
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with T hT X hx
  change C ≤ T at hT
  intro b a l u hb hb' hl hu
  have ht := hx.one
  by_cases ha : Nat.Coprime a b
  · rw [ite_eq_left ha]
    have hh := hp X b a l u hx.start hb (hb'.trans hx.height) ha hl hu
    have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X from hx.xpos))
    have hτ : CellP.tau X ^ 4 ≤ (T:ℝ)^2 := by
      rw [CellP.tau, show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hL]
      gcongr
      exact hx.logs
    have hy : (T:ℝ)^5000 ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
      exact hx.size
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    calc
      _ ≤ (T:ℝ) * (T:ℝ)^2 * Real.sqrt X * (T:ℝ)^4000 := by gcongr
      _ = (T:ℝ)^4003 * Real.sqrt X := by ring
      _ ≤ Real.sqrt X * Real.sqrt X := by
        gcongr
        exact (pow_le_pow_right₀ ht (by decide : 4003 ≤ 5000)).trans hy
      _ = X := Real.mul_self_sqrt (by positivity)
  · rw [ite_eq_right ha,sub_zero]
    refine (mul_le_mul_of_nonneg_right (lone hx b a l u hu ha) (by positivity)).trans ?_
    rw [← pow_succ']
    exact hx.more (by decide)

end DR
