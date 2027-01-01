import Conjectures.TriangleLogSaving.Mv04.MassPower
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

def low (n : ℕ) := cut n 10

structure Large (n : ℕ) : Prop where
  big : 1025 ≤ n
  log : 1024 ≤ Real.log n
  lo : 2 ≤ low n
  hi : low n ≤ U n
  c10 : low n ^ 10 ≤ n
  c12 : n ≤ low n ^ 12
  u4 : U n ^ 4 ≤ n
  band : low n * U n ≤ Y n
  ym : Y n ≤ n
  mob : MobLaw n

lemma cut_of_le {a j n : ℕ} (ha : a ≤ n) (h : a^j ≤ n) : a ≤ cut n j := by
  have hs : Icc 1 a ⊆ (Icc 1 n).filter fun k => k^j ≤ n := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans ha⟩,(Nat.pow_le_pow_left h2 _).trans h⟩
  unfold cut
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs

lemma root_bound {n m j : ℕ} (hj : j ≠ 0) (h : m^j ≤ n) :
    (m:ℝ) ≤ (n:ℝ)^(1/(j:ℝ)) := by
  have h' : (m:ℝ)^j ≤ (n:ℝ) := by exact_mod_cast h
  have h0 : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have b := Real.rpow_le_rpow (by positivity) h' (by positivity : 0 ≤ (1/(j:ℝ)))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div,
    div_self h0,Real.rpow_one] at b

lemma large_eventually : ∀ᶠ n : ℕ in atTop, Large n := by
  have hh : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((32:ℕ)^10),hh.eventually_ge_atTop 1024,
    little_power 1 (3/20) (by norm_num) 30,mob_law] with n h32 hl ht hm
  have hn : 1025 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlow : 32 ≤ low n := cut_of_le (by omega) h32
  have hc : low n ^ 10 ≤ n := (cut_bounds (by omega : 1 ≤ n)).2
  have hu : U n ^ 4 ≤ n := (cut_bounds (by omega : 1 ≤ n)).2
  have hcn : low n ≤ n := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) _).trans hc
  have hi : low n ≤ U n :=
    cut_of_le hcn ((Nat.pow_le_pow_right (by omega : 0 < low n) (by decide : 4 ≤ 10)).trans hc)
  have hcl : n < (low n + 1)^10 := by
    by_contra! h
    have h' : low n + 1 ≤ n := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) _).trans h
    have hc' : low n + 1 ≤ low n := cut_of_le h' h
    omega
  have hc12 : n ≤ low n ^ 12 := calc
    n ≤ (low n+1)^10 := hcl.le
    _ ≤ (2*low n)^10 := Nat.pow_le_pow_left (by omega) _
    _ = low n ^ 10 * 32 ^ 2 := by rw [mul_pow,mul_comm];rfl
    _ ≤ low n ^ 10 * low n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlow _)
    _ = _ := (pow_add _ 10 2).symm
  have hL : 1 ≤ Real.log n := by linarith
  refine ⟨hn,hl,by omega,hi,hc,hc12,hu,?_,?_,hm⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),Nat.cast_mul,Real.sqrt_eq_rpow]
    have h1 : (low n:ℝ) ≤ (n:ℝ)^(1/10:ℝ) := by
      simpa using root_bound (by decide : (10:ℕ) ≠ 0) hc
    have h2 : (U n:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
      simpa using root_bound (by decide : (4:ℕ) ≠ 0) hu
    rw [one_mul] at ht
    refine (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
      ht (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num
  · have h : Real.sqrt n / Real.log n ^ 30 ≤ (n:ℝ) := by
      apply (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hL)).trans
      rw [Real.sqrt_eq_rpow]
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/2:ℝ) ≤ 1)
    unfold Y
    simpa using Nat.floor_mono h

variable {n : ℕ}
lemma Large.un (h : Large n) : U n ≤ n := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans h.u4
lemma Large.uy (h : Large n) : U n ≤ Y n :=
  (Nat.le_mul_of_pos_left _ (show 0 < low n by have := h.lo;omega)).trans h.band
lemma Large.lp (h : Large n) : 0 < Real.log n := by linarith [h.log]
lemma Large.np (h : Large n) : 0 < n := lt_of_lt_of_le (by decide) h.big
lemma Large.uq (h : Large n) {q : ℕ} (hq : q ∈ Qset n) : U n < q := by
  have hu : 2 ≤ U n := h.lo.trans h.hi
  have h2 : 2*U n ≤ n := by
    apply le_trans _ h.u4
    have h3 : 2 ≤ U n^3 := hu.trans (Nat.le_self_pow (by decide) _)
    simpa [pow_succ] using Nat.mul_le_mul_right (U n) h3
  have := (mem_filter.mp hq).2.1
  omega

end MVFour
