import Conjectures.TriangleLogSaving.Gr05.Fold
import Conjectures.TriangleLogSaving.Gr05.Rates
import Conjectures.TriangleLogSaving.Gr05.Price

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


structure Bank (N k : ℕ) : Prop where
  lg : 100 ≤ level N
  room : (level N)^500 ≤ rack N
  full : (rack N)^10000 = N
  sq : (level N)^400 ≤ (Y N:ℝ)
  yn : Y N < N
  pos : 0 < k
  cut : (level N)^300 ≤ (2:ℝ)^k
  pay : (Y N:ℝ)^k ≤ rack N
  price : 0 < cash N ∧ cash N ≤ level N
  cost : ∀ P ⊆ (Y N).primesLE, costT P ≤ (level N)^2

theorem bank : ∀ᶠ N : ℕ in atTop, ∃ k, Bank N k := by
  obtain ⟨a,ha,hp⟩ := price
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (isLittleO_log_rpow_rpow_atTop (500:ℕ)
    (by norm_num : (0:ℝ)<1/10000)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [hp,rates,ht.eventually (eventually_ge_atTop 100),
    ht.eventually (eventually_ge_atTop (1/a^2)),
    tendsto_natCast_atTop_atTop.eventually hr] with N hp hy hl ha' hr
  obtain ⟨hs,hn,k,hk,hc,ht⟩ := hy
  have h : 0 < level N := by linarith
  refine ⟨k, hl, ?_, ?_, hs, hn, hk, hc, ht, ⟨?_, hp.2.1.trans ?_⟩, hp.2.2⟩
  · rw [rpow_natCast, norm_of_nonneg (show 0 ≤ (log (N:ℝ))^500 from pow_nonneg h.le _),
      norm_of_nonneg (Real.rpow_nonneg (by positivity) _),one_mul] at hr
    exact hr
  · rw [rack, ← rpow_mul_natCast (by positivity)]
    norm_num
  · exact lt_of_lt_of_le (mul_pos ha (Real.sqrt_pos.mpr h)) hp.1
  · rw [div_le_iff₀ ha,root,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq (level N),mul_assoc]
    exact le_mul_of_one_le_right h.le ((div_le_iff₀ (by positivity)).mp ha')

namespace Bank
variable {N k : ℕ} (g : Bank N k)
include g
lemma l : 1 ≤ level N := le_trans (by norm_num) g.lg
lemma r : level N ≤ rack N := (le_self_pow₀ g.l (by decide : (500:ℕ) ≠ 0)).trans g.room
lemma y : 1 ≤ Y N := by exact_mod_cast (one_le_pow₀ g.l).trans g.sq
lemma lp : 0 < level N := lt_of_lt_of_le zero_lt_one g.l
lemma rp : 0 < rack N := g.lp.trans_le g.r
lemma np : 0 < N := lt_of_le_of_lt (Nat.zero_le _) g.yn
lemma budget {i : ℕ} (hi : i ≤ 10000) : (rack N)^i ≤ N :=
    (pow_le_pow_right₀ (g.l.trans g.r) hi).trans g.full.le

lemma shrunk {P s : Finset ℕ} (hp : P ⊆ (Y N).primesLE) (hs : s ∈ tiny P k) :
    0 < qr s ∧ (qr s:ℝ) ≤ rack N ∧ s ⊆ (Y N).primesLE := by
  obtain ⟨a,b,c⟩ := tiny_le g.y hp hs
  exact ⟨a, le_trans (by exact_mod_cast b) g.pay,c⟩
lemma bill {P : Finset ℕ} (hp : P ⊆ (Y N).primesLE) : ((tiny P k).card:ℝ) ≤ rack N :=
  le_trans (by exact_mod_cast (tiny_card (k := k) g.y hp)) g.pay
end Bank

lemma norm_wave (α : ℝ) (z : ℕ) : ‖wave α z‖ = 1 := by
  simp [wave,Complex.norm_exp]

lemma room_wave {α : ℝ} {N l h : ℕ} (hn : 0 < N) (hh : h ≤ 15*N) :
    ‖∑ z ∈ Icc l h, wave α z‖ ≤ 20*(N:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show (Icc l h).card ≤ 20*N by rw [Nat.card_Icc];omega)

end Crown
