import Conjectures.Goldbach.SurplusAffineHingeMove.HPeel
import Conjectures.Goldbach.SurplusAffineHingeMove.HExceptional
import Conjectures.Goldbach.SurplusAffineHingeMove.HElementary
import Conjectures.Goldbach.SurplusAffineHingeMove.HOuterLaw
namespace NianAffineMove
open Finset Filter
open scoped Classical
noncomputable section

set_option maxRecDepth 4096 in
private lemma rad_bulk {N g m : ℕ} {δ : ℝ}
    (hn : 4 ≤ N) (hl : 4096 ≤ Real.log N)
    (hlim : 26*Real.log (Real.log N) ≤ Real.sqrt (Real.log N))
    (hg : 1 ≤ g) (hm : m ∈ support N g) (hgood : ¬exc N δ m) :
    3/4-u N g ≤ u N (rad m) := by
  have hL : 0 < Real.log N := by linarith
  have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hr : 0 < rad m := prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hrep : 0 < rep m := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd m.prod_primeFactors_dvd) hm'
  have hrep' : (m:ℝ) = (rep m:ℝ) * (rad m:ℝ) := by
    have h : rep m * rad m = m := Nat.div_mul_cancel m.prod_primeFactors_dvd
    exact_mod_cast h.symm
  have h0 : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg0 : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hv := Real.log_le_log (div_pos h0 (pow_pos hL 300)) (mem_filter.mp hm).2.2.1
  rw [Real.log_div h0.ne' (pow_pos hL 300).ne',Real.log_pow,Nat.cast_mul,hrep',
    Real.log_mul hg0.ne' (by positivity),Real.log_mul (by positivity) (by positivity)] at hv
  push_cast at hv
  have hsq : 64 ≤ Real.sqrt (Real.log N) := by
    rw [Real.le_sqrt (by norm_num) hL.le]
    linarith
  have hsq2 := Real.sq_sqrt hL.le
  have ht : 64 * Real.sqrt (Real.log N) ≤ Real.log N := by
    nlinarith only [hsq2,mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (Real.log N))]
  have he : Real.log (rep m) ≤ Real.sqrt (Real.log N) :=
    le_of_not_gt (fun v => hgood (Or.inl v))
  unfold u
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hL]
  linarith only [ht,hlim,hv,he,Real.sqrt_nonneg (Real.log N)]

private lemma H_abs_cap {N m : ℕ} (hL : 0 < Real.log N) {a : ℝ} (ha : a ≤ 1) :
    |H N m a| ≤ (2:ℝ)^m.primeFactors.card := by
  unfold H
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_abs_moebius m))
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul,abs_of_nonneg (le_max_left (0:ℝ) (a-u N d))]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (max_le zero_le_one ((sub_le_self a (Peel.u_nn hL d)).trans ha))

private lemma H_abs_swing {N m : ℕ} {h a : ℝ} (b : Bool) (hL : 0 < Real.log N)
    (ha : a ≤ 1) (ha' : a+h ≤ 1) :
    swing b h (H N m) a ≤ 2*(2:ℝ)^m.primeFactors.card := by
  cases b
  · change |H N m a| ≤ _
    exact (H_abs_cap hL ha).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · change |H N m a-H N m (a+h)| ≤ _
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (H_abs_cap hL ha) (H_abs_cap hL ha'))

lemma accounting (inv : InvInput) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (g : ℕ) (b : Bool) (h a : ℝ), 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
    |h| ≤ 1 → δ/2 ≤ a → δ/2 ≤ a+h → a ≤ 501/1000 - u N g → a+h ≤ 501/1000 - u N g →
    (∑ m ∈ support N g, swing b h (H N m) a) ≤
      (∑ m ∈ support N g, firstBill N m b h) +
      (∑ m ∈ support N g, pairBill N m δ b h a) + ((N:ℝ)/g)/(Real.log N)^3 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [exceptional inv hd,logEscapes δ hd,ht.eventually_ge_atTop 4096,
    eventually_ge_atTop 4] with N hex hlim hl hn
  intro g b h a hg hg' hh ha ha' hz hz'
  change 4096 ≤ Real.log N at hl
  have hL : 0 < Real.log N := by linarith
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have hg0 : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hl1 : 1 ≤ (N:ℝ)/g := (one_le_div hg0).mpr <| hg'.trans
    (Real.rpow_le_self_of_one_le hN.le (by linarith))
  have hv := hex ((N:ℝ)/g) hl1 (div_le_self (Nat.cast_nonneg _) hg1)
  have hgu : u N g ≤ 1/2-δ := by
    have hx := Real.log_le_log hg0 hg'
    rw [Real.log_rpow (zero_lt_one.trans hN)] at hx
    exact (div_le_iff₀ hL).mpr hx
  have hun := Peel.u_nn hL g
  let loss (m : ℕ) : ℝ := if exc N δ m then 2*(2:ℝ)^m.primeFactors.card else 0
  have per (m : ℕ) (hm : m ∈ support N g) :
      swing b h (H N m) a ≤ (firstBill N m b h + pairBill N m δ b h a) + loss m := by
    by_cases he : exc N δ m
    · rw [show loss m = _ from ite_eq_left he]
      apply (H_abs_swing b hL (by linarith : a ≤ 1) (by linarith : a+h ≤ 1)).trans
      exact le_add_of_nonneg_left (add_nonneg (Peel.bill_nn hL m b h) (Peel.pair_nn N m δ b h a))
    · have hrad := rad_bulk hn hl hlim.2.2.1 hg hm he
      obtain ⟨hmin,hmax⟩ := mem_Icc.mp (mem_filter.mp hm).1
      rw [show loss m = 0 from ite_eq_right he,add_zero]
      exact peel b (by linarith) hmin (hmax.trans (Nat.div_le_self _ _)) hd hh he
        (by linarith) ha ha' (by linarith) (by linarith)
  have hsub : (support N g).filter (exc N δ) ⊆ (Icc 1 ⌊(N:ℝ)/g⌋₊).filter (exc N δ) := by
    intro m hm
    obtain ⟨h,ht⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp h).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,Nat.le_floor ?_⟩,ht⟩
    rw [le_div_iff₀ hg0]
    exact_mod_cast (Nat.le_div_iff_mul_le hg).mp h2
  refine (sum_le_sum per).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  apply add_le_add le_rfl
  unfold loss
  rw [←sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans hv

end
end NianAffineMove
