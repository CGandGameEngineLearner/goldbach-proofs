
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.Weil


/-! Effective Chebotarev. All constants are uniform in the conjugacy class.
The prime-power term has its own exact expression and upper bound. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable {P : Type*} {d q g B : ℕ} {T : Table G I} {X : Places G P}
  {A : Euler T X} {D : Constants G d}

theorem half_power (hq : 2 ≤ q) (n : ℕ) :
    (q : ℝ) ^ (n/2) ≤ Q q n := by
  unfold Q
  have he : (q : ℝ) ^ (n/2) = (Real.sqrt q) ^ (n/2*2) := by
    rw [Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [he]
  exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by exact_mod_cast
    (by omega : 1 ≤ q))) (Nat.div_mul_le_self n 2)

theorem divisor_sum (hq : 2 ≤ q) (n : ℕ) :
    (∑ r ∈ n.properDivisors, (q : ℝ)^r) ≤ 2 * Q q n := by
  have hhalf : n.properDivisors ⊆ range (n/2+1) := by
    intro r hr
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact (Nat.mul_le_mul_left r (Nat.one_lt_div_of_mem_properDivisors hr)).trans
      (Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hr).1).le
  have hsum (a : ℕ) : (∑ i ∈ range (a+1), (q : ℝ)^i) ≤ 2 * (q : ℝ)^a := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [sum_range_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left (by exact_mod_cast hq : (2:ℝ) ≤ q)
        (by positivity : 0 ≤ (q:ℝ)^a)
      linarith
  exact (sum_le_sum_of_subset_of_nonneg hhalf (fun _ _ _ => by positivity)).trans
    ((hsum _).trans (mul_le_mul_of_nonneg_left (half_power hq n) (by norm_num)))

def threshold (q order g B : ℕ) : ℕ := 2 * (Nat.log q (order * (3 * budget g B)) + 1)

theorem above {order n : ℕ} (hq : 2 ≤ q) (hn : threshold q order g B ≤ n) :
    (order : ℝ) * (3 * budget g B) < Q q n := by
  apply lt_of_lt_of_le _ (half_power hq n)
  have ht := Nat.lt_pow_succ_log_self (show 1 < q by omega) (order * (3 * budget g B))
  unfold threshold at hn
  have hi : Nat.log q (order * (3 * budget g B)) + 1 ≤ n/2 := by omega
  exact_mod_cast ht.trans_le (Nat.pow_le_pow_right (by omega : 0 < q) hi)

namespace Weil
variable (H : Weil A D q g B)
include H

theorem prime_powers (c : I) (n : ℕ) :
    (X.powers T c n : ℝ) ≤ 2 * budget g B * Q q n := by
  rw [Places.powers]
  push_cast
  calc
    _ ≤ ∑ r ∈ n.properDivisors, (budget g B : ℝ) * (q : ℝ)^r := by
      refine sum_le_sum fun r hr => ?_
      have hh : X.count T c r (n/r) ≤ (X.U r).card := card_filter_le _ _
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hh :
        (X.count T c r (n/r) : ℝ) ≤ (X.U r).card) (Nat.cast_nonneg r)).trans
          (H.base_bound (Nat.pos_of_mem_properDivisors hr))
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (2:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (divisor_sum H.size n) (by positivity)

theorem exact_error (c : I) {n : ℕ} (hn : 0 < n) :
    |(n : ℝ) * X.piC T c n - D.rate T c n * (q : ℝ)^n| ≤
      (2*g+(B : ℝ)+1) * Q q n + X.powers T c n := by
  have h := H.weighted_bound c hn
  rw [X.separate T c hn] at h
  push_cast at h
  have hp := Nat.cast_nonneg (α := ℝ) (X.powers T c n)
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem effective (c : I) {n : ℕ} (hn : 0 < n) :
    |(X.piC T c n : ℝ) - D.rate T c n * (q : ℝ)^n / n| ≤
      (2*g+(B : ℝ)+2) * Q q n / n + (X.powers T c n : ℝ) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e := H.exact_error c hn
  have hq := Qone H.size n
  rw [← add_div, ← mul_div_cancel_right₀ (X.piC T c n : ℝ) hn'.ne', ← sub_div, abs_div,
    abs_of_pos hn', mul_comm (X.piC T c n : ℝ)]
  exact div_le_div_of_nonneg_right (by linarith) hn'.le

theorem uniform (c : I) {n : ℕ} (hn : 0 < n) :
    |(n : ℝ) * X.piC T c n - D.rate T c n * (q : ℝ)^n| ≤ 3 * budget g B * Q q n := by
  refine (H.exact_error c hn).trans ?_
  have h := H.prime_powers c n
  have hq := Qone H.size n
  unfold budget at *
  push_cast at *
  linarith

theorem positive (c : I) {n : ℕ} (hc : D.compatible T c n)
    (hn : threshold q (Fintype.card G) g B ≤ n) : 1 ≤ X.piC T c n := by
  have hn' : 0 < n := by unfold threshold at hn; omega
  have h := (abs_le.mp (H.uniform c hn')).1
  have ha := above H.size hn
  have hg : (0:ℝ) < D.geom := by exact_mod_cast D.geom_pos
  have hs : (1:ℝ) ≤ T.size c := by exact_mod_cast T.size_pos c
  have he : (D.geom : ℝ) ≤ Fintype.card G := by exact_mod_cast D.geom_le
  have hp := Qone H.size n
  have bound : 3 * (budget g B : ℝ) < D.rate T c n * Q q n := by
    unfold Constants.compatible at hc
    rw [Constants.rate, ite_eq_left hc, div_mul_eq_mul_div, lt_div_iff₀ hg,
      mul_comm _ (D.geom : ℝ)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
      (ha.trans_le (le_mul_of_one_le_left (by linarith) hs))
  have strict := mul_lt_mul_of_pos_right bound (by linarith : 0 < Q q n)
  rw [mul_assoc (D.rate T c n), ← sq, Qsq] at strict
  by_contra! hzero
  rw [show X.piC T c n = 0 by omega, Nat.cast_zero] at h
  linarith

theorem infinitely_many [NeZero d] (c : I) :
    {v : P | v ∈ X.U (X.deg v) ∧ T.cl (X.fr v) = c}.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := (hf.image X.deg).bddAbove
  obtain ⟨n,hn,hc⟩ := D.progress T c (max (b+1) (threshold q (Fintype.card G) g B))
  have hp := H.positive c hc ((le_max_right _ _).trans hn)
  obtain ⟨v,hv⟩ := card_pos.mp hp
  obtain ⟨hu,hv⟩ := mem_filter.mp hv
  rw [pow_one] at hv
  have hd := X.degree n v hu
  have hl : n ≤ b := hb ⟨v, ⟨by rw [hd]; exact hu, hv⟩, hd⟩
  omega

end Weil
end LanglandsGaloisGeo.WeightsChebotarev.Artin
