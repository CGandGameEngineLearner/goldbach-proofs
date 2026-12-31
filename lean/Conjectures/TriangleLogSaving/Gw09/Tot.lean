import Conjectures.TriangleLogSaving.Gw09.Defs
import Conjectures.TriangleLogSaving.Gv03.Defs

-- Uses the prime cutoff from our GV03 proof.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ExtraS

theorem adjust_ge (n : ℕ) (hn : 1 ≤ n) : 1 ≤ adjust n := by
  have h : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  exact (one_le_div h).mpr (by exact_mod_cast Nat.totient_le n)

private def facT (p : ℕ) : ℝ := 1 + ((p : ℝ) - 1)⁻¹

private theorem eulerT (n : ℕ) (hn : 1 ≤ n) :
    adjust n = ∏ p ∈ n.primeFactors, facT p := by
  have h : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 1 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) :=
    prod_pos fun p hp => sub_pos.mpr (hpos p hp)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  rw [show (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) from prod_congr rfl fun p hp => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]] at he
  unfold adjust
  rw [div_eq_iff h.ne', ← mul_left_inj' hprod.ne', mul_right_comm _ _ (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)),
    ← he, mul_comm (n.totient : ℝ), ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hh := sub_pos.mpr (hpos p hp)
  unfold facT
  field_simp
  ring

private theorem sizeT : ∀ᶠ n : ℕ in atTop,
    (n.primeFactors.card : ℝ) * (2 / exp (CellP.tau n)) ≤ log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto CellP.tau atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually ((isLittleO_pow_exp_pos_mul_atTop 2 (show (0:ℝ) < 1 by norm_num)).bound
      (show 0 < log 2 ^ 2 / 2 by positivity))] with n hn hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (CellP.tau n)), one_mul, abs_of_pos (exp_pos _)] at hb
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  unfold CellP.tau at hb
  rw [sq_sqrt hlog] at hb
  have hpow : (2:ℕ)^n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^n.primeFactors.card)
    (show (2:ℝ)^n.primeFactors.card ≤ n by exact_mod_cast hpow)
  rw [log_pow] at hl
  rw [← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ h2
  unfold CellP.tau
  linarith

theorem adjust_prod : ∀ᶠ n : ℕ in atTop,
    adjust n ≤ 4 * ∏ p ∈ CellP.oddP (CellP.boundP n),
      (if p ∣ n then 1 + ((p:ℝ)-1)⁻¹ else 1) := by
  filter_upwards [sizeT, eventually_ge_atTop 1] with n hs hn
  let P := CellP.oddP (CellP.boundP n)
  let S := insert 2 P
  let T := n.primeFactors.filter fun p => p ∉ S
  let c := 2 / exp (CellP.tau n)
  have hc : 0 < c := by unfold c; positivity
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primesLE (mem_erase.mp hp).2
  have hf (p : ℕ) (hp : p.Prime) : 1 ≤ facT p := by
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr h.le))
  have ht : (∏ p ∈ T, facT p) ≤ 2 := by
    calc
      _ ≤ ∏ _p ∈ T, (1 + c) := by
        refine prod_le_prod₀ (fun p hp => zero_le_one.trans
          (hf p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))) ?_
        intro p hp
        obtain ⟨hp', hnot⟩ := mem_filter.mp hp
        have hpr := Nat.prime_of_mem_primeFactors hp'
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
        have hlt : exp (CellP.tau n) < p := by
          by_contra! h
          apply hnot
          by_cases he : p = 2
          · exact mem_insert.mpr (.inl he)
          exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he, Nat.mem_primesLE.mpr
            ⟨Nat.le_floor h, hpr⟩⟩))
        apply add_le_add_right
        rw [← one_div, div_le_div_iff₀ (by linarith : 0 < (p : ℝ)-1) (exp_pos _)]
        linarith
      _ ≤ exp (∑ _p ∈ T, c) := Real.prod_one_add_le_exp_sum T (fun _ => hc.le)
      _ ≤ exp (log 2) := by
        rw [sum_const, nsmul_eq_mul]
        exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_le _ _)) hc.le).trans hs)
      _ = 2 := exp_log (by norm_num)
  let Q := P.filter fun p => p ∣ n
  have hsmall : (∏ p ∈ n.primeFactors.filter (· ∈ S), facT p) ≤
      ∏ p ∈ insert 2 Q, facT p := by
    have hsub : n.primeFactors.filter (· ∈ S) ⊆ insert 2 Q := by
      intro p hp
      obtain ⟨hp', hmem⟩ := mem_filter.mp hp
      exact mem_insert.mpr ((mem_insert.mp hmem).imp_right fun h =>
        mem_filter.mpr ⟨h, Nat.dvd_of_mem_primeFactors hp'⟩)
    have hpos (p : ℕ) (hp : p ∈ insert 2 Q) : 1 ≤ facT p :=
      hf p (hprime p (mem_insert.mpr ((mem_insert.mp hp).imp_right fun h => (mem_filter.mp h).1)))
    exact prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (hpos p (hsub hp))) (fun p hp _ => hpos p hp)
  rw [eulerT n hn, ← prod_filter_mul_prod_filter_not n.primeFactors (· ∈ S)]
  refine (mul_le_mul hsmall ht (prod_nonneg fun p hp => zero_le_one.trans
    (hf p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))) ?_).trans ?_
  · exact prod_nonneg fun p hp => zero_le_one.trans (hf p (hprime p
      (mem_insert.mpr ((mem_insert.mp hp).imp_right fun h => (mem_filter.mp h).1))))
  have hnot : 2 ∉ Q := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  rw [prod_insert hnot, show facT 2 = 2 by norm_num [facT]]
  unfold Q P
  rw [prod_filter]
  unfold facT
  have hh (x : ℝ) : 2 * x * 2 = 4 * x := by ring
  rw [hh]

end ExtraS
