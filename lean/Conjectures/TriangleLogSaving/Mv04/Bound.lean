import Conjectures.TriangleLogSaving.Mv04.MassSum

open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

def divSum (n q : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ mods n, f i * (if i ∣ q then 1 else 0)

private lemma weighted_eq (n x : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ (Qset n).filter (· ≤ x), wfn n q * divSum n q f) =
      (∑ q ∈ (Qset n).filter (· ≤ x), wfn n q) * mass n f +
      ∑ m ∈ mods n, f m * discrepancy n m x := by
  unfold discrepancy divSum mass delta
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s:=mods n) (t:=(Qset n).filter (· ≤ x))
    (f:=fun m q => f m * (wfn n q * ((if m ∣ q then 1 else 0) - dens n m)))]
  rw [sum_comm (s:=mods n) (t:=(Qset n).filter (· ≤ x))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring

private lemma weight_sum (n x : ℕ) :
    |∑ q ∈ (Qset n).filter (· ≤ x), wfn n q| ≤ 7 * n := by
  have hc : ((Qset n).filter (· ≤ x)).card ≤ n :=
    (card_le_card (filter_subset _ _)).trans
      ((card_le_card (filter_subset _ (range n))).trans_eq (card_range n))
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun q _ => wfn_abs_le n q).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)

private lemma budget {n L : ℝ} (hn : 0 ≤ n) (hL : 1024 ≤ L) :
    7 * n * (20 / L^6) + 3*L * (n / L^6) ≤ n / (64 * L^2) := by
  have hp : 0 < L := by linarith
  have hl : 1 ≤ L := by linarith
  have hh : 64 * (140 + 3*L) ≤ L^4 := by
    have h₁ : L^2 ≤ L^4 := pow_le_pow_right₀ hl (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hL hp.le]
  calc
    _ = n * (140+3*L) / L^6 := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = n * L^2 * (64 * (140+3*L)) := by ring
        _ ≤ n * L^2 * L^4 := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = n * L^6 := by ring

private lemma weighted_bound {n x : ℕ} (hn : Large n) (f : ℕ → ℝ)
    (hf : ∀ m ∈ mods n, |f m| ≤ 3 * Real.log n)
    (hm : |mass n f| ≤ 20 / Real.log n ^ 6)
    (hi : (∑ m ∈ mods n, |discrepancy n m x|) ≤ (n:ℝ)/(Real.log n)^6) :
    |∑ q ∈ (Qset n).filter (· ≤ x), wfn n q * divSum n q f| ≤
      (n:ℝ) / (64 * Real.log n ^ 2) := by
  have hl := hn.lp
  rw [weighted_eq]
  refine (abs_add_le _ _).trans (le_trans ?_ (budget (Nat.cast_nonneg n) hn.log))
  refine add_le_add ?_ ?_
  · rw [abs_mul]
    exact mul_le_mul (weight_sum n x) hm (abs_nonneg _) (by positivity)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun m h => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf m h) (abs_nonneg _)

private lemma log_q_bound {n q : ℕ} (h : Large n) (hq : q ∈ Qset n) :
    1 ≤ Real.log q := by
  have hn := h.big
  have hc : 4 ≤ q := by have := (mem_filter.mp hq).2.1; omega
  have h4 : (1:ℝ) ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hc))

theorem bounded (hi : InnerBound) : ∀ᶠ n : ℕ in atTop,
    |∑ q ∈ Qset n, wfn n q * (divSum n q (middle n) + divSum n q (extra n) / Real.log q)| ≤
      (n:ℝ) / (32 * Real.log n ^ 2) := by
  obtain ⟨C,_,hC⟩ := Mv01T3.vm_div_totient_sum_bound
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hi,large_eventually,ht.eventually_ge_atTop C] with n hi hn hcn
  have hl := hn.lp
  have hml : |mass n (middle n)| ≤ 20 / Real.log n ^ 6 :=
    (mass_middle hn).trans (div_le_div₀ (by norm_num) (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by linarith only [hn.log]) (by decide)))
  have hs : ∀ i ∈ Qset n, i ≤ n := fun i h => (mem_range.mp (mem_filter.mp h).1).le
  have ha := weighted_bound hn (middle n)
    (fun m _ => (middle_abs n m).trans (by linarith only [hn.log])) hml (hi n le_rfl)
  rw [filter_eq_self.mpr hs] at ha
  have hb := abel (Qset n) (fun q => wfn n q * divSum n q (extra n))
    (by positivity : 0 ≤ (n:ℝ)/(64 * Real.log n ^ 2))
    (fun q hq => weighted_bound hn (extra n) (fun _ => extra_abs hn)
      (mass_extra hn hC hcn) (hi _ (hs q hq)))
    (fun q => 1 / Real.log q) 1 zero_le_one
    (fun i h => let hlog := log_q_bound hn h
                ⟨div_nonneg zero_le_one (zero_le_one.trans hlog), div_le_self zero_le_one hlog⟩)
    (fun i h j _ hij => div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le (log_q_bound hn h))
      (Real.log_le_log (by have := (mem_filter.mp h).2.1; exact_mod_cast (show 0 < i by omega))
        (by exact_mod_cast hij)))
  rw [mul_one] at hb
  simp only [mul_add,sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [show (∑ q ∈ Qset n, wfn n q * (divSum n q (extra n) / Real.log q)) =
    ∑ q ∈ Qset n, wfn n q * divSum n q (extra n) * (1 / Real.log q)
    from sum_congr rfl (fun _ _ => by ring)]
  exact (add_le_add ha hb).trans_eq (by ring)

end MVFour
