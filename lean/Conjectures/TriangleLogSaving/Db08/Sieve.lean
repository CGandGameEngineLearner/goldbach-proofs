import Conjectures.TriangleLogSaving.Db08.Defs
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve

-- The progression sieve used below is due to zcxiaobao.
namespace DBEnd
open Finset

private theorem sieved {w N a v M : ℕ} (hw : 2 ≤ w)
    (hm : (∑ p ∈ small w, Real.log p / (p:ℝ)) ≤ 2*Real.log w)
    (hn : 0 < N) (he : Even N) (hv : 0 < v)
    (hvp : ∀ p ∈ small w, ¬ p ∣ v)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i ∈ range M ∧
      ∀ p ∈ small w, ¬ p ∣ (a+v*i) ∧ (a+v*i) % p ≠ N % p) :
    (S.card : ℝ) ≤ 2 * M * factor N w + err w := by
  have hr : 2 ≤ w^8 := by
    calc
      _ ≤ 2^8 := by decide
      _ ≤ w^8 := Nat.pow_le_pow_left hw _
  have hb : (∑ p ∈ small w, nu N p / (p:ℝ) * Real.log p) ≤
      Real.log ↑(w^8 : ℕ) / 2 := by
    calc
      _ ≤ ∑ p ∈ small w, 2 * (Real.log p / (p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by
          exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show nu N p ≤ 2 by unfold nu; split <;> norm_num)
            hlog) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum, Nat.cast_pow, Real.log_pow]
        norm_num
        linarith
  have ht := (Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
    N a v M (w^8) hn he hv hr (small w)
    (fun p hp => ⟨(mem_filter.mp hp).2, hvp p hp⟩)).2 hb
  refine le_trans ?_ ht
  exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr (hs i hi))

private theorem avoids {w p q : ℕ} (hp : p ∈ small w) (hq : q.Prime)
    (hlt : w < q) : ¬ p ∣ q := by
  have h := mem_Icc.mp (mem_filter.mp hp).1
  exact fun hd => (lt_of_le_of_lt h.2 hlt).ne ((Nat.dvd_prime_two_le hq h.1).mp hd)

theorem counts {K A N : ℕ} (hk : 256 ≤ K) (hn : 8^K ≤ N) (he : Even N)
    (hm : (∑ p ∈ small (W K), Real.log p / (p:ℝ)) ≤ 2*Real.log (W K)) :
    ((leftP K A).card:ℝ) ≤ 2*width K A*(∏ p ∈ small (W K), (1 - 1 / (p:ℝ))) + err (W K) ∧
    ∀ i ∈ leftP K A, ((rightP N K A (base K+i)).card:ℝ) ≤
      2*width K A*base K*factor N (W K) + err (W K) := by
  have hw : 2 ≤ W K := by
    exact (show 2 ≤ 2^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 1 ≤ K/256 by omega))
  have hwb : W K < base K :=
    pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (show K/256 < K by omega)
  constructor
  · let T := 2 * ∏ p ∈ small (W K), p
    have ht : 0 < T := Nat.mul_pos (by decide)
      (prod_pos fun p hp => (mem_filter.mp hp).2.pos)
    have hd (p : ℕ) (hp : p ∈ small (W K)) : p ∣ T :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x : ℕ => x) hp) _
    have hf : factor T (W K) = ∏ p ∈ small (W K), (1 - 1 / (p:ℝ)) := by
      apply prod_congr rfl
      intro p hp
      simp [nu, hd p hp]
    rw [← hf]
    refine sieved (a := base K) (v := 1) hw hm ht
      (even_iff_two_dvd.mpr (dvd_mul_right _ _)) (by decide)
      (fun p hp => (mem_filter.mp hp).2.not_dvd_one) _ ?_
    intro i hi
    obtain ⟨hi, hpi⟩ := mem_filter.mp hi
    refine ⟨hi, ?_⟩
    intro p hp
    rw [one_mul, Nat.mod_eq_zero_of_dvd (hd p hp)]
    have ha := avoids hp hpi (by omega)
    exact ⟨ha, fun h => ha (Nat.dvd_of_mod_eq_zero h)⟩
  · intro i hi
    have hpi := (mem_filter.mp hi).2
    have hwi : W K < base K + i := by omega
    have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
    rw [mul_assoc (2:ℝ) (width K A : ℝ) (base K : ℝ), ← Nat.cast_mul]
    refine sieved (a := (base K + i) * (base K ^ 2 / 2)) (v := base K + i)
      hw hm hn0 he hpi.pos (fun p hp => avoids hp hpi hwi) _ ?_
    intro j hj
    obtain ⟨hj, hq, hr, hlt⟩ := mem_filter.mp hj
    refine ⟨hj, ?_⟩
    intro p hp
    rw [← Nat.mul_add]
    have hb : 2 * base K ≤ base K ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    have hl : W K < base K ^ 2 / 2 + j := by omega
    have hprod := Nat.le_mul_of_pos_right (base K + i) hq.pos
    refine ⟨fun hd => ((mem_filter.mp hp).2.dvd_mul.mp hd).elim
      (avoids hp hpi hwi) (avoids hp hq hl), ?_⟩
    intro h
    exact avoids hp hr (by omega) (Nat.ModEq.dvd' h)

end DBEnd
