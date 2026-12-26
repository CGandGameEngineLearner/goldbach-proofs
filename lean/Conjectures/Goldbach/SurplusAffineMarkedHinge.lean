import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

theorem Conjectures.Goldbach.SurplusAffineMarkedHinge : (by
  classical
  exact
    ∀ (n : ℕ) (V : ℝ) (s : Finset ℕ) (h : ℕ → ℝ), 0 < n → 0 < V →
      (∀ r ∈ s, r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) →
      let A : ℝ → ℕ → ℝ := fun W m => ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (W/(d:ℝ))) 0
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * max (Real.log (V/(d:ℝ))) 0) =
      A V n - ∑ r ∈ s, h r * A (V/r) (n/r)) := by
  intro n V s h hn hV hs
  dsimp only
  have h1 : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * max (Real.log (V / (d : ℝ))) 0) =
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max (Real.log (V / (d : ℝ))) 0) +
      ∑ d ∈ n.divisors, ∑ r ∈ s.filter (fun r => r ∣ d),
        h r * ((ArithmeticFunction.moebius d : ℝ) * max (Real.log (V / (d : ℝ))) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_add, add_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have h2 : (∑ d ∈ n.divisors, ∑ r ∈ s.filter (fun r => r ∣ d),
      h r * ((ArithmeticFunction.moebius d : ℝ) * max (Real.log (V / (d : ℝ))) 0)) =
      ∑ r ∈ s, h r * ∑ d ∈ n.divisors.filter (fun d => r ∣ d),
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (V / (d : ℝ))) 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  have h3 : ∀ r ∈ s, (∑ d ∈ n.divisors.filter (fun d => r ∣ d),
      (ArithmeticFunction.moebius d : ℝ) * max (Real.log (V / (d : ℝ))) 0) =
      -(∑ k ∈ (n / r).divisors,
        (ArithmeticFunction.moebius k : ℝ) * max (Real.log (V / (r : ℝ) / (k : ℝ))) 0) := by
    intro r hr
    obtain ⟨hrp, hrn, hr2⟩ := hs r hr
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun d _ => d / r) (fun k _ => r * k) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, _⟩, ⟨k, rfl⟩⟩ := hd
      refine ⟨?_, (Nat.div_pos (Nat.le_of_dvd hn hrn) hrp.pos).ne'⟩
      rw [Nat.mul_div_cancel_left _ hrp.pos]
      obtain ⟨c, hc⟩ := hdn
      exact ⟨c, by rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hrp.pos]⟩
    · intro k hk
      simp only [Finset.mem_filter, Nat.mem_divisors] at hk ⊢
      refine ⟨⟨?_, hn.ne'⟩, dvd_mul_right r k⟩
      rw [← Nat.mul_div_cancel' hrn]
      exact mul_dvd_mul_left r hk.1
    · intro d hd
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    · intro k _
      exact Nat.mul_div_cancel_left k hrp.pos
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdr : r * (d / r) = d := Nat.mul_div_cancel' hd.2
      have hndvd : ¬ r ∣ d / r := by
        intro h1
        apply hr2
        have h2 : r ^ 2 ∣ d := by
          rw [sq, ← hdr]
          exact mul_dvd_mul_left r h1
        exact dvd_trans h2 hd.1.1
      have hcop : r.Coprime (d / r) := hrp.coprime_iff_not_dvd.mpr hndvd
      have hmu : ArithmeticFunction.moebius d = -ArithmeticFunction.moebius (d / r) := by
        conv_lhs => rw [← hdr]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hrp]
        ring
      have hcast : (d : ℝ) = (r : ℝ) * ((d / r : ℕ) : ℝ) := by exact_mod_cast hdr.symm
      rw [hmu, Int.cast_neg, hcast, div_mul_eq_div_div]
      ring
  rw [h1, h2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [h3 r hr]
  ring
