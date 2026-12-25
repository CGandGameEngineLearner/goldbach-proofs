import Conjectures.Collatz.BasinAnchor.Absorb

open Finset
noncomputable section
namespace AnchorFusion

lemma height_after (a : ℕ) (x : St) : ev a height x ≤ height x + a := by
  have h := ev_height_le a x
  have h' : cost a (layer 0) x ≤ a := by
    have v (y : St) : layer 0 y ≤ 1 := by
      rw [layer]
      split
      · exact (live_bounds _).2
      · norm_num
    have q := cost_mono (g := fun _ => 1) v a x
    simpa only [cost,ev_const,sum_const,card_range,nsmul_eq_mul,mul_one] using q
  exact h.trans (by gcongr)

lemma after_prefix {C : ℝ} (hC : 0 < C)
    (h : ∀ n x, tail n x * Real.sqrt n ≤ C * (1 + height x + size x))
    (a n : ℕ) (x : St) :
    tail (a+n) x * Real.sqrt n ≤ C * (101 + height x + a + rho^a * size x) := by
  have e := ev_mono (f := fun y => Real.sqrt n * tail n y)
    (g := fun y => C * (1 + height y + size y))
    (fun y => by rw [mul_comm]; exact h n y) a x
  rw [ev_scale,ev_scale,ev_plus,ev_plus,ev_const] at e
  have t : tail (a+n) x = ev a (tail n) x := ev_add _ _ _ _
  rw [t,mul_comm]
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [height_after a x,size_after a x]

set_option maxRecDepth 8192 in
lemma contraction (m : ℕ) : rho^(300*m) * (8:ℝ)^m ≤ 1 := by
  rw [pow_mul,← mul_pow]
  refine pow_le_one₀ (by have := rho_pos; positivity) ?_
  have h : rho^100 * 2 ≤ 1 := by norm_num [rho]
  have p := pow_le_one₀ (by have := rho_pos; positivity : 0 ≤ rho^100 * 2) h (n := 3)
  rw [show (300:ℕ) = 100*3 from rfl,pow_mul]
  simpa only [mul_pow,show (2:ℝ)^3 = 8 by norm_num] using p

/-- A initial segment of m bits may be selected adversarially. Allow a fresh
interval of proportional length to remove an exponential displacement. -/
theorem prefix_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, ∀ x, height x ≤ m → size x ≤ (8:ℝ)^m →
      tail n x * Real.sqrt (↑(m+n : ℕ)) ≤ C * ((m:ℝ)+1) := by
  obtain ⟨A,hA,h⟩ := scalar_bound
  refine ⟨25 + 606*A,by positivity,fun m n x hk hs => ?_⟩
  by_cases small : n ≤ 600*m
  · have e : (n:ℝ) ≤ 600*m := by exact_mod_cast small
    have sh : Real.sqrt (↑(m+n : ℕ)) ≤ 25 * ((m:ℝ)+1) := by
      rw [Real.sqrt_le_iff]
      push_cast
      constructor
      · positivity
      · nlinarith [sq_nonneg (m:ℝ)]
    calc
      _ ≤ 1 * Real.sqrt (↑(m+n : ℕ)) :=
        mul_le_mul_of_nonneg_right (tail_bounds _ _).2 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact sh.trans (by gcongr; linarith)
  · let j := n - 300*m
    have hn : n = 300*m + j := by unfold j; omega
    have e : (↑(m+n : ℕ):ℝ) ≤ 4 * (j:ℝ) := by
      exact_mod_cast (show m+n ≤ 4*j by omega)
    have sh : Real.sqrt (↑(m+n : ℕ)) ≤ 2 * Real.sqrt j := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [mul_pow,Real.sq_sqrt (by positivity)]
        linarith only [e]
    have t := after_prefix hA h (300*m) j x
    rw [← hn] at t
    have c := (mul_le_mul_of_nonneg_left hs (pow_nonneg rho_pos.le (300*m))).trans
      (contraction m)
    have u : 101 + height x + (↑(300*m : ℕ):ℝ) + rho^(300*m) * size x ≤
        303 * ((m:ℝ)+1) := by
      push_cast
      linarith
    have p := t.trans (mul_le_mul_of_nonneg_left u hA.le)
    have hh := mul_le_mul_of_nonneg_left sh (tail_bounds n x).1
    linarith only [p,hh,Nat.cast_nonneg (α := ℝ) m]

end AnchorFusion
end
