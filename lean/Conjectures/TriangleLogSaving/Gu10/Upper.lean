import Mathlib
namespace SOpt

theorem ub (bal : Bool) (z l : ℝ) (hl : 0 ≤ l) (hm : bal ≠ true → l = 0)
    (h : ∀ t : ℝ, 1/4 ≤ t → t ≤ 1/2 →
      (t-1/10)*(1-z*t)^2 + l*t*(8*t-3) ≤ (9/10)*(z-1)^2) :
    let feasible := fun (balanced : Bool) (g : ℝ) =>
      ∃ (k : ℕ) (p t : Fin k → ℝ),
       (∀ i, 0 ≤ p i ∧ (t i = 0 ∨ (1/4 ≤ t i ∧ t i ≤ 1/2) ∨ t i = 1)) ∧
       (∑ i, p i) = 1 ∧ (∑ i, if t i = 0 then p i else 0) = g ∧
       (balanced = true → 0 ≤ ∑ i, if 1/4 ≤ t i ∧ t i ≤ 1/2 then
           p i * t i * (8*t i - 3) else 0) ∧
       (∀ u v : ℝ, 0 ≤ ∑ i, p i * (t i - 1/10) * (u + v*t i)^2)
    let b := (9/10:ℝ)*(z-1)^2
    ∀ g : ℝ, feasible bal g → g ≤ b/(b+1/10) := by
  intro feasible b g hg
  obtain ⟨k,p,t,ht,hp,he,hb,hs⟩ := hg
  let w (i : Fin k) := if 1/4 ≤ t i ∧ t i ≤ 1/2 then p i * t i * (8*t i - 3) else 0
  have hw : 0 ≤ l * ∑ i, w i := by
    by_cases hh : bal = true
    · exact mul_nonneg hl (hb hh)
    rw [hm hh, zero_mul]
  have hi : ∀ i, p i * (t i - 1/10) * (1 + -z*t i)^2 + l*w i ≤
      b*p i - (b+1/10)*(if t i = 0 then p i else 0) := by
    intro i
    unfold w b
    obtain ⟨hpi,hi⟩ := ht i
    rcases hi with hi | ⟨h1,h2⟩ | hi
    · rw [hi]; norm_num; linarith
    · rw [ite_eq_left ⟨h1,h2⟩, ite_eq_right (show t i ≠ 0 by linarith)]
      linarith [mul_le_mul_of_nonneg_right (h _ h1 h2) hpi]
    · rw [hi]; norm_num; linarith
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum,hp,he] at hs'
  have pb : 0 < b + 1/10 := by unfold b; positivity
  exact (le_div_iff₀ pb).mpr (by linarith [hs 1 (-z)])

theorem plain (t : ℝ) (_ : 1/4 ≤ t) (h : t ≤ 1/2) :
    (t-1/10)*(1-40/31*t)^2 + 0*t*(8*t-3) ≤ (9/10)*(40/31-1)^2 := by
  linarith [mul_nonneg (sq_nonneg (40*t - 13)) (sub_nonneg.mpr (show t ≤ 1 by linarith))]

end SOpt
