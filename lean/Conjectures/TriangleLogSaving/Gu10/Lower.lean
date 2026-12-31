import Mathlib

namespace SOpt

private theorem posSum (r z a b c h : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 1/4 ≤ r)
    (hs : a * (1/10) = (b+c)*h)
    (ht : b*(r-1/10)*r*(1-z*r) = c*(9/10)*(z-1))
    (he : (r-1/10)*(1-z*r)^2 = h) (hf : (9/10)*(z-1)^2 = h)
    (u v : ℝ) :
    0 ≤ a*(0-1/10)*(u+v*0)^2 + b*(r-1/10)*(u+v*r)^2 + c*(1-1/10)*(u+v*1)^2 := by
  have hp : 0 ≤ r-1/10 := by linarith
  have hh : 0 ≤ (b*(r-1/10)*r^2 + c*(9/10))*(v+z*u)^2 := by positivity
  convert hh using 1
  linear_combination -u^2 * hs + 2*u*(v+z*u)*ht + b*u^2*he + c*u^2*hf

theorem lower (bal : Bool) (r z : ℝ) (hr : 1/4 ≤ r) (hu : r ≤ 1/2)
    (hb : bal = true → r = 3/8) (hz : 1 < z) (ht : z*r < 1)
    (he : (r-1/10)*(1-z*r)^2 = (9/10)*(z-1)^2) :
let feasible := fun (balanced : Bool) (g : ℝ) =>
  ∃ (k : ℕ) (p t : Fin k → ℝ),
   (∀ i, 0 ≤ p i ∧ (t i = 0 ∨ (1/4 ≤ t i ∧ t i ≤ 1/2) ∨ t i = 1)) ∧
   (∑ i, p i) = 1 ∧ (∑ i, if t i = 0 then p i else 0) = g ∧
   (balanced = true → 0 ≤ ∑ i, if 1/4 ≤ t i ∧ t i ≤ 1/2 then
       p i * t i * (8*t i - 3) else 0) ∧
   (∀ u v : ℝ, 0 ≤ ∑ i, p i * (t i - 1/10) * (u + v*t i)^2)
let h := (9/10:ℝ)*(z-1)^2
feasible bal (h/(h+1/10)) := by
  intro feasible h
  let x := (9/10:ℝ)*(z-1)
  let y := (r-1/10)*r*(1-z*r)
  have hx : 0 < x := mul_pos (by norm_num) (by linarith)
  have hy : 0 < y := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hh : 0 ≤ h := by unfold h; positivity
  let a := h/(h+1/10)
  let d := (1/10:ℝ)/(h+1/10)/(x+y)
  let b := d*x
  let c := d*y
  have ha : 0 ≤ a := by unfold a; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hbb : 0 ≤ b := mul_nonneg hd hx.le
  have hcc : 0 ≤ c := mul_nonneg hd hy.le
  have hbc : b+c = (1/10:ℝ)/(h+1/10) := by
    unfold b c
    rw [← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  have hn : r ≠ 0 := by linarith
  refine ⟨3, ![a,b,c], ![0,r,1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨ha, Or.inl rfl⟩
    · exact ⟨hbb, Or.inr (Or.inl ⟨hr,hu⟩)⟩
    · exact ⟨hcc, Or.inr (Or.inr rfl)⟩
  · rw [Fin.sum_univ_three]
    change a+b+c = 1
    rw [add_assoc, hbc]
    unfold a
    rw [← add_div, div_self (by positivity)]
  · simp [Fin.sum_univ_three, hn, a]
  · intro H
    norm_num [Fin.sum_univ_three, hb H]
  · intro u v
    rw [Fin.sum_univ_three]
    apply posSum r z a b c h hbb hcc hr _ _ he rfl u v
    · rw [hbc]
      unfold a
      ring
    · unfold b c x y
      ring

end SOpt
