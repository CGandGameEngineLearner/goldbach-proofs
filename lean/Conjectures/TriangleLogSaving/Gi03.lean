import Mathlib
import Main
import Conjectures.TriangleLogSaving.Gi03.Conclude

theorem Conjectures.TriangleLogSaving.Gi03 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
let h := ⌈(Real.log x)^10⌉₊
∀ y : ℕ, x ≤ y → y+h ≤ 2*x →
let bad := ((Finset.Ico y (y+h)).filter Even).filter fun n : ℕ =>
 let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4
 let E := A.filter fun a => a.1^5 ≤ n^2
 let U := A.filter fun a => n^2 < a.1^5
 let D := E.filter fun a => ¬ a.2.Prime
 ((E.card:ℝ)*(Real.log n)^2 < c*n ∨ 6*E.card < 5*U.card ∨ 8*E.card < 25*D.card)
(bad.card:ℝ) ≤ ε*h) := by
  classical
  obtain ⟨c,hc,hs⟩ := GIB.solve LFunction_eq_zero_re
  refine ⟨c,hc,fun ε hε => ?_⟩
  obtain ⟨x₀,hx⟩ := Filter.eventually_atTop.1 (hs ε hε)
  refine ⟨x₀,?_⟩
  intro x hX _ h y hy hxy bad
  have he : bad = (FB11.J x y).filter (GIB.failed c) := by
    ext n
    simp only [bad, Finset.mem_filter, GIB.failed, ← GIB.comp_eq, ← GIB.early_eq, ← GIB.late_eq,
      GIB.onRows, FB11.J, FB11.H, h]
  rw [he]
  exact hx x hX y ⟨hy,hxy⟩
