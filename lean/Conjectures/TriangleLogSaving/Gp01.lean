import Conjectures.TriangleLogSaving.Gp01.Result

theorem Conjectures.TriangleLogSaving.Gp01 : (open scoped Classical in
∀ a : ℝ, 0 < a →
let q := fun (n : ℕ) =>
 let L := Real.log n
 ((Finset.Icc 1 n).filter fun x =>
  n ≤ 4*x ∧ 2*x < n ∧ (n-x).Prime ∧ ¬ x.Prime ∧
  (1 - 1/L^a) * (n:ℝ) < 2 * (x.minFac:ℝ)^2).card
∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
 let S := (Finset.Ico x (2*x)).filter Even
 |(Real.log x)^((3:ℝ)+2*a) * (∑ n ∈ S, (q n:ℝ))/(x:ℝ)^2 - 3/4| < ε) := by
  intro a ha q ε he
  obtain ⟨x₀,h⟩ := Filter.eventually_atTop.1 (ConeM.result a ha ε he)
  refine ⟨x₀, fun x hx _ => ?_⟩
  have hh := h x hx
  unfold ConeM.factor ConeM.pairs at hh
  rw [Finset.card_sigma, Nat.cast_sum, div_mul_eq_mul_div] at hh
  exact hh
