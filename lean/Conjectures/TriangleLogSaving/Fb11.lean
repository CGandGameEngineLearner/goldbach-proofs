import Conjectures.TriangleLogSaving.Fb11.Result
import Main

theorem Conjectures.TriangleLogSaving.Fb11 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
 Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
let A := fun n => (R n).filter (hit n)
let D := fun n => (R n).filter fun q => ¬ Nat.Prime (n-q)
let κ := Real.log (4/3) / Real.log 2
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let H := ⌈(Real.log X)^10⌉₊
∀ Y : ℕ, X ≤ Y → Y+H ≤ 2*X →
 let J := (Finset.Ico Y (Y+H)).filter Even
 (∑ n ∈ J, |((D n).card:ℝ) - ((A n).card:ℝ)/κ|) < ε*H*X/(Real.log X)^2) := by
  classical
  intro win rough R hit A D κ ε he
  obtain ⟨N,hN,hg⟩ := FB11.solve LFunction_eq_zero_re ε he
  refine ⟨N,hN,?_⟩
  intro X hx H Y hY hYX J
  have hr : R = FB11.R := by
    funext n
    ext a
    unfold R FB11.R
    constructor <;> intro h
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
  have ha : A = FB11.A := by
    funext n
    ext a
    unfold A FB11.A
    rw [hr]
    constructor <;> intro h
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
  have hd : D = FB11.D := by
    funext n
    unfold D FB11.D
    rw [hr]
  rw [ha,hd]
  exact hg X hx Y hY hYX
