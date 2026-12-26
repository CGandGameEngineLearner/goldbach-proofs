import Conjectures.TriangleLogSaving.Fb08.Synthesis
import Main

theorem Conjectures.TriangleLogSaving.Fb08 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
 Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
let A := fun n => (R n).filter (hit n)
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let ok := fun (c : ℝ) (n : ℕ) =>
 let Q := (win n).filter Nat.Prime
 let G := (R n).filter fun q => Nat.Prime (n-q)
 let J := (Finset.Icc 1 n).filter fun d => d^4 ≤ n
 ∃ S ∈ Q.powerset,
   let t := fun V : Finset ℕ => Nat.dist (2*(S ∩ V).card) V.card
   let mx := fun d : ℕ => (Finset.range d).sup fun a => t (Q.filter fun q => q % d = a)
   t (R n) ≤ 1 ∧ t (A n) ≤ 1 ∧ c*scale n ≤ (t G:ℝ) ∧
    (∑ d ∈ J, (mx d:ℝ)) ≤ (n:ℝ)/(Real.log n)^5
∃ c η : ℝ, 0 < c ∧ 0 < η ∧
∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
η*E.card ≤ ((E.filter fun n => ok c n).card:ℝ)) := by
  classical
  intro win rough R hit A scale ok
  obtain ⟨c,η,hc,hη,X₀,hX₀,hgood⟩ := FB08.solve LFunction_eq_zero_re
  refine ⟨c,η,hc,hη,X₀,hX₀,?_⟩
  intro X hx E
  refine (hgood X hx).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro n hn
  obtain ⟨he,hok⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨he,?_⟩
  have hr : R n = FB08.R n := by
    ext a
    unfold R FB08.R
    constructor <;> intro h
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
  have ha : A n = FB08.A n := by
    ext a
    unfold A FB08.A
    rw [hr]
    constructor <;> intro h
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
    · have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr hm
  dsimp only [ok]
  rw [ha, hr]
  exact hok
