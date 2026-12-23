import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Assembly

theorem Conjectures.TriangleLogSaving.Fb10 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
 Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
let A := fun n => (R n).filter (hit n)
let D := fun n => (R n).filter fun q => ¬ Nat.Prime (n-q)
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
∃ c δ C : ℝ, 0 < c ∧ 0 < δ ∧ 0 < C ∧
∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
let bad := E.filter fun n =>
 ((R n).card:ℝ) < c*scale n ∨ (R n).card < 4*(A n).card ∨
 30*(A n).card + (R n).card < 10*(D n).card
(bad.card:ℝ) ≤ C*(X:ℝ)^(1-δ)) := by
  obtain ⟨c, δ, C, hc, hδ, hC, X₀, hX₀, h⟩ := Fb10.fb10_assembly
  refine ⟨c, δ, C, hc, hδ, hC, X₀, hX₀, fun X hX => ?_⟩
  have hX' := h X hX
  have hwin : ∀ n, (Finset.range n).filter (fun q => n < 2 * q ∧ 4 * q ≤ 3 * n) = Fb10.win n := fun _ => by
    unfold Fb10.win; congr 1
  have hR : ∀ n, ((Finset.range n).filter (fun q => n < 2 * q ∧ 4 * q ≤ 3 * n)).filter
      (fun q => Nat.Prime q ∧ ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ n - q) = Fb10.Rset n := fun n => by
    unfold Fb10.Rset Fb10.win Fb10.rough
    ext q; simp only [Finset.mem_filter]
  have hA : ∀ n, (Fb10.Rset n).filter (fun q => ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2 ∧ p ∣ n - q) =
      Fb10.Aset n := fun n => by
    unfold Fb10.Aset Fb10.hit
    ext q; simp only [Finset.mem_filter]
  have hD : ∀ n, (Fb10.Rset n).filter (fun q => ¬ Nat.Prime (n - q)) = Fb10.Dset n := fun n => by
    unfold Fb10.Dset
    ext q; simp only [Finset.mem_filter]
  dsimp only at hX' ⊢
  have hbad_eq : ((Finset.Ico X (2 * X)).filter Even).filter
      (fun n =>
        (((Fb10.Rset n).card : ℝ) < c * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ∨
          (Fb10.Rset n).card < 4 * (Fb10.Aset n).card ∨
          30 * (Fb10.Aset n).card + (Fb10.Rset n).card < 10 * (Fb10.Dset n).card)) =
      ((Finset.Ico X (2 * X)).filter Even).filter
      (fun n =>
        ((Fb10.Rset n).card : ℝ) < c * Fb10.scale n ∨
          (Fb10.Rset n).card < 4 * (Fb10.Aset n).card ∨
          30 * (Fb10.Aset n).card + (Fb10.Rset n).card < 10 * (Fb10.Dset n).card) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Fb10.scale]
  simpa only [hR, hA, hD, hbad_eq] using hX'
