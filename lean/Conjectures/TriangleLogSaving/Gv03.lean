import Conjectures.TriangleLogSaving.Gv03.Conclude
import Conjectures.TriangleLogSaving.Gv03.Law
import Conjectures.TriangleLogSaving.Gv03.Moment

theorem Conjectures.TriangleLogSaving.Gv03 : (open scoped Classical in
∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
let cnt := fun (S : Finset ℕ) (r : ℕ) => (S.filter fun x => x % (2*m)=r).card
let H := B.filter fun x => cnt U (x % (2*m)) = j+1
let P := (Finset.Icc (2 : ℕ) n).filter fun (p : ℕ) => p.Prime ∧ Real.log p ≤ Real.sqrt L
let μ := (I.card : ℝ) / (m:ℝ) * ∏ p ∈ P, (1-1/(p:ℝ))
|(H.card:ℝ) - (B.card:ℝ) * Real.exp (-μ) * μ^j / (j.factorial:ℝ)| ≤ ε*B.card) := by
  exact CellP.conclude (CellP.law CellP.moment CellP.seen_pos)
