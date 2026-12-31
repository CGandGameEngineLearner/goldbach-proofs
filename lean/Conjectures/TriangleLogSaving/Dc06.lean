import Conjectures.TriangleLogSaving.Dc06.Final
import Conjectures.TriangleLogSaving.Dc06.Conclude

theorem Conjectures.TriangleLogSaving.Dc06 : (open scoped Classical in
∀ b r : ℕ, 1 ≤ b → 1 ≤ r → ∀ M : ℕ → ℕ → ℕ,
 (∀ i < b, (∑ j ∈ Finset.range b, M i j) = r ∧ (∑ j ∈ Finset.range b, M j i) = r) →
∀ H : ℕ, 1 ≤ H → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let δ := fun N : ℕ => Real.log ((N:ℝ)/Y)/6
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ) ∧ (K:ℝ)*(δ N)^2 ≤ 1/10^10
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let d := Real.sqrt ((2:ℝ)^(K-1)*X)
 let V : ℝ := (X:ℝ)/d
 let B := (F.filter fun x => ¬x.Prime ∧ D < x/x.minFac).card
 let bin := fun p : ℕ => ⌊(b:ℝ)*(Real.log (V/p)/δ N)^2⌋₊
 0 < B ∧ ∃ (t : ℕ) (v : ℕ → ℕ → ℕ), 0 < t ∧ t ≤ (F.filter Nat.Prime).card ∧
 (1-ε)*B ≤ 2*(t:ℝ) ∧
 (∀ j < t, D < v j 0 ∧ D < v j (2*K+1) ∧
  (∀ i ≤ 2*K+1, (v j i).Prime) ∧ (∀ i ∈ Finset.Icc 1 (2*K), v j i ≤ D) ∧
  ∀ i < 2*K+1, v j i * v j (i+1) ∈ F) ∧
 Set.InjOn (fun z : ℕ × ℕ => v z.1 z.2 * v z.1 (z.2+1)) {z | z.1 < t ∧ z.2 < 2*K+1} ∧
 ∀ i < b, ∀ j < b,
  let n := ((Finset.range t).filter fun a => bin (v a 1) = i ∧ bin (v a (2*K)) = j).card
  |2*(n:ℝ)/B - (M i j:ℝ)/(b*r:ℕ)| ≤ ε/(b:ℝ)^2
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  exact Spill.conclude Spill.run
