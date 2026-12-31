import Conjectures.TriangleLogSaving.Dc09.Assembly
import Conjectures.TriangleLogSaving.Dc09.Conclude

theorem Conjectures.TriangleLogSaving.Dc09 : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∀ w : ℝ, 0 < w → ∃ z : ℝ, 0 < z ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
∀ H : ℕ, 1 ≤ H → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let δ := fun N : ℕ => Real.log ((N:ℝ)/Y)/6
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ) ∧ |(K:ℝ)*(δ N)^2-w| ≤ η
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let hit := fun t : ℕ => ∃ S T : Finset ℕ, S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card
 let tmax := (Finset.range (N+1)).sup (fun t => if hit t then t else 0)
 let Z := (tmax:ℝ)*(K:ℝ)^2*L^2/(Sg N*X)
 |Z-z| ≤ ε
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  exact Dike.conclude Dike.estimate
