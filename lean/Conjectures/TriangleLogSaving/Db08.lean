import Conjectures.TriangleLogSaving.Db08.Assemble

theorem Conjectures.TriangleLogSaving.Db08 : (open scoped Classical in
let σ := fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
∀ A : ℕ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 1 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
∀ N D : ℕ, 1024 ≤ N → Even N → Y ≤ N → (N:ℝ) ≤ Y*(1+1/L^A) →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let B := (F.filter fun x => ¬x.Prime ∧ D < x/x.minFac).card
(2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
 (B:ℝ) ≤ C*σ N*Y/L^(2*A+3) ∧
 (0 < B → ∃ p : ℕ, p.Prime ∧ 2^K < p ∧ 2^K*p^2 < N) ∧
 ∀ S T : Finset ℕ, S ⊆ F → T ⊆ F → same S T → 2*Nat.dist (G S) (G T) ≤ B) := by
  intro σ A _
  obtain ⟨k, hk⟩ := DBEnd.full A
  refine ⟨9*3073*(4*1536^2+1), by positivity, k, ?_⟩
  intro K hK _ Y L N D hn he hy hu X I R F G same B hD
  obtain ⟨hb,hp⟩ := hk K hK N D hn he hy hu hD.1 hD.2.1
  exact ⟨hb,hp,DBEnd.inc hD.1 ((Nat.le_mul_of_pos_left _ (pow_pos (by decide) (K-1))).trans hD.2.1)⟩
