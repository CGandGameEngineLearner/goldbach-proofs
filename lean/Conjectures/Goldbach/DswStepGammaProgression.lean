import Conjectures.Goldbach.DswStepGammaProgression.Finish
import Mathlib

theorem Conjectures.Goldbach.DswStepGammaProgression : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    ∀ n m d : ℕ, 2 ≤ m → m ≤ n → d < m → ∀ g ∈ M m, Squarefree g →
    ∀ a : Polynomial K, IsCoprime a g →
      |prog n d g a - mean n d g| ≤
      2 * ((m.choose d : ℝ) * (n+m-2).choose (2*m-2) +
        Real.sqrt q * (m-1).choose d * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m))) := by
  classical
  intro K _ _
  dsimp only
  intro n m d hm hn hd g hg hsq a ha
  have hg' : g ∈ GammaBezoutAux.mon m := by
    rw [GammaProg.mon_eq K]
    exact hg
  have h := GammaProg.complete_except GammaProg.Small.remaining hm hn hd hg' hsq ha
  unfold GammaProg.prog GammaProg.mean GammaProg.total GammaProg.phi GammaProg.unitsAt
    GammaProg.G GammaProg.mu GammaProg.budget at h
  rw [GammaProg.mon_eq K] at h
  exact h
