import Conjectures.TwinPrimes.FqsawinActaMobiusProgression
import Conjectures.TwinPrimes.OddmarkPelletFibers
-- SPDX-License-Identifier: Apache-2.0

/- The Pellet identity is an equality of the centered sums up to a sign.
   The progression estimate is valid throughout the stated range. -/

theorem Conjectures.TwinPrimes.OddmarkDiscriminantRange : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let D := fun Y : Polynomial F =>
        if Y.discr = 0 then (0 : ℝ) else if IsSquare Y.discr then 1 else -1
      ∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let fiber := ∑ X : Fin (N-m) → F, D ((a %ₘ g) + g * mkM _ X)
        let bulk := ∑ Y : Fin N → F, if IsCoprime (mkM _ Y) g then D (mkM _ Y) else 0
        let C1 : ℝ := ((N + m - 2).choose (2 * m - 2) : ℝ)
        let C2 : ℝ := ((N + m - 2).choose (2 * m - 3) : ℝ)
        C1 + C2 * Real.sqrt q < q ^ (((N - m : ℕ) : ℝ) / 2) →
        |fiber - bulk / phi| ≤ 2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) := by
  classical
  intro F _ _ ho
  dsimp only
  intro n m g a hm hn hg hs he ha _
  have h := Conjectures.TwinPrimes.FqsawinActaMobiusProgression
    F ho n m g a hm hn hg hs he ha
  have e := Conjectures.TwinPrimes.OddmarkPelletFibers F ho n m g a hm hn hg hs he ha
  dsimp only at h e
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
  exact h
