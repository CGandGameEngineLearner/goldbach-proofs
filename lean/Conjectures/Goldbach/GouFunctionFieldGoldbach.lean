import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouFunctionFieldSawinVonMangoldtFiveSixths
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialPublishedLiteral

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach
section
theorem Conjectures.Goldbach.GouFunctionFieldGoldbach :
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^200 < q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ M d,
      |(∑ f ∈ M (d-1), L f * L (N-f)) - (q:ℝ)^(d-1) * S N| ≤ C * (q:ℝ)^((23:ℝ)*d/24) := by
  exact AstraSOfficialFineShort.target_of_published_literal Conjectures.Goldbach.GouFunctionFieldSawinVonMangoldtFiveSixths

end
