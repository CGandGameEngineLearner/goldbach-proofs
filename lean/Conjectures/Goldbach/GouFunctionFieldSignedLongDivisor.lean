import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.TwoToSigned
import Conjectures.Goldbach.GouFunctionFieldAffineMobiusTwoPoint

theorem Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^12 ≤ q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let μ := fun f : Polynomial F =>
      if Squarefree f then (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card else 0
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ M d,
      let n := d - 1
      let K := 5 * n / 6
      |∑ j ∈ Finset.Icc (K+1) d, (j : ℝ) *
        (∑ c ∈ (M j).filter (fun c => IsCoprime c N), μ c *
          (∑ f ∈ (M n).filter (fun f => IsCoprime f N ∧ c ∣ N-f), L f))|
        ≤ C * (q : ℝ)^((23 : ℝ)*d/24)) :=
  FourTargets.two_to_signed Conjectures.Goldbach.GouFunctionFieldAffineMobiusTwoPoint
