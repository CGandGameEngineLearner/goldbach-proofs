import ResearchSupport.DeltaGln.BTransfer
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Log

/-! These four propositions have the unedited statements in the cached task records. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL

-- L-goldbach-blue-hecke-small-modulus-sign-prefixes
-- 99aaa0cc764cf1fd6d6dc4c15da0fd57668086e1ae651880ae3bbae6d8dd28ae
def TH8009 : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      let J := Finset.Icc 1 ((Nat.log 2 N)^8)
      ∃ B : ℕ → ℝ,
        (∀ h ∈ J, 0 ≤ B h) ∧
        (∀ h ∈ J, ∀ a < h, Nat.Coprime a h → ∀ y ≤ N,
          |∑ p ∈ (Finset.Icc 1 y).filter (fun p => p % h = a), w p| ≤ B h) ∧
        (∑ h ∈ J, B h) ≤ C*(N : ℝ)/(Real.log N)^4

-- L-goldbach-blue-hecke-fiber-short-displacements
-- b53c461fbd0f8e066c5e06fdb0b66b9cb8b81c5bdbc002e4bf6db7aa51300338
def TH8007 : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n
      let Q := n/L^8
      |∑ q ∈ Finset.Ioc Q (2*Q), ∑ h ∈ Finset.Icc 1 (L^5),
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => k+h*q ≤ n),
          w k * w (k+h*q) / ((F n q (k%q)).card:ℝ)|
        ≤ C * (n:ℝ) * (Q:ℝ) / (Real.log n)^5

-- L-goldbach-blue-hecke-fiber-long-displacements
-- cd9dd414830e739ae70ec686e27e223ca38f492201d240b0c71491d29273facb
def TH8008 : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n
      let Q := n/L^8
      |∑ q ∈ Finset.Ioc Q (2*Q), ∑ h ∈ Finset.Ioc (L^5) (n/q),
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => k+h*q ≤ n),
          w k * w (k+h*q) / ((F n q (k%q)).card:ℝ)|
        ≤ C * (n:ℝ) * (Q:ℝ) / (Real.log n)^4

-- L-goldbach-red-team-b-hecke-sign-fiber-variance
-- 6ac850e5230c3806fbfc258f1cae6299cc39b3abee6f1020310f8f693654dd68
def Parent : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      (∑ q ∈ Finset.Ioc Q (2*Q), ∑ r ∈ Finset.range q,
        (∑ p ∈ F n q r, w p)^2/((F n q r).card:ℝ))
          ≤ C*(n:ℝ)*(Q:ℝ)/(Real.log n)^4

end GoldbachGL
