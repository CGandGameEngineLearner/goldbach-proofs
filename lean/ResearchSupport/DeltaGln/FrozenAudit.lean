import ResearchSupport.DeltaGln.GParent

set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Frozen

def refTH8009 : Prop := by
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

theorem sameTH8009 : TH8009 = refTH8009 := rfl
theorem fromInputTH8009 (h : AnalyticInput) : refTH8009 := (four_tasks h).1

def refTH8007 : Prop := by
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

theorem sameTH8007 : TH8007 = refTH8007 := rfl
theorem fromInputTH8007 (h : AnalyticInput) : refTH8007 := (four_tasks h).2.1

def refTH8008 : Prop := by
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

theorem sameTH8008 : TH8008 = refTH8008 := rfl
theorem fromInputTH8008 (h : AnalyticInput) : refTH8008 := (four_tasks h).2.2.1

def refParent : Prop := by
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

theorem sameParent : Parent = refParent := rfl
theorem fromInputParent (h : AnalyticInput) : refParent := (four_tasks h).2.2.2

end GoldbachGL.Frozen
