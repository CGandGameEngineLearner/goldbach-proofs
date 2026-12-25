import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open MvPolynomial

abbrev ExplicitBoundsCarrier_3 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev ExplicitBoundsCarrier_4 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def inrInl_7 : ExplicitBoundsCarrier_3 ι φ s := Sum.inr (Sum.inl ())

def arithmeticAllDegreesForm_6 (j : Fin s) (f : φ) (a : Fin 4) : ExplicitBoundsCarrier_3 ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def explicitBounds_26 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def explicitBounds_49 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def explicitBounds_17 (k : ℕ) : ℕ := 1000 * k ^ 8

def explicitBounds_33 (k : ℕ) : ℕ := 4 * k

def explicitBounds_20 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(explicitBounds_26 n k : ℝ) * τ l⌉₊

def supportSup_4 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def aevalIdentity_19 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ExplicitBoundsCarrier_3 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (inrInl_7 : ExplicitBoundsCarrier_3 ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def explicitBounds_47 (n k : ℕ) : ℝ := (1 / (explicitBounds_26 n k : ℝ) + explicitBounds_49 k) / explicitBounds_33 k

def inlInr_40 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ExplicitBoundsCarrier_3 ι φ s → ℝ
  | Sum.inl l => explicitBounds_20 n k τ l * explicitBounds_47 n k
  | Sum.inr (Sum.inl _) => explicitBounds_47 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (explicitBounds_33 k : ℝ)),
      supportSup_4 (explicitBounds_20 n k τ) (u j f) * explicitBounds_47 n k,
      (1 / 4 + explicitBounds_49 k) / explicitBounds_33 k,
      (1 / (explicitBounds_26 n k : ℝ) + 2 * explicitBounds_49 k) / explicitBounds_33 k] : Fin 4 → ℝ) a

def explicitBounds_37 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / explicitBounds_33 k

def inrInl_13 (s : ℕ) (j : ℕ) (f : φ) : ExplicitBoundsCarrier_3 ι φ s :=
  if h : j < s then arithmeticAllDegreesForm_6 ⟨j, h⟩ f 0 else inrInl_7

def evalInProof_19 [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def logInProof_61 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((explicitBounds_26 n k : ℝ) * Real.log q)⌉₊

def maxInProof_20 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def inlInr_43 (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ExplicitBoundsCarrier_3 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ maxInProof_20 q z u j f,
      ((q : ℤ) ^ logInProof_61 n k q J * (q : ℤ) ^ (maxInProof_20 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ logInProof_61 n k q J * (q : ℤ) ^ (maxInProof_20 q z u j f + 1) -
        ((q : ℤ) ^ logInProof_61 n k q J * (q : ℤ) ^ (maxInProof_20 q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def inlLog (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ExplicitBoundsCarrier_3 ι φ s → ℕ
  | Sum.inl l => logInProof_61 n k q J * explicitBounds_20 n k τ l
  | Sum.inr (Sum.inl _) => logInProof_61 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![maxInProof_20 q z u j f,
      logInProof_61 n k q J * supportSup_4 (explicitBounds_20 n k τ) (u j f),
      maxInProof_20 q z u j f + 1, logInProof_61 n k q J + 1] : Fin 4 → ℕ) a

def mvPolynomialInProof_147 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : ExplicitBoundsCarrier_4 κ φ s → MvPolynomial (ExplicitBoundsCarrier_3 ι φ s) ℤ
  | Sum.inl i => aevalIdentity_19 (explicitBounds_20 n k τ) (supportSup_4 (explicitBounds_20 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![aevalIdentity_19 (explicitBounds_20 n k τ) (supportSup_4 (explicitBounds_20 n k τ) (u j f)) (u j f) -
        X (arithmeticAllDegreesForm_6 j f 0) * X (arithmeticAllDegreesForm_6 j f 1),
      X (arithmeticAllDegreesForm_6 j f 2) * X inrInl_7 + X (arithmeticAllDegreesForm_6 j f 3) * X (arithmeticAllDegreesForm_6 j f 0) - 1] :
      Fin 2 → MvPolynomial (ExplicitBoundsCarrier_3 ι φ s) ℤ) a

end

end ExplicitBounds.IntegerPointReduction
