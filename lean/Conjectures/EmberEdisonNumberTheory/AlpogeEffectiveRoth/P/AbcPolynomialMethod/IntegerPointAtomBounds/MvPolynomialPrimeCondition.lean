import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.Points

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeDepCondition_21 : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) (valuationLtOne_2 T) θ ≤
    submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y') (valuationLtOne_2 T') θ

def ArithmeticAllDegreesFormCondition : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Arithmetic.ConstantTuple.arithmeticConstantTuple_2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          submoduleDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic.ConstantTuple.arithmeticConstantTuple_2 d n M) →
        Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def ZMODCondition_5 (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submoduleSubfield_20 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
        Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ Arithmetic.submoduleInProof_15 p _ n k r ⊔ Arithmetic.null p _ n k r τ γ U j) * submoduleDep p
        _ _ 1 k

end

def MvPolynomialCardCondition_33 : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → Arithmetic.CharZeroCondition k Q J F →
  Arithmetic.intLogHeight (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def SubmoduleDepSubfieldCondition_2 (y : PointsImpl ι s (constantTupleConstantFamily ι n s k) → BGtPrimePrimeSetoidData ι κ φ s → ℤ)
    (w : submoduleInProof_6 (Arithmetic.IhCases (BGtPrimePrimeSetoidData ι κ φ s) (PointsImpl ι s (constantTupleConstantFamily ι n s k))))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ submoduleDep_5 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N,
      (⟨Q, h⟩ : submoduleDep_5 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N) ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p _ N y w

variable (n) in
def elimInr_68 (i : Fin s) (v : elimInr (fun _ : ι => n)) : elimInr (depthInProof_3 ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def subfieldInProof_65 (i : Fin s) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
    (depthInProof_3 ι κ φ n s) :=
  rename (elimInr_68 (κ := κ) (φ := φ) n i)

def subfieldInProof_95 : Pt p (BGtPrimePrimeSetoidData ι κ φ s) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) :=
    aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)

def subfieldInProof_70 (i : Fin s) : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) :=
  fun l => subfieldInProof_95 (κ := κ) (φ := φ) (n := n) p (.inl l) -
      subfieldInProof_95 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def CardMvPolynomialCondition_15 : Prop := PrimeDepCondition_21 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointsImpl ι s (constantTupleConstantFamily ι n s k) → BGtPrimePrimeSetoidData ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        ZMODCondition_5 p n y' (aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s))
        (DA : ℝ),
      3 * explicitBounds_12 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      SubmoduleDepSubfieldCondition_2 p N y' (submoduleArithmetic κ n i ⊓ submoduleArithmetic_2 κ n)
          (subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n)
            (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def CardMvPolynomialCondition_13 : Prop := PrimeDepCondition_21 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointsImpl ι s (constantTupleConstantFamily ι n s k) → BGtPrimePrimeSetoidData ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        ZMODCondition_5 p n y' (aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * explicitBounds_12 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      SubmoduleDepSubfieldCondition_2 p N y' (submoduleArithmetic κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + explicitBounds_12 k s)))
        (subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n
            (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def CardMvPolynomialCondition_12 : Prop := PrimeDepCondition_21 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointsImpl ι s (constantTupleConstantFamily ι n s k) → BGtPrimePrimeSetoidData ι κ φ s → ℤ),
        ZMODCondition_5 p n y' (aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n))
        (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) (ElimCardValuationSubringCondition DA : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ submoduleDep p _ _ 1 DA → ElimCardValuationSubringCondition + DA < N →
      ∃ S : Finset (ProjectiveVarietiesCondition (fun _ : ι => n)), (∀ J ∈ S, asIdealEqP p 1 J ≤ 2 * explicitBounds_12 k s * N ∧
          subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (subfieldInProof_70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i' : Fin s, i' < i → subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (subfieldInProof_70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              submoduleDep p _ _ (valuationLtOne_2 (univFilter_5 κ i')) (2 * explicitBounds_12 k s * N)) ∧
        SubmoduleDepSubfieldCondition_2 p N y' (submoduleArithmetic κ n i) (subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (subfieldInProof_70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def MvPolynomialPrimeCondition_9 : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n
      (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      submoduleDep p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 k) ∧
  ∀ B : ProjectiveVarietiesCondition (fun _ : κ => n), subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n)
          (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) ∈
    submoduleDep p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B)

end ExplicitBounds.DepZMODTheory
