import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.PointsFin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.Points

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open Arithmetic.E

variable [CardNatAbsCondition]

def ArithmeticAllDegreesFormCondition : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], CardNatAbsCondition.normLePow d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ submoduleDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ CardNatAbsCondition.normLePow d n M) →
        Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ'

def CardMvPolynomialCondition_15 : Prop := DepZMODTheory.PrimeDepCondition_21 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    DepZMODTheory.ZMODCondition_5 p n y' (DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition
        (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (DepZMODTheory.depthInProof_3 ι κ φ n s)) (DA : ℝ),
      3 * DepZMODTheory.explicitBounds_12 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      DepZMODTheory.SubmoduleDepSubfieldCondition_2 p N y' (submoduleArithmetic κ n i ⊓ DepZMODTheory.submoduleArithmetic_2 κ n) (DepZMODTheory.subfieldInProof_20
          (κ := κ) (φ := φ) (s := s) p n
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (aevalIdentity p (fun _ : ι => n)
            (ResidueGeometry.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def CardMvPolynomialCondition_13 : Prop := DepZMODTheory.PrimeDepCondition_21 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    DepZMODTheory.ZMODCondition_5 p n y' (DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (DepZMODTheory.depthInProof_3 ι κ φ n s))
        (DA : ℝ),
      0 ≤ gg → (gg + 3 * DepZMODTheory.explicitBounds_12 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA <
          N →
      DepZMODTheory.SubmoduleDepSubfieldCondition_2 p N y' (submoduleArithmetic κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + DepZMODTheory.explicitBounds_12 k s)))
        (DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def CardMvPolynomialCondition_12 : Prop := DepZMODTheory.PrimeDepCondition_21 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ),
    DepZMODTheory.ZMODCondition_5 p n y' (DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
        (DepZMODTheory.depthInProof_3 ι κ φ n s)) (ElimCardValuationSubringCondition DA : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ submoduleDep p _ _ 1 DA → ElimCardValuationSubringCondition + DA < N →
      ∃ S : Finset (ProjectiveVarietiesCondition (fun _ : ι => n)), (∀ J ∈ S, asIdealEqP p 1 J ≤ 2 * DepZMODTheory.explicitBounds_12 k s * N ∧
          DepZMODTheory.subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p)
                (fun _ : ι => n) (DepZMODTheory.subfieldInProof_70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i' : Fin s, i' < i → DepZMODTheory.subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p)
              J C) *
            ev (ResidueGeometry.PrimeFieldClosure p)
                (fun _ : ι => n) (DepZMODTheory.subfieldInProof_70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              submoduleDep p _ _ (valuationLtOne_2 (DepZMODTheory.univFilter_5 κ i')) (2 * DepZMODTheory.explicitBounds_12 k s * N)) ∧
        DepZMODTheory.SubmoduleDepSubfieldCondition_2 p N y' (submoduleArithmetic κ n i) (DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, DepZMODTheory.subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p)
                (fun _ : ι => n) (DepZMODTheory.subfieldInProof_70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def ExplicitBoundsMaxLexCondition (x : ExplicitBoundsCarrier_5 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + DepZMODTheory.explicitBounds_16 k / k ≤ maxLex x l ∧ (maxLex x l : ℝ) ≤ τ l +
      DepZMODTheory.explicitBounds_16 k / k + 3 / CardNatAbsCondition.sz k) ∧
  (∀ i : Fin s, γ i + 2 * DepZMODTheory.explicitBounds_16 k ≤ explicitBounds_43 x i)

open Classical in
def UnivFilterCondition_6 (x : ExplicitBoundsCarrier_5 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, DepZMODTheory.explicitBounds_32 k s (i + 1) (explicitBounds_43 x i) + DepZMODTheory.explicitBounds_23 k s (i + 1) *
      DepZMODTheory.explicitBounds_16 k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * DepZMODTheory.maxInProof_20 k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * DepZMODTheory.maxInProof_20 k s (i + 1) (x.2.2.1 i f) ≤ DepZMODTheory.explicitBounds_23 k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def CardCondition_53 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      ExpVectorCondition ι κ φ n s k →
  k < CardNatAbsCondition.sz k ∧ ∀ x : ExplicitBoundsCarrier_5 ι φ s k, (pointsFin ι κ φ n s k x).ArithmeticBoundConditionCondition

def CardCondition_56 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealIdentity_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealIdentity_2 j f ∧ natIdealIdentity_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * natIdealIdentity_2 j f) →
    ∃ x : ExplicitBoundsCarrier_5 ι φ s k, ExplicitBoundsMaxLexCondition x g τ γ ∧ UnivFilterCondition_6 x (fun i f => natIdealIdentity_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardNatAbsCondition.sz k : ℝ) ≤ natIdealIdentity_2 i f)

def CardMvPolynomialCondition_25 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      ExpVectorCondition ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : ExplicitBoundsCarrier_5 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ),
    ExplicitBoundsMaxLexCondition x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p → DepZMODTheory.ZMODCondition_5 p n y'
        (DepZMODTheory.aevalMatrixDependent (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (DepZMODTheory.explicitBounds_51 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ DepZMODTheory.submoduleSubfield_20 p n k
          (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (DepZMODTheory.depthInProof_3 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2
          (DepZMODTheory.univFilter_5 κ i)) (DepZMODTheory.explicitBounds_36 k s
          (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (DepZMODTheory.iocInProof k s (i + 1) * N) →
        ∃ h : (∏ a, DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDep_5 p
            (DepZMODTheory.depthInProof_3 ι κ φ n s)
            (ResidueGeometry.PrimeFieldClosure p) N,
          (⟨_, h⟩ : submoduleDep_5 p (DepZMODTheory.depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleSubmodule_3 p
              (DepZMODTheory.depthInProof_3 ι κ φ n s) N y'
              (submodulePoints κ n x i)

def CardPrimeCondition_10 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : ExplicitBoundsCarrier_5 ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    ExplicitBoundsMaxLexCondition x g τ γ → (CardNatAbsCondition.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ DepZMODTheory.explicitBounds_23 k s (i + 1) * N → (∀ a, P a ∈ submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ i)) →
    ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (DepZMODTheory.depthInProof_3 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2
        (DepZMODTheory.univFilter_5 κ i)) (DepZMODTheory.explicitBounds_36 k s
        (i + 1) * N) →
      (∏ a, DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDep_6 p (DepZMODTheory.depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
                (fun l => (univFilterLex κ x i l : ℝ)) (DepZMODTheory.explicitBounds_32 k s
                (i + 1) (explicitBounds_43 x i) * N)

def ExplicitBoundsCondition_23 : Prop := DepZMODTheory.PrimeDepCondition_21 → CardPrimeCondition_10 →
    DepZMODTheory.MvPolynomialPrimeCondition_9 → CardMvPolynomialCondition_15 →
    CardMvPolynomialCondition_13 → CardMvPolynomialCondition_12 → CardMvPolynomialCondition_25

def PointsFinCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : ExplicitBoundsCarrier_5 ι φ s k), 1 ≤ k →
  ∀ l, (pointsFin ι κ φ n s k x).τ l ≤ 1

def CardCondition_57 : Prop := DepZMODTheory.MvPolynomialCardCondition_33 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      ExpVectorCondition ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : ExplicitBoundsCarrier_5 ι φ s k),
    (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) * (intLogHeight
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, CharZeroCondition k ((Q + 1) * CardNatAbsCondition.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        ExplicitBoundsMaxLexCondition x g τ γ →
    AdmLogSmallRulesData (pointsFin ι κ φ n s k x) Q J q (GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_4 (s := s) (k := k) n y w
        ρ pl) (GcdNatCastNatCastModEqZeroIffDvdTheory.pointsInProof_5 (s := s) (k :=
        k) n e pl)

end ExplicitBounds.AtomDepTheory_2
