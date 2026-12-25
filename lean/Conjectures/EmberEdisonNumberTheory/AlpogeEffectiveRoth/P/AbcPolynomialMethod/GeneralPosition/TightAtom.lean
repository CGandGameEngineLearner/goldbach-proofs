module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.IhAtom

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

abbrev primeSubmodule := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  submoduleInProof_6 (IhCases (Pt (ZMod (p ^ n)))) → submoduleInProof_6 (IhCases (Pt (ZMod (p ^ n)))) → ℝ
abbrev matrixInProof_7 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ), BotStepLinesCases W n → ℝ → Prop

def ackMembership : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : Pt A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def univToList_2 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : Pt A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def normLePow (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : submoduleInProof_6 (IhCases (Pt ℤ))) : submoduleInProof_6 (IhCases (Pt A)) :=
  x.map (IhCases.map fun z l => (z l : A))

structure FrameElimCondition where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  hZeroGe : ℝ≥0
  signType_3 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  primrecGtUnpair_2 : ℝ

namespace FrameElimCondition
variable (c : FrameElimCondition)
def expIdentity_19 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType_3, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType_3, c.hZeroGe, c.signType_3, 0, 0, 0]
def h {V : Type} : submoduleInProof_6 (IhCases V) := .atom (.c expIdentity_19 c.θ)
def o (γ : ℝ) : submoduleInProof_6 (IhCases (Pt ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : submoduleInProof_6 (IhCases (Pt ℤ)) :=
  .submoduleInProof_45 (.atom (.t (sig v e 0) ackMembership (5 * c.θ))) ((normLePow 3 c.B).map fun z => .atom (.t (sig v e z) ackMembership (5 * c.θ)))
def d (v : Fin 3) : submoduleInProof_6 (IhCases (Pt ℤ)) :=
  .submoduleInProof_45 (.atom (.t (univToList_2 v 0) Finset.univ (3 * c.θ)))
    ((normLePow 2 c.B).map fun z => .atom (.t (univToList_2 v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : submoduleInProof_6 (IhCases (Pt ℤ)) :=
  .submoduleInProof_45 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : submoduleInProof_6 (IhCases (Pt ℤ)) :=
  .submoduleInProof_45 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure DualDualConeConditionFreeRingData (D : primeSubmodule) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zMod_182 : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  hAtomEqZero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) ackMembership (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  hAtomEqZero_2 : ∀ v z, D p c.n N (.atom (.t (univToList_2 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zModIsUnit_2 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.primrecGtUnpair_2 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end FrameElimCondition

def SignTypeCondition_3 (D : primeSubmodule) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (hZeroGe signType_3 : ℝ≥0), 1 ≤ r₀ → hZeroGe ≤ 3 / 5 → 1 / 2 ≤ signType_3 → signType_3 ≤ 3 / 5 →
    ∃ (c : FrameElimCondition) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.hZeroGe = hZeroGe ∧ c.signType_3 = signType_3 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.primrecGtUnpair_2 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((hZeroGe + signType_3) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.DualDualConeConditionFreeRingData D p N

def SubmoduleForAllDataCondition_2 (X : matrixInProof_7) (D : primeSubmodule) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (submoduleInProof_6 (IhCases V) × submoduleInProof_6 (IhCases V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.ForAllDataInProof IhCases.SubringLamCondition ∧ q.2.ForAllDataInProof IhCases.SubringLamCondition) → 0 < η →
    ∃ (s : UltrafilterTendstoAtTopRepData) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (σ : ℝ)
      (E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)) (y : V → Pt (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → IsUniformLocal (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : submoduleInProof_6 (DepTightData (Pt (ZMod (p ^ n))) n) => x.eval (prodGt_2 ζ E σ)
      let primesInProof_25 := RealValuedLattice.rel (val (s.M n)) (val (s.idealMvPowerSeries n))
      v₀ ≤ primesInProof_25 ∧ ∀ q ∈ 𝒲,
        |RealValuedLattice.rel (val ((q.1.map (IhCases.map y)).accCard (s.S n))) (val ((q.2.map (IhCases.map y)).accCard (s.S n))) -
          primesInProof_25 * D p n (s.N * σ) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))| ≤ η * primesInProof_25

def IntegralIdentityLogCondition (R : UltrafilterFilterAtTopUniformOnData) (τ : Fin 7 → ℝ≥0) (x : Pt uniformOnInProof) : Prop :=
  ∀ l, R.FilterExpCondition_2 (x l) ∧ R.logHeightLeFinrank_2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def finrankBound (i m : ℕ) (x : Pt uniformOnInProof) : Pt (ZMod m) := fun l => (x l i : ZMod m)

structure TightValInvCornerData (X : matrixInProof_7) (R : UltrafilterFilterAtTopUniformOnData) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CompleteRankLattice 𝔏]
  val : DepTightData (Pt uniformOnInProof) R.n → 𝔏
  Tight : Pt uniformOnInProof → Set 𝔏
  ixImpl : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, IntegralIdentityLogCondition R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : FamElimInrDepNilData R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTightData (Pt uniformOnInProof) R.n, IntegralIdentityLogCondition R τ x.y → x.ElimInrCondition_2 → val x ∈ Tight x.y
  hTightMembership_2 : ∀ z, IntegralIdentityLogCondition R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, IntegralIdentityLogCondition R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  valuationPrimesIdentity : ∀ y : Pt ℤ, Tight (fun l => (y l : uniformOnInProof)) = Tight 0
  finBound_2 : ∀ u g S S', (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → ixImpl u g S S' ≤ (valuationSubringInProof.fin u).depth R * g * RealValuedLattice.rel S S'
  addBound_25 : ∀ u g S S' S'', (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → ixImpl u g S S'' ≤ ixImpl u g S S' + ixImpl u g S' S''
  valuationPrimesLeAdd_2 : ∀ u g z S', (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → IntegralIdentityLogCondition R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixImpl u g (S₁ ⊔ S₂) S' ≤ ixImpl u g S₁ S' + ixImpl u g S₂ S'
  valuationPrimesLeAdd : ∀ u g z S, (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → IntegralIdentityLogCondition R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixImpl u g S (S₁ ⊓ S₂) ≤ ixImpl u g S S₁ + ixImpl u g S S₂
  con : ∀ u g z s β, (valuationSubringInProof.fin u).SubringLamCondition R → 0 < (valuationSubringInProof.fin u).depth R → 2 * (valuationSubringInProof.fin u).depth R < τ 6 → 0 ≤ g → IntegralIdentityLogCondition R τ z →
    z 6 = coeffEqSupport u → (∀ b, s b = if FamElimInrDepNilData.submatrixIdentity b = 6 then 1 else 0) → ixImpl u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f) → Pairwise (fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))) →
    IntegralIdentityLogCondition R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.submatrixIdentity, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.submatrixIdentity, γ⟩ ≤ K →
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - γ) * RealValuedLattice.rel S K ≤ ∑ f, ixImpl (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResidueGeometry.ResidueGaussianGeometry P
  ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, matrixInProof_2 R.n → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ IsUniformLocal fun ω α => E p α ω
  factorialBound : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : submoduleInProof_6 (DepTightData (Pt uniformOnInProof) R.n), x.ForAllDataInProof (fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2) →
    x'.ForAllDataInProof (fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2) →
    Tendsto (fun p : ℕ × Nat.Primes => RealValuedLattice.rel ((x.map (DepTightData.map (finrankBound p.1 _))).eval (prodGt_2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTightData.map (finrankBound p.1 _))).eval (prodGt_2 (ζ p) (E p) (σ p)))) R.filterPrimes (𝓝 (RealValuedLattice.rel (x.eval val) (x'.eval val)))

attribute [instance] TightValInvCornerData.rk

def TightCondition (X : matrixInProof_7) : Prop :=
  ∀ (R : UltrafilterFilterAtTopUniformOnData) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (TightValInvCornerData X R τ)

end ArithmeticProofFramework.PrimePowerModules
