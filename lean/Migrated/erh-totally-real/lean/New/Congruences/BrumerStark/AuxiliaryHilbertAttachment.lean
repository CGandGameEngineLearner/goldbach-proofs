import New.Congruences.BrumerStark.HilbertLocalizedInterpolation
import New.Congruences.BrumerStark.LocalizedHilbertAttachment

/-! # Auxiliary weights as the source of the ordinary Ribet family

Interpolate the target representation on the specified normalized T2 point. Its
ordinary filtration follows from the auxiliary flags. The stabilized cusp at
that point excludes a global stable line. The Ribet determinant reads the resulting
representation at the same ideal coefficients and ordinary U-readings. -/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
local notation "K" => PadicAlgCl p
local notation "Cl" => RayIdealClass F n hn

/-- Compact interpolation data and local flags at the auxiliary weights for the given target coefficients. -/
structure AuxiliaryHilbertPoint (η : Cl →* K) (a : Ideal (𝓞 F) → K)
    (k : ℕ) (bad : Finset (FinPlace F)) where
  Coeff : Type
  Aux : Type
  [ring : CommRing Coeff]
  [topology : TopologicalSpace Coeff]
  [compact : CompactSpace Coeff]
  point : Option Aux → Coeff →+* K
  continuous_point : ∀ i, Continuous (point i)
  separates : Function.Injective fun x : Coeff ↦ fun i : Aux ↦ point (some i) x
  rho : Aux → Gal(Ω/F) →* GL (Fin 2) K
  continuous_rho : ∀ i, Continuous (rho i)
  conjugation : Gal(Ω/F)
  square_one : conjugation * conjugation = 1
  odd : ∀ i, (rho i conjugation).val.det = -1
  traceCoeff : FinPlace F → Coeff
  detCoeff : FinPlace F → Coeff
  good : ∀ i v, v ∉ bad → ∀ A : ClosurePlace, IsPlaceOver A v →
    (∀ g ∈ inertiaGroup Gal(Ω/F) A, rho i g = 1) ∧ ∀ g : Gal(Ω/F), IsFrob A v.q g →
      (rho i g).val.charpoly = X ^ 2 - C (point (some i) (traceCoeff v)) * X +
        C (point (some i) (detCoeff v))
  eigen : ∀ v, point none (traceCoeff v) = a v.asIdeal
  constant : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
    point none (detCoeff v) = rayWeight η v.asIdeal * (v.q : K) ^ (k-1)
  ordinary : ∀ v : FinPlace F, p ∣ v.q → ∀ A : ClosurePlace, IsPlaceOver A v → ∀ i : Aux,
    ∃ (δ : decompGroup Gal(Ω/F) A →* Kˣ) (M : GL (Fin 2) K),
      Continuous δ ∧ (∀ g, g.val ∈ inertiaGroup Gal(Ω/F) A → δ g = 1) ∧
      (∀ g, IsFrob A v.q g.val → (δ g : K) = point (some i) (traceCoeff v)) ∧
      ∀ g : decompGroup Gal(Ω/F) A, (M⁻¹ * rho i g.val * M).val 1 0 = 0 ∧
        (M⁻¹ * rho i g.val * M).val 1 1 = δ g

attribute [instance] AuxiliaryHilbertPoint.ring AuxiliaryHilbertPoint.topology AuxiliaryHilbertPoint.compact

/-- Attachment for the normalized points with the indicated character and residual
system, at one fixed level, comparison and parallel weight. -/
def LocalizedAttachmentFor (ι : K →+* ℂ) (k : ℕ) (η χ : Cl →* K) : Prop :=
  ∀ {a : Ideal (𝓞 F) → K}, localizedPoint ι p k η χ a →
    ∀ bad : Finset (FinPlace F), CoversHilbertLevel n p bad →
      OrdinaryHilbertAttachment F p k bad (hilbertRayAvatar η) (fun v ↦ a v.asIdeal)

variable (F p) in
/-- Attachment at one parallel weight, on each actual localized point of that weight. -/
def LocalizedAttachmentAtWeight (k : ℕ) : Prop :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {ι : K →+* ℂ} {η χ : RayIdealClass F n hn →* K}
    {a : Ideal (𝓞 F) → K}, localizedPoint ι p k η χ a →
    ∀ bad : Finset (FinPlace F), CoversHilbertLevel n p bad →
      OrdinaryHilbertAttachment F p k bad (hilbertRayAvatar η) (fun v ↦ a v.asIdeal)

variable (F p) in
/-- The odd parallel weights used by the cofinal Ribet determinant above a stage bound. -/
def LocalizedAttachmentAbove (bound : ℕ) : Prop :=
  ∀ {k}, bound < k → 2 < k → Odd k → LocalizedAttachmentAtWeight F p k

variable (F p) in
/-- Global and local attachment at each normalized T2 point used by the Ribet class. -/
def LocalizedAttachmentInput : Prop :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ}, 2 < k → ∀ {ι : K →+* ℂ}
    {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K}, localizedPoint ι p k η χ a →
    ∀ bad : Finset (FinPlace F), CoversHilbertLevel n p bad →
      OrdinaryHilbertAttachment F p k bad (hilbertRayAvatar η) (fun v ↦ a v.asIdeal)

/-- Restrict an all-weight source to those above a chosen bound. -/
theorem LocalizedAttachmentInput.above (source : LocalizedAttachmentInput F p) (bound : ℕ) :
    LocalizedAttachmentAbove F p bound := by
  intro k _ hk _ n hn ι η χ a point
  exact source hk point

variable (F p) in
/-- Auxiliary representations and flags interpolating the normalized T2 point. -/
def StabilizedAuxiliaryInput : Prop :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ}, 2 < k → ∀ {ι : K →+* ℂ}
    {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K}, localizedPoint ι p k η χ a →
    ∀ bad : Finset (FinPlace F), CoversHilbertLevel n p bad →
      Nonempty (AuxiliaryHilbertPoint (F := F) (p := p) (n := n) (hn := hn) η a k bad)

/-- The earlier compact family also supplies the pointwise attachment. -/
theorem LocalizedAttachmentInput.of_global (G : StabilizedGlobalInput F p)
    (ord : StabilizedOrdinaryInput F p G) (irr : StabilizedIrreducibilityInput F p G) :
    LocalizedAttachmentInput F p := by
  intro n hn k hk ι η χ a h bad hb
  have hl := ord hk h bad hb
  exact ⟨(G hk h bad hb).rho none, ((G hk h bad hb).ordinary h hl (irr hk h bad hb hl)).1⟩

/-- At the specified point, interpolate the good Frobenius polynomials, specialize
the ordinary flags, and use the stabilized cusp to prove irreducibility. -/
theorem StabilizedAuxiliaryInput.attachment (aux : StabilizedAuxiliaryInput F p) :
    LocalizedAttachmentInput F p := by
  intro n hn k hk ι η χ a h bad hb
  obtain ⟨S⟩ := aux hk h bad hb
  have result := exists_ordinary_representation_of_localized_cuspidal_family
    (F := F) (p := p) (R := S.Coeff) (ι := S.Aux) (n := n) (hn := hn) (show 1 < k by omega)
    (fun i ↦ S.point (some i)) (fun i ↦ S.continuous_point (some i)) S.separates (S.point none)
    (S.continuous_point none) S.rho S.continuous_rho S.conjugation S.square_one S.odd bad
    S.traceCoeff S.detCoeff S.good h S.eigen S.constant S.ordinary
  exact ⟨result.choose, result.choose_spec.1⟩

end ERH.DKRibet
