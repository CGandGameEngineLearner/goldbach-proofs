import Conjectures.LanglandsBridges.Assembly.Core.Orbit
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Support
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Boundary

open MeasureTheory TopologicalSpace LiuSynthesis
namespace LiuAssembly
noncomputable section

attribute [local instance] periodMeasurable periodBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Γ : Subgroup G}

/-- Group-theoretic inputs for the constant term. The covering compact
subgroup and the probability measure are not part of the data. -/
structure RadicalData (Γ : Subgroup G) where
  N : Subgroup G
  localCompact : WeaklyLocallyCompactSpace N
  countableBase : SecondCountableTopology N
  compact : CompactSpace (PeriodDomain Γ N)
  elliptic : CompactlyElliptic N

namespace RadicalData
variable (d : RadicalData Γ)

attribute [local instance] localCompact countableBase compact

def cover : Subgroup d.N := (compactCover (Γ.subgroupOf d.N) d.elliptic).choose

instance compactCoverGroup : CompactSpace d.cover :=
  isCompact_iff_compactSpace.mp (compactCover (Γ.subgroupOf d.N) d.elliptic).choose_spec.1

def period : Period Γ where
  N := d.N
  compact := d.compact
  μ := orbitProb (Γ.subgroupOf d.N) d.cover
  prob := orbitProb_one _ _
  invariant := orbitProb_invariant _ d.cover d.elliptic
    (compactCover (Γ.subgroupOf d.N) d.elliptic).choose_spec.2

/-- A finite average on the compact covering subgroup, with the
stabilizer allowed to depend on f and g. -/
theorem mean (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) (g : G) :
    ∃ (S : Subgroup d.cover) (_ : IsOpen (S : Set d.cover)) (_ : Fintype (d.cover ⧸ S)),
      (∀ s ∈ S, ∀ k : d.cover, f ((k * s).val.val⁻¹ * g) = f (k.val.val⁻¹ * g)) ∧
      (Fintype.card (d.cover ⧸ S) : ℂ) * d.period.term f g =
        ∑ x : d.cover ⧸ S, f (x.out.val.val⁻¹ * g) := by
  have h (k : d.cover) :
      d.period.integrand f g (QuotientGroup.mk (s := Γ.subgroupOf d.N) k.val) = f (k.val.val⁻¹ * g) :=
    d.period.integrand_mk f hf g k.val
  have hl : IsLocallyConstant (fun k : d.cover => d.period.integrand f g (QuotientGroup.mk (s := Γ.subgroupOf d.N) k.val)) := by
    simp only [h]
    exact hf.2.comp_continuous
      ((continuous_subtype_val.comp continuous_subtype_val).inv.mul continuous_const)
  have e := orbitProb_mean (Γ.subgroupOf d.N) d.cover _ (d.period.integrand_continuous f hf g) hl
  simp only [h] at e
  exact e

/-- The finite test is exact, not an approximation at a chosen tolerance. -/
theorem test (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) (g : G) :
    ∃ (S : Subgroup d.cover) (_ : IsOpen (S : Set d.cover)) (_ : Fintype (d.cover ⧸ S)),
      d.period.term f g = 0 ↔ (∑ x : d.cover ⧸ S, f (x.out.val.val⁻¹ * g)) = 0 := by
  obtain ⟨S,ho,hfin,_,h⟩ := d.mean f hf g
  refine ⟨S,ho,hfin,?_⟩
  rw [← h,mul_eq_zero]
  simp [Fintype.card_ne_zero]

/-- Pull the level back by conjugation. A change of integration variable
is needed here: f is right M-invariant, not left M-invariant. -/
def atLevel (M : Subgroup G) (g : G) : Subgroup d.cover :=
  M.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (d.N.subtype.comp d.cover.subtype))

variable (M : Subgroup G) (ho : IsOpen (M : Set G))

include ho in
theorem atLevel_open (g : G) : IsOpen (d.atLevel M g : Set d.cover) := by
  have hc : Continuous (fun k : d.cover => g⁻¹ * k.val.val * (g⁻¹)⁻¹) :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const
  exact ho.preimage hc

@[instance_reducible] def indexType (g : G) (h : IsOpen (M : Set G)) :
    Fintype (d.cover ⧸ d.atLevel M g) := by
  have := (d.atLevel M g).quotient_finite_of_isOpen (d.atLevel_open M h g)
  exact Fintype.ofFinite _

def average (h : IsOpen (M : Set G)) (f : G → ℂ) (g : G) : ℂ :=
  let := d.indexType M g h
  (∑ x : d.cover ⧸ d.atLevel M g, f (x.out.val.val * g)) /
    (Fintype.card (d.cover ⧸ d.atLevel M g) : ℂ)

include ho in
theorem average_eq (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (hM : ∀ m ∈ M, ∀ g, f (g * m) = f g) :
    d.average M ho f = d.period.term f := by
  funext g
  let := d.indexType M g ho
  have h (k : d.cover) :
      d.period.integrand f g (QuotientGroup.mk (s := Γ.subgroupOf d.N) k.val) =
      f (k.val.val⁻¹ * g) := d.period.integrand_mk f hf g k.val
  have hs : ∀ s ∈ d.atLevel M g, ∀ k : d.cover,
      d.period.integrand f g (QuotientGroup.mk (s := Γ.subgroupOf d.N) (s * k).val) =
      d.period.integrand f g (QuotientGroup.mk (s := Γ.subgroupOf d.N) k.val) := by
    intro s hsg k
    have hin : g⁻¹ * s.val.val⁻¹ * (g⁻¹)⁻¹ ∈ M := (d.atLevel M g).inv_mem hsg
    rw [h,h]
    simp only [Subgroup.coe_mul,mul_inv_rev]
    simpa only [inv_inv,mul_assoc,mul_inv_cancel_left] using hM _ hin (k.val.val⁻¹ * g)
  have e := orbitProb_level (Γ.subgroupOf d.N) d.cover (d.atLevel M g)
    _ (d.period.integrand_continuous f hf g) hs
  simp only [h] at e
  simp only [Subgroup.coe_inv,inv_inv] at e
  unfold average
  apply (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)).mpr
  rw [mul_comm]
  exact e.symm

def finiteBoundary (h : IsOpen (M : Set G)) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {y | ∃ f ∈ locallyConstantQuotient Γ,
    (∀ k ∈ M, ∀ g, f (g * k) = f g) ∧ y = d.average M h f}

include ho in
theorem finiteBoundary_eq : d.finiteBoundary M ho = levelBoundary d.period M := by
  unfold finiteBoundary levelBoundary
  congr 1
  ext y
  constructor
  · rintro ⟨f,hf,hM,rfl⟩
    exact ⟨f,hf,hM,d.average_eq M ho f hf hM⟩
  · rintro ⟨f,hf,hM,rfl⟩
    exact ⟨f,hf,hM,(d.average_eq M ho f hf hM).symm⟩

end RadicalData
end
end LiuAssembly

#print axioms LiuAssembly.RadicalData.period
#print axioms LiuAssembly.RadicalData.mean
#print axioms LiuAssembly.RadicalData.test

#print axioms LiuAssembly.RadicalData.average_eq
#print axioms LiuAssembly.RadicalData.finiteBoundary_eq
