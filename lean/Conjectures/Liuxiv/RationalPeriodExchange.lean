import Conjectures.Liuxiv.PeriodIntegrationStages
import Conjectures.Liuxiv.CompactPeriodFourier
import Conjectures.Liuxiv.FunctionFieldAdeleDuality

/-!
# Exchange of two unipotent periods

Liu 2612.0205v1, proof of Theorem 6.11 on p. 145. Both periods below
are integrals on actual compact homogeneous spaces. The common group
is realized as a kernel on each side. A compatible surjective map
identifies the two kernel integrals without identifying their measures.

The outer function descends to an additive quotient. Its value at zero
is the kernel period even for unnormalized, discontinuous representatives.
The commutator convention is a b a⁻¹ b⁻¹. It identifies a coefficient
with the full period at a rational translate, retaining the original
point and the lift obtained from the opposite period.

For an adelic vector quotient the final section obtains all frequencies
from a rational pairing onto the dual. Concrete subgroup coordinates,
the rational conjugation data and the commutator identity are inputs.
-/

noncomputable section
open MeasureTheory
namespace Liuxiv.RationalPeriodExchange

open UnipotentPeriodAverage PeriodIntegrationStages CompactPeriodFourier FunctionFieldAdeleDuality

variable {B C : Type*} [Group B] [TopologicalSpace B] [AddCommGroup C] [TopologicalSpace C]

/-- Additive coordinates on the outer quotient. No regularity of the chosen
representatives is required. -/
structure Coordinates (Δ : Subgroup B) (C : Type*) [AddCommGroup C] [TopologicalSpace C] where
  proj : B → C
  quotient : Topology.IsQuotientMap proj
  mul : ∀ x y, proj (x * y) = proj x + proj y
  kernel : ∀ x, proj x = 0 ↔ x ∈ Δ
  rep : C → B
  section_spec : Function.RightInverse rep proj

section Descent

variable {Δ : Subgroup B} (p : Coordinates Δ C)

theorem Coordinates.one : p.proj 1 = 0 :=
  (p.kernel 1).mpr Δ.one_mem

theorem Coordinates.eq {x y : B} : p.proj x = p.proj y ↔ x * y⁻¹ ∈ Δ := by
  rw [← p.kernel, p.mul, ← p.one, ← mul_inv_cancel y, p.mul, add_left_inj]

theorem Coordinates.descend {f : B → ℂ} (hf : Smooth Δ f) (x : B) :
    f (p.rep (p.proj x)) = f x := by
  have h := hf.2 _ (p.eq.mp (p.section_spec (p.proj x))) x
  simpa only [inv_mul_cancel_right] using h

theorem Coordinates.lc {f : B → ℂ} (hf : Smooth Δ f) :
    IsLocallyConstant (f ∘ p.rep) := by
  have h : f ∘ p.rep ∘ p.proj = f := funext (p.descend hf)
  intro U
  rw [← p.quotient.isOpen_preimage, ← Set.preimage_comp, Function.comp_assoc, h]
  exact hf.1 U

variable [MeasurableSpace C] (ν : Measure C)

def Coordinates.mean (f : B → ℂ) : ℂ := ∫ c, f (p.rep c) ∂ν

variable [CompactSpace C] [BorelSpace C] [IsProbabilityMeasure ν]

theorem Coordinates.integrable {f : B → ℂ} (hf : Smooth Δ f) :
    Integrable (f ∘ p.rep) ν :=
  (p.lc hf).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [MeasurableAdd C] [ν.IsAddLeftInvariant]

theorem Coordinates.normalized : Normalized Δ (p.mean ν) := by
  constructor
  · intro c
    simp [mean]
  · intro f g hf hg
    exact integral_add (p.integrable ν hf) (p.integrable ν hg)
  · intro f hf a
    refine Eq.trans ?_ (integral_add_left_eq_self (μ := ν) (f ∘ p.rep) (p.proj a))
    apply integral_congr_ae
    filter_upwards with c
    have h := p.descend hf (p.rep c * a)
    rw [p.mul, p.section_spec c, add_comm] at h
    exact h.symm

end Descent

section General

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] [IsTopologicalGroup H] {Γ : Subgroup G} {q : G →* B} {σ : B → G}
  {ι : G →* H} {χ : G →* ℂ} {φ : H → ℂ}

/-- The section carries the trivial extension of the kernel character. -/
structure Setup (Γ : Subgroup G) (q : G →* B) (σ : B → G) (ι : G →* H) (χ : G →* ℂ)
    (φ : H → ℂ) : Prop where
  section_spec : Function.RightInverse σ q
  quotient : Topology.IsQuotientMap q
  exhaustion : UnipotentPeriodAverage.CompactExhaustion G
  continuous : Continuous ι
  smooth : IsLocallyConstant χ
  locally : IsLocallyConstant φ
  rational : ∀ γ ∈ Γ, χ γ = 1
  automorphic : ∀ γ ∈ Γ, ∀ z, φ (ι γ * z) = φ z
  extension : ∀ b, χ (σ b) = 1

variable [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  (κ : Measure (q.ker ⧸ Γ.subgroupOf q.ker))

abbrev kernelPeriod (Γ : Subgroup G) (q : G →* B)
    [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)] (κ : Measure (q.ker ⧸ Γ.subgroupOf q.ker))
    (ι : G →* H) (χ : G →* ℂ) (φ : H → ℂ) : H → ℂ :=
  period (Γ.subgroupOf q.ker) (ι.comp q.ker.subtype) (χ.comp q.ker.subtype) φ κ

def outer (Γ : Subgroup G) (q : G →* B) (σ : B → G) (p : Coordinates (Γ.map q) C)
    [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)] (κ : Measure (q.ker ⧸ Γ.subgroupOf q.ker))
    (ι : G →* H) (χ : G →* ℂ) (φ : H → ℂ) (z : H) : C → ℂ :=
  innerPeriod Γ q σ κ ι χ φ z ∘ p.rep

variable [T1Space B] [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [BorelSpace (q.ker ⧸ Γ.subgroupOf q.ker)] [IsProbabilityMeasure κ]
  [SMulInvariantMeasure q.ker (q.ker ⧸ Γ.subgroupOf q.ker) κ]
  (d : Setup Γ q σ ι χ φ) (p : Coordinates (Γ.map q) C)

omit [IsTopologicalGroup H] [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [T1Space B] [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [BorelSpace (q.ker ⧸ Γ.subgroupOf q.ker)] [IsProbabilityMeasure κ]
  [SMulInvariantMeasure q.ker (q.ker ⧸ Γ.subgroupOf q.ker) κ] in
include d p in
theorem outer_compact [CompactSpace (G ⧸ Γ)] : CompactSpace C := by
  obtain ⟨K,hK,h⟩ := compact_representatives Γ d.exhaustion
  have he : (p.proj ∘ q) '' (K : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    obtain ⟨γ,hγ,u,hu⟩ := h (σ (p.rep c))
    have hy := congrArg (p.proj ∘ q) hu
    simp only [Function.comp_apply, d.section_spec _, p.section_spec _, map_mul, p.mul,
      (p.kernel _).mpr (show q γ ∈ Γ.map q from ⟨γ,hγ,rfl⟩), zero_add] at hy
    exact ⟨u.val,u.property,hy.symm⟩
  exact isCompact_univ_iff.mp (he ▸ hK.image (p.quotient.continuous.comp d.quotient.continuous))

section Integration

variable [CompactSpace (G ⧸ Γ)]

include d in
theorem outer_lc (z : H) : IsLocallyConstant (outer Γ q σ p κ ι χ φ z) :=
  p.lc (inner_smooth Γ q σ d.section_spec d.quotient d.exhaustion κ ι χ φ d.continuous
    d.smooth d.locally d.rational d.automorphic d.extension z)

include d in
theorem outer_zero (z : H) :
    outer Γ q σ p κ ι χ φ z 0 = kernelPeriod Γ q κ ι χ φ z := by
  have hs := inner_smooth Γ q σ d.section_spec d.quotient d.exhaustion κ ι χ φ d.continuous
    d.smooth d.locally d.rational d.automorphic d.extension z
  rw [outer, Function.comp_apply, ← p.one, p.descend hs, inner_eq Γ q σ κ ι χ φ d.extension z,
    ← map_one q, along_map Γ q σ d.section_spec (average_normalized _ κ)
      (integrand_smooth Γ ι χ φ d.continuous d.smooth d.locally d.rational d.automorphic z)]
  apply congrArg (average (Γ.subgroupOf q.ker) κ)
  funext u
  simp only [slice, mul_one, integrand, MonoidHom.comp_apply, Subgroup.coe_subtype]

variable [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
  [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
  [MeasurableSpace C] [BorelSpace C] [MeasurableAdd C]
  (ν : Measure C) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

include d in
theorem period_integral (z : H) :
    period Γ ι χ φ μ z = ∫ c, outer Γ q σ p κ ι χ φ z c ∂ν := by
  let := outer_compact d p
  change _ = p.mean ν (innerPeriod Γ q σ κ ι χ φ z)
  rw [inner_eq Γ q σ κ ι χ φ d.extension z]
  exact normalized_stages Γ q σ d.section_spec d.quotient
    (kernel_exhaustion q d.quotient d.exhaustion) (average_normalized _ κ)
    d.exhaustion (p.normalized ν) (average_normalized _ μ)
    (integrand_smooth Γ ι χ φ d.continuous d.smooth d.locally d.rational d.automorphic z)

include d p κ ν in
theorem kernel_witness (z : H) (hne : period Γ ι χ φ μ z ≠ 0) :
    ∃ c, kernelPeriod Γ q κ ι χ φ (ι (σ (p.rep c)) * z) ≠ 0 := by
  rw [period_integral κ d p μ ν] at hne
  exact exists_ne_zero_of_integral_ne_zero hne

end Integration

variable {A : Type*} {l : A → H}

/-- Conjugation by the inverse of each rational lift on the common kernel. -/
structure RationalAction (Γ : Subgroup G) (q : G →* B) (ι : G →* H)
    (χ : G →* ℂ) (φ : H → ℂ) (l : A → H) : Prop where
  automorphic : ∀ a z, φ (l a * z) = φ z
  conjugate : ∀ a, ∃ α : q.ker →* q.ker, Continuous α ∧ Function.Surjective α ∧
    (∀ u ∈ Γ.subgroupOf q.ker, α u ∈ Γ.subgroupOf q.ker) ∧
    (∀ u, ι u.val * l a = l a * ι (α u).val) ∧ (∀ u, χ (α u).val = χ u.val)

omit [T1Space B] in
include d in
theorem kernel_left (u : q.ker) (z : H) :
    kernelPeriod Γ q κ ι χ φ (ι u.val * z) = χ u.val * kernelPeriod Γ q κ ι χ φ z :=
  period_equivariant (Γ.subgroupOf q.ker) (ι.comp q.ker.subtype) (χ.comp q.ker.subtype)
    φ κ (d.continuous.comp continuous_subtype_val) (d.smooth.comp_continuous continuous_subtype_val)
    d.locally (fun _ h => d.rational _ h) (fun _ h => d.automorphic _ h) u z

variable (e : RationalAction Γ q ι χ φ l)

include d e in
theorem kernel_rational (a : A) (z : H) :
    kernelPeriod Γ q κ ι χ φ (l a * z) = kernelPeriod Γ q κ ι χ φ z := by
  obtain ⟨α, ha, hs, hΓ, ht, hχ⟩ := e.conjugate a
  exact period_invariant (Γ.subgroupOf q.ker) (ι.comp q.ker.subtype) (χ.comp q.ker.subtype)
    φ κ (kernel_exhaustion q d.quotient d.exhaustion)
    (d.continuous.comp continuous_subtype_val) (d.smooth.comp_continuous continuous_subtype_val)
    d.locally (fun _ h => d.rational _ h) (fun _ h => d.automorphic _ h)
    (l a) α ha hs hΓ ht hχ (e.automorphic a) z

/-- The character of the commutator is the positive frequency. -/
def CommutatorPairing (q : G →* B) (ι : G →* H) (χ : G →* ℂ) (l : A → H)
    (r : C → H) (ψ : A → AddChar C ℂ) : Prop :=
  ∀ a c, ∃ u : q.ker, ι u.val = l a * r c * (l a)⁻¹ * (r c)⁻¹ ∧ χ u.val = ψ a c

section Coefficients

variable [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
  [MeasurableSpace C] [BorelSpace C] [MeasurableAdd C]
  (ν : Measure C) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
  (hι : Function.Injective ι) (ψ : A → AddChar C ℂ)
  (hc : CommutatorPairing q ι χ l (fun c => ι (σ (p.rep c))) ψ)

include d e hι hc in
/-- Fourier inversion uses the negative frequency in the integral. -/
theorem coefficient_at_rational (a : A) (z : H) :
    coeff ν (outer Γ q σ p κ ι χ φ z) (ψ a) = period Γ ι χ φ μ (l a * z) := by
  let j := ι.comp q.ker.subtype
  let r := fun c => ι (σ (p.rep c))
  have pre (u : j.range) : ∃ x : q.ker, ι x.val = u.val := MonoidHom.mem_range.mp u.property
  let η := fun u : j.range => χ (pre u).choose.val
  have he (u : j.range) (y : H) :
      kernelPeriod Γ q κ ι χ φ (u.val * y) = η u * kernelPeriod Γ q κ ι χ φ y := by
    have h := kernel_left κ d (pre u).choose y
    rw [(pre u).choose_spec] at h
    exact h
  have hm (b : A) (c : C) : ∃ u : j.range,
      u.val = l b * r c * (l b)⁻¹ * (r c)⁻¹ ∧ η u = ψ b c := by
    obtain ⟨x, hx, hx'⟩ := hc b c
    let v : j.range := ⟨ι x.val, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩
    refine ⟨v, hx, ?_⟩
    exact (congrArg χ (hι (show ι (pre v).choose.val = ι x.val from (pre v).choose_spec))).trans hx'
  have ht := coeff_eq_translated_period ν ψ j.range η l r (fun _ => 1)
    (kernelPeriod Γ q κ ι χ φ) he (kernel_rational κ d e) hm a z
  have hr (y : H) :
      periodFunction r (fun _ => 1) (kernelPeriod Γ q κ ι χ φ) y = outer Γ q σ p κ ι χ φ y := by
    funext c
    rw [periodFunction, one_mul]
    rfl
  rw [period_integral κ d p μ ν, ← hr, ← hr]
  exact ht

variable [IsTopologicalAddGroup C]
  (hψ : ∀ ω : AddChar C ℂ, IsLocallyConstant ω → ∃ a, ψ a = ω)

include d e hι hc hψ ν in
theorem rational_witness (z : H) (hne : kernelPeriod Γ q κ ι χ φ z ≠ 0) :
    ∃ a : A, period Γ ι χ φ μ (l a * z) ≠ 0 := by
  let := outer_compact d p
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero ν _ ψ (outer_lc κ d p z) hψ
    (by rw [outer_zero κ d p z]; exact hne)
  rw [coefficient_at_rational κ d p e μ ν hι ψ hc] at ha
  exact ⟨a, ha⟩

include d e hι hc hψ ν in
theorem nonvanishing_iff :
    (∃ z : H, period Γ ι χ φ μ z ≠ 0) ↔ (∃ z : H, kernelPeriod Γ q κ ι χ φ z ≠ 0) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨c, h⟩ := kernel_witness κ d p μ ν z hz
    exact ⟨ι (σ (p.rep c)) * z, h⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, h⟩ := rational_witness κ d p e μ ν hι ψ hc hψ z hz
    exact ⟨l a * z, h⟩

end Coefficients

section Transport

variable {U V : Type*} [Group U] [Group V] [TopologicalSpace U] [TopologicalSpace V]
  {Δ : Subgroup U} {Λ : Subgroup V} (f : U →* V)

theorem average_push {M : (U → ℂ) → ℂ} (hM : Normalized Δ M)
    (hc : Continuous f) (hs : Function.Surjective f) (hd : ∀ x ∈ Δ, f x ∈ Λ) :
    Normalized Λ (fun g => M (g ∘ f)) := by
  have sm {g : V → ℂ} (hg : Smooth Λ g) : Smooth Δ (g ∘ f) := by
    refine ⟨hg.1.comp_continuous hc, ?_⟩
    intro γ hγ u
    simp only [Function.comp_apply, map_mul, hg.2 _ (hd γ hγ)]
  constructor
  · exact hM.const
  · intro g j hg hj
    exact hM.add _ _ (sm hg) (sm hj)
  · intro g hg a
    obtain ⟨b,rfl⟩ := hs a
    simpa only [Function.comp_def, map_mul] using hM.shift _ (sm hg) b

end Transport

section Opposite

variable {G' B' : Type*} [Group G'] [Group B'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [TopologicalSpace B'] {Γ' : Subgroup G'} {q' : G' →* B'} {σ' : B' → G'}
  {ι' : G' →* H} {χ' : G' →* ℂ}
  [CompactSpace (q'.ker ⧸ Γ'.subgroupOf q'.ker)]
  [MeasurableSpace (q'.ker ⧸ Γ'.subgroupOf q'.ker)]
  [BorelSpace (q'.ker ⧸ Γ'.subgroupOf q'.ker)]
  (κ' : Measure (q'.ker ⧸ Γ'.subgroupOf q'.ker)) [IsProbabilityMeasure κ']
  [SMulInvariantMeasure q'.ker (q'.ker ⧸ Γ'.subgroupOf q'.ker) κ']
  (τ : q'.ker →* q.ker) (ht : Continuous τ) (hs : Function.Surjective τ)
  (hΓ : ∀ u ∈ Γ'.subgroupOf q'.ker, τ u ∈ Γ.subgroupOf q.ker)
  (hi : ∀ u : q'.ker, ι (τ u).val = ι' u.val)
  (hx : ∀ u : q'.ker, χ (τ u).val = χ' u.val)

omit [TopologicalSpace B'] in
include d ht hs hΓ hi hx in
theorem common_kernel (z : H) :
    kernelPeriod Γ' q' κ' ι' χ' φ z = kernelPeriod Γ q κ ι χ φ z := by
  let g := integrand (ι.comp q.ker.subtype) (χ.comp q.ker.subtype) φ z
  have sm : Smooth (Γ.subgroupOf q.ker) g :=
    integrand_smooth (Γ.subgroupOf q.ker) (ι.comp q.ker.subtype) (χ.comp q.ker.subtype) φ
      (d.continuous.comp continuous_subtype_val)
      (d.smooth.comp_continuous continuous_subtype_val)
      d.locally (fun _ h => d.rational _ h) (fun _ h => d.automorphic _ h) z
  have he : integrand (ι'.comp q'.ker.subtype) (χ'.comp q'.ker.subtype) φ z = g ∘ τ := by
    funext u
    simp only [g, integrand, Function.comp_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype, hi, hx]
  unfold kernelPeriod period
  rw [he]
  exact Normalized.unique _ g (kernel_exhaustion q d.quotient d.exhaustion) sm
    (average_push τ (average_normalized _ κ') ht hs hΓ) (average_normalized _ κ)

variable [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
  [IsTopologicalAddGroup C] [MeasurableSpace C] [BorelSpace C]
  (ν : Measure C) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
  (hι : Function.Injective ι) (ψ : A → AddChar C ℂ)
  (hc : CommutatorPairing q ι χ l (fun c => ι (σ (p.rep c))) ψ)
  (hψ : ∀ ω : AddChar C ℂ, IsLocallyConstant ω → ∃ a, ψ a = ω)
  [T1Space B'] [IsTopologicalGroup B'] [CompactSpace (G' ⧸ Γ')]
  [MeasurableSpace (G' ⧸ Γ')] [BorelSpace (G' ⧸ Γ')]
  [CompactSpace (B' ⧸ Γ'.map q')] [MeasurableSpace (B' ⧸ Γ'.map q')]
  [BorelSpace (B' ⧸ Γ'.map q')]
  (d' : Setup Γ' q' σ' ι' χ' φ)
  (μ' : Measure (G' ⧸ Γ')) [IsProbabilityMeasure μ'] [SMulInvariantMeasure G' (G' ⧸ Γ') μ']
  (ν' : Measure (B' ⧸ Γ'.map q')) [IsProbabilityMeasure ν']
  [SMulInvariantMeasure B' (B' ⧸ Γ'.map q') ν']

include d d' e ht hs hΓ hi hx hι hc hψ κ κ' ν ν' in
/-- The lift from the first quotient and the rational point from the opposite
side occur in the order prescribed by translation on the left. -/
theorem exchange (z : H) (hne : period Γ' ι' χ' φ μ' z ≠ 0) :
    ∃ (b : B') (a : A), kernelPeriod Γ q κ ι χ φ (ι' (σ' b) * z) ≠ 0 ∧
      period Γ ι χ φ μ (l a * (ι' (σ' b) * z)) ≠ 0 := by
  obtain ⟨b, hb⟩ := nonzero_fiber Γ' q' σ' d'.section_spec d'.quotient d'.exhaustion
    μ' κ' ν' ι' χ' φ d'.continuous d'.smooth d'.locally d'.rational d'.automorphic d'.extension z hne
  have hk : kernelPeriod Γ q κ ι χ φ (ι' (σ' b) * z) ≠ 0 := by
    rw [← common_kernel κ d κ' τ ht hs hΓ hi hx]
    exact hb
  obtain ⟨a, ha⟩ := rational_witness κ d p e μ ν hι ψ hc hψ _ hk
  exact ⟨b,a,hk,ha⟩

end Opposite

end General

section Adeles
open PrincipalAdeleDiscreteness

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F) {J : Type*}

def vectorProjection (x : J → Multiplicative (FunctionFieldAdeleRing k F)) :
    J → Classes h := fun i => QuotientAddGroup.mk (x i).toAdd

theorem vectorProjection_quotient :
    Topology.IsQuotientMap (vectorProjection h (J := J)) := by
  let m : Multiplicative (FunctionFieldAdeleRing k F) → Classes h :=
    QuotientAddGroup.mk ∘ Multiplicative.toAdd
  have ho : IsOpenMap m := QuotientAddGroup.isOpenMap_coe.comp isOpenMap_toAdd
  have hs : Function.Surjective m :=
    QuotientAddGroup.mk_surjective.comp Multiplicative.toAdd.surjective
  have hc : Continuous m := QuotientAddGroup.continuous_mk.comp continuous_toAdd
  change Topology.IsQuotientMap (Pi.map (fun _ : J => m))
  apply (IsOpenMap.piMap (fun _ : J => ho) (Filter.Eventually.of_forall fun _ => hs)).isQuotientMap
    (Continuous.piMap (fun _ : J => hc))
  intro y
  exact ⟨fun i => (hs (y i)).choose, funext fun i => (hs (y i)).choose_spec⟩

variable {Λ : Subgroup (J → Multiplicative (FunctionFieldAdeleRing k F))}
  (hΛ : ∀ x, x ∈ Λ ↔ ∀ i, (x i).toAdd ∈ principalAdeles h)

def adelicCoordinates (hΛ : ∀ x, x ∈ Λ ↔ ∀ i, (x i).toAdd ∈ principalAdeles h) :
    Coordinates Λ (J → Classes h) where
  proj := vectorProjection h
  quotient := vectorProjection_quotient h
  mul x y := funext fun i => QuotientAddGroup.mk_add (principalAdeles h) (x i).toAdd (y i).toAdd
  kernel x := by
    rw [hΛ, funext_iff]
    exact forall_congr' fun i => QuotientAddGroup.eq_zero_iff (x i).toAdd
  rep := Function.surjInv (vectorProjection_quotient h).surjective
  section_spec := Function.rightInverse_surjInv _

variable [Fintype J] [DecidableEq J] {X : Type*} [AddCommGroup X] [Module F X]
  (ξ : AddChar (FunctionFieldAdeleRing k F) ℂ) (b : X →ₗ[F] (J → F) →ₗ[F] F)
  (hp : principalTrivial h ξ)

include hΛ in
theorem value_at_rep (a : X) (c : J → Classes h) :
    pairingFrequency h ξ b hp a c =
      ξ (∑ i, diagonalEmbedding h (b a (Pi.single i 1)) *
        ((adelicCoordinates h hΛ).rep c i).toAdd) := by
  have he := pairingFrequency_mk h ξ b hp a (fun i => ((adelicCoordinates h hΛ).rep c i).toAdd)
  exact ((congrArg (pairingFrequency h ξ b hp a) ((adelicCoordinates h hΛ).section_spec c)).symm).trans he

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] [IsTopologicalGroup H] {Γ : Subgroup G}
  {q : G →* (J → Multiplicative (FunctionFieldAdeleRing k F))}
  {σ : (J → Multiplicative (FunctionFieldAdeleRing k F)) → G}
  {ι : G →* H} {χ : G →* ℂ} {φ : H → ℂ} {l : X → H}
  (hΔ : ∀ x, x ∈ Γ.map q ↔ ∀ i, (x i).toAdd ∈ principalAdeles h)
  (hc : ∀ a y, ∃ u : q.ker, ι u.val = l a * ι (σ y) * (l a)⁻¹ * (ι (σ y))⁻¹ ∧
    χ u.val = ξ (∑ i, diagonalEmbedding h (b a (Pi.single i 1)) * (y i).toAdd))

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
include hc in
theorem adelic_commutator :
    CommutatorPairing q ι χ l (fun c => ι (σ ((adelicCoordinates h hΔ).rep c)))
      (pairingFrequency h ξ b hp) := by
  intro a c
  rw [value_at_rep h hΔ ξ b hp]
  exact hc a _

variable [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)] [BorelSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [MeasurableSpace (J → Classes h)] [BorelSpace (J → Classes h)]
  (d : Setup Γ q σ ι χ φ) (e : RationalAction Γ q ι χ φ l)
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
  (κ : Measure (q.ker ⧸ Γ.subgroupOf q.ker)) [IsProbabilityMeasure κ]
  [SMulInvariantMeasure q.ker (q.ker ⧸ Γ.subgroupOf q.ker) κ]
  (ν : Measure (J → Classes h)) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
  (hι : Function.Injective ι) (hn : ξ ≠ 0) (hl : IsLocallyConstant ξ) (hb : Function.Surjective b)

include d e hp hι hΔ hc hn hl hb ν in
theorem adelic_witness (z : H) (hne : kernelPeriod Γ q κ ι χ φ z ≠ 0) :
    ∃ a : X, period Γ ι χ φ μ (l a * z) ≠ 0 := by
  let : T1Space (Multiplicative (FunctionFieldAdeleRing k F)) :=
    inferInstanceAs (T1Space (FunctionFieldAdeleRing k F))
  exact rational_witness κ d (adelicCoordinates h hΔ) e μ ν hι (pairingFrequency h ξ b hp)
    (adelic_commutator h ξ b hp hΔ hc) (pairing_exhaustive h ξ b hn hp hl hb) z hne

end Adeles

end Liuxiv.RationalPeriodExchange
end
