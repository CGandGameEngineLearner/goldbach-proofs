import Conjectures.Liuxiv.WhittakerPeriodRestriction
import Conjectures.Liuxiv.SpecialLinearRestrictedProduct

/-!
# Integral special linear levels and nonzero Whittaker periods

Liu, 2612.0205v1, pp. 62–63, proof of Theorem 4.11, Type A.
A determinant twist trivial on the integral units almost everywhere
disappears after restriction. The period and the level are realized on
the same vector in the original representation.
-/

noncomputable section
namespace Liuxiv.SpecialLinearWhittakerDescent
open Matrix MeasureTheory RestrictedProduct RestrictedProductFixedVectors
open LocalFactorExtraction LocalFactorIsotypy LocalFactorAdmissibility
open WhittakerSphericalTransfer SimultaneousWhittakerLevel
open UnipotentPeriodAverage WhittakerPeriodRestriction SpecialLinearRestrictedProduct
open scoped RestrictedProduct

variable {ι m : Type*} [Fintype m] [DecidableEq m] {F : ι → Type*} [∀ i, Field (F i)]
    (O : ∀ i, Subring (F i))

def integralGL (m : Type*) [Fintype m] [DecidableEq m] (i : ι) :
    Subgroup (GeneralLinearGroup m (F i)) :=
  (GeneralLinearGroup.map (O i).subtype).range

def integralSL (m : Type*) [Fintype m] [DecidableEq m] (i : ι) :
    Subgroup (SpecialLinearGroup m (F i)) :=
  (SpecialLinearGroup.map (O i).subtype).range

theorem pull_integral (i : ι) :
    pull (integralGL O m) i = integralSL O m i :=
  integral_pullback (O i).subtype Subtype.val_injective

abbrev General (O : ∀ i, Subring (F i)) (m : Type*) [Fintype m] [DecidableEq m] :=
  Πʳ i, [GeneralLinearGroup m (F i), integralGL O m i]

abbrev Special (O : ∀ i, Subring (F i)) (m : Type*) [Fintype m] [DecidableEq m] :=
  Πʳ i, [SpecialLinearGroup m (F i), pull (integralGL O m) i]

variable (ξ : ∀ i, (F i)ˣ →* ℂˣ)

def byDet (m : Type*) [Fintype m] [DecidableEq m] (i : ι) :
    GeneralLinearGroup m (F i) →* ℂˣ :=
  (ξ i).comp GeneralLinearGroup.det

theorem trivial_det (i : ι) (g : GeneralLinearGroup m (F i))
    (hg : GeneralLinearGroup.det g = 1) : byDet ξ m i g = 1 := by
  rw [byDet, MonoidHom.comp_apply, hg, map_one]

theorem trivial_special (x : Special O m) (i : ι) :
    byDet ξ m i (incl (integralGL O m) x i) = 1 :=
  trivial_det ξ i _ (determinant _ x i)

theorem integral_value (i : ι) (x : GeneralLinearGroup m (O i)) :
    byDet ξ m i (GeneralLinearGroup.map (O i).subtype x) =
      ξ i (Units.map (O i).subtype (GeneralLinearGroup.det x)) := by
  rw [byDet, MonoidHom.comp_apply, GeneralLinearGroup.map_det]

theorem unramified_outside (D : Set ι) (S : Finset ι)
    (hξ : ∀ i ∈ D, i ∉ S → ∀ c : (O i)ˣ, ξ i (Units.map (O i).subtype c) = 1) :
    outside (integralGL O m) (integralGL O m) (byDet ξ m) D S := by
  intro i hi hi'
  refine ⟨le_rfl, ?_⟩
  rintro _ ⟨x,rfl⟩
  rw [MonoidHom.mem_ker, integral_value]
  exact hξ i hi hi' _

def atLevel (D : Set ι) (x : Special O m) : Prop :=
  (∀ i ∈ D, x i ∈ integralSL O m i) ∧ ∀ i ∉ D, x i = 1

theorem supported_iff (D : Set ι) (x : Special O m) :
    incl (integralGL O m) x ∈
      level (integralGL O m) (supported (integralGL O m) D) ∅ ↔ atLevel O D x := by
  rw [mem_supported]
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro i hi
      rw [← pull_integral]
      exact h i hi
    · intro i hi
      apply SpecialLinearGroup.toGL_injective
      rw [map_one]
      exact k i hi
  · rintro ⟨h,k⟩
    constructor
    · intro i hi
      have hi' := h i hi
      rw [← pull_integral] at hi'
      exact hi'
    · intro i hi
      rw [incl_apply,k i hi,map_one]

theorem single_atLevel [DecidableEq ι] (D : Set ι) (i : ι) (hi : i ∈ D)
    (a : SpecialLinearGroup m (O i)) :
    atLevel O D (mulSingleMonoidHom (pull (integralGL O m)) i
      (SpecialLinearGroup.map (O i).subtype a)) := by
  have h (j : ι) (hj : j ≠ i) : mulSingle (pull (integralGL O m)) i
      (SpecialLinearGroup.map (O i).subtype a) j = 1 := mulSingle_eq_of_ne _ _ hj
  constructor
  · intro j _
    by_cases hj : j = i
    · subst j
      exact ⟨a,(mulSingle_eq_same (pull (integralGL O m)) i _).symm⟩
    · exact (h j hj).symm ▸ (integralSL O m j).one_mem
  · exact fun j hj => h j (by rintro rfl; exact hj hi)

theorem kernel_atLevel (D : Set ι) (S : Finset ι) (x : Special O m) (hx : atLevel O D x) :
    incl (integralGL O m) x ∈ level (integralGL O m) (supported (integralGL O m) D) ∅ ⊓
      (blockChar (integralGL O m) (byDet ξ m) S).ker := by
  refine ⟨(supported_iff O D x).mpr hx, ?_⟩
  change blockChar (integralGL O m) (byDet ξ m) S (incl (integralGL O m) x) = 1
  rw [SimultaneousWhittakerLevel.block_apply]
  exact Finset.prod_eq_one fun i _ => trivial_special O ξ x i

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
    (π : Representation ℂ (General O m) V) (e : V →ₗ[ℂ] ℂ)
    (u : G →* General O m) (hu : ∀ a i, GeneralLinearGroup.det (u a i) = 1)
    (χ : G →* ℂ)

def cut : V →ₗ[ℂ] (Special O m → ℂ) :=
  form (π.comp (incl (integralGL O m))) e

theorem cut_apply (x : V) (g : Special O m) :
    cut O π e x g = form π e x (incl (integralGL O m) g) := rfl

theorem cut_ne_zero (x : V) (g : Special O m)
    (hx : form π e x (incl (integralGL O m) g) ≠ 0) : cut O π e x ≠ 0 :=
  fun h => hx (congrFun h g)

theorem cut_fixed (D : Set ι) (S : Finset ι) (y : V)
    (hy : y ∈ invariants π (level (integralGL O m)
      (supported (integralGL O m) D) ∅ ⊓ (blockChar (integralGL O m) (byDet ξ m) S).ker))
    (g x : Special O m) (hx : atLevel O D x) :
    cut O π e y (g * x) = cut O π e y g := by
  rw [cut_apply,map_mul,← right,cut_apply]
  have ha : π (incl (integralGL O m) x) y = y := hy ⟨_,kernel_atLevel O ξ D S x hx⟩
  rw [ha]

variable [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G)
    [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)]
    [BorelSpace (G ⧸ Γ)] [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ] in
theorem cut_period (x : V) (d : Special O m) :
    period Γ (factor (integralGL O m) u hu) χ (cut O π e x) μ d =
      period Γ u χ (form π e x) μ (incl (integralGL O m) d) := by
  unfold period
  congr 1
  funext b
  rw [integrand, cut_apply, map_mul, incl_factor, integrand]

variable [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalRing (F i)]
  [ho : Fact (∀ i, IsOpen (integralGL O m i : Set (GeneralLinearGroup m (F i))))]
  (h : Data π e Γ u χ)

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)]
    [BorelSpace (G ⧸ Γ)] ho in
include h in
theorem cut_locally (x : V) : IsLocallyConstant (cut O π e x) :=
  (locally π e h.action x).comp_continuous (continuous_incl (integralGL O m))

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)]
    [BorelSpace (G ⧸ Γ)] [∀ i, IsTopologicalRing (F i)] ho in
include h hu in
theorem rational_invariant (x : V) (a : G) (ha : a ∈ Γ) (g : Special O m) :
    cut O π e x (factor (integralGL O m) u hu a * g) = cut O π e x g := by
  rw [cut_apply,map_mul,incl_factor,cut_apply]
  exact automorphic π e Γ u χ h x a ha _

include h hu in
theorem cut_witness (x : V) (d : Special O m)
    (hx : line π e Γ u χ h μ (incl (integralGL O m) d)⁻¹ x ≠ 0) :
    ∃ a : G, cut O π e x (factor (integralGL O m) u hu a * d⁻¹) ≠ 0 := by
  obtain ⟨a,ha⟩ := witness π e Γ u χ h μ _ x hx
  refine ⟨a,?_⟩
  rwa [cut_apply,map_mul,incl_factor,map_inv]


variable (d : Special O m) (D : Set ι)

def Realizes (c : ℂ) (y : V) : Prop :=
  period Γ (factor (integralGL O m) u hu) χ (cut O π e y) μ d⁻¹ = c ∧
    cut O π e y ≠ 0 ∧ IsLocallyConstant (cut O π e y) ∧
    (∀ a ∈ Γ, ∀ g, cut O π e y (factor (integralGL O m) u hu a * g) = cut O π e y g) ∧
    ∀ g k : Special O m, atLevel O D k → cut O π e y (g * k) = cut O π e y g

variable [DecidableEq ι] (U : ∀ i, Subgroup (GeneralLinearGroup m (F i)))
  (ψ : ∀ i, U i →* ℂˣ)

omit [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalRing (F i)] ho
    [TopologicalSpace G] [IsTopologicalGroup G] in
include hu in
theorem determinant_matched (i : ι)
    (hm : matchesAt (integralGL O m) u χ (incl (integralGL O m) d) U ψ i)
    (a : U i) : GeneralLinearGroup.det a.val = 1 := by
  obtain ⟨b,hb,_⟩ := hm a
  have he := congrArg (fun g : General O m => GeneralLinearGroup.det (g i)) hb
  change GeneralLinearGroup.det (((incl (integralGL O m) d i)⁻¹ *
    mulSingle (integralGL O m) i a.val i) * incl (integralGL O m) d i) =
    GeneralLinearGroup.det (u b i) at he
  rw [hu, mulSingle_eq_same, map_mul, map_mul, map_inv, determinant, inv_one,
    one_mul, mul_one] at he
  exact he

variable (S : Finset ι)
    (hξ : ∀ i ∈ D, i ∉ S → ∀ c : (O i)ˣ, ξ i (Units.map (O i).subtype c) = 1)

include h hξ hu in
theorem realize_of_steps
    (hop : ∀ i ∈ D, localStep (integralGL O m) (integralGL O m) π (byDet ξ m)
      (line π e Γ u χ h μ (incl (integralGL O m) d)⁻¹) i)
    (x : V) (t : General O m) (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    ∃ y, Realizes O π e u hu χ Γ μ d D (period Γ u χ (form π e x) μ t) y := by
  let K := integralGL O m
  let a := incl K d
  let L := line π e Γ u χ h μ a⁻¹
  have hL : L (π (a * t) x) = period Γ u χ (form π e x) μ t := by
    unfold L
    rw [translate_line, inv_mul_cancel_left, line_apply]
  obtain ⟨y,hy,hv,_⟩ := kernel_fixed K K π (byDet ξ m) D L hop h.action S
    (unramified_outside O ξ D S hξ) (π (a*t) x) (hL.symm ▸ hx)
  have he := hv.trans hL
  obtain ⟨b,hb⟩ := cut_witness O π e u hu χ Γ μ h y d (he.symm ▸ hx)
  refine ⟨y,?_,fun hz => hb (congrFun hz _),cut_locally O π e u χ Γ h y,
    rational_invariant O π e u hu χ Γ h y,cut_fixed O ξ π e D S y hy⟩
  rw [cut_period, map_inv]
  exact he

variable (hm : ∀ i ∈ D, matchesAt (integralGL O m) u χ (incl (integralGL O m) d) U ψ i)

include h hξ hu hm in
theorem realize_cyclic
    (hc : ∀ i ∈ D, onCyclic Γ μ (integralGL O m) (integralGL O m) π e u χ h
      (incl (integralGL O m) d) (byDet ξ m) U ψ i)
    (x : V) (t : General O m) (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    ∃ y, Realizes O π e u hu χ Γ μ d D (period Γ u χ (form π e x) μ t) y := by
  refine realize_of_steps O ξ π e u hu χ Γ μ h d D S hξ ?_ x t hx
  intro i hi
  exact from_cyclic _ _ _ _ _ i (U i) (ψ i)
    (fun a => trivial_det ξ i a.val (determinant_matched O u hu χ d U ψ i (hm i hi) a))
    (local_character Γ μ _ π e u χ h _ U ψ i (hm i hi)) (hc i hi)

variable {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (s : ∀ i, Representation ℂ (GeneralLinearGroup m (F i)) (X i))

include h hξ hu hm in
theorem realize_factors [π.IsIrreducible]
    (hk : ∀ i, IsCompact (integralGL O m i : Set (GeneralLinearGroup m (F i))))
    (ha : admissible π) (hs : ∀ i, (s i).IsIrreducible) (hf : factors (integralGL O m) π s)
    (ht : ∀ i ∈ D, WhittakerSphericalTransfer.detects
      (characterTwist (s i) (byDet ξ m i)) (U i) (integralGL O m i) (ψ i))
    (x : V) (t : General O m) (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    ∃ y, Realizes O π e u hu χ Γ μ d D (period Γ u χ (form π e x) μ t) y := by
  refine realize_of_steps O ξ π e u hu χ Γ μ h d D S hξ ?_ x t hx
  have hK : standard (integralGL O m) (integralGL O m) := by
    exact ⟨hk,ho.out,by simp⟩
  refine from_family _ _ _ _ _ _ s U ψ hK h.action ha hs hf ?_ ht ?_
  · exact fun i hi a => trivial_det ξ i a.val
      (determinant_matched O u hu χ d U ψ i (hm i hi) a)
  · exact fun i hi => local_character Γ μ _ π e u χ h _ U ψ i (hm i hi)

end Liuxiv.SpecialLinearWhittakerDescent
end
