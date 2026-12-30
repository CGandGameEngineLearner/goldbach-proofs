import Conjectures.Liuxiv.UnipotentPeriodAverage

/-!
# Integration in stages for unipotent periods

Liu 2612.0205v1, proofs of Theorems 6.10 and 6.11, pp. 141 and 145.
First integrate over the kernel modulo its rational points. Right invariance
eliminates the choice of lift, while conjugation by rational elements gives
invariance on the left by the image of the rational subgroup. The lifts need
neither be continuous nor form a group homomorphism.
-/

noncomputable section
open MeasureTheory
namespace Liuxiv.PeriodIntegrationStages
open UnipotentPeriodAverage

variable {G B : Type*} [Group G] [Group B] (Γ : Subgroup G) (q : G →* B)

def slice (f : G → ℂ) (x : G) (u : q.ker) : ℂ := f (u.val * x)

def fiber (I : (q.ker → ℂ) → ℂ) (f : G → ℂ) (x : G) : ℂ := I (slice q f x)

def along (σ : B → G) (I : (q.ker → ℂ) → ℂ) (f : G → ℂ) (b : B) : ℂ :=
  fiber q I f (σ b)

def iterated (σ : B → G) (I : (q.ker → ℂ) → ℂ) (J : (B → ℂ) → ℂ) (f : G → ℂ) : ℂ :=
  J (along q σ I f)

theorem conjugation_lattice (γ : G) (hγ : γ ∈ Γ) (u : q.ker)
    (hu : u ∈ Γ.subgroupOf q.ker) :
    MulAut.conjNormal γ⁻¹ u ∈ Γ.subgroupOf q.ker := by
  rw [Subgroup.mem_subgroupOf, MulAut.conjNormal_apply, inv_inv]
  exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hu) hγ

variable [TopologicalSpace G] [IsTopologicalGroup G]
  {I : (q.ker → ℂ) → ℂ} {f : G → ℂ}

theorem slice_smooth (hf : Smooth Γ f) (x : G) :
    Smooth (Γ.subgroupOf q.ker) (slice q f x) := by
  refine ⟨hf.1.comp_continuous (continuous_subtype_val.mul continuous_const),?_⟩
  intro γ hγ u
  change f ((γ.val * u.val) * x) = f (u.val * x)
  rw [mul_assoc, hf.2 γ.val hγ]

theorem fiber_eq_of_map_eq (hI : Normalized (Γ.subgroupOf q.ker) I)
    (hf : Smooth Γ f) {x y : G} (he : q x = q y) :
    fiber q I f x = fiber q I f y := by
  let a : q.ker := ⟨x*y⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  have h : slice q f x = fun u => slice q f y (u*a) := by
    funext u
    change f (u.val*x) = f (u.val*(x*y⁻¹)*y)
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [fiber, fiber, h]
  exact hI.shift _ (slice_smooth Γ q hf y) a

theorem along_map (σ : B → G) (hs : Function.RightInverse σ q)
    (hI : Normalized (Γ.subgroupOf q.ker) I) (hf : Smooth Γ f) (x : G) :
    along q σ I f (q x) = fiber q I f x :=
  fiber_eq_of_map_eq Γ q hI hf (hs (q x))

theorem section_independent (σ τ : B → G) (hs : Function.RightInverse σ q)
    (ht : Function.RightInverse τ q) (hI : Normalized (Γ.subgroupOf q.ker) I)
    (hf : Smooth Γ f) : along q σ I f = along q τ I f :=
  funext fun b => fiber_eq_of_map_eq Γ q hI hf ((hs b).trans (ht b).symm)

theorem along_shift (σ : B → G) (hs : Function.RightInverse σ q)
    (hI : Normalized (Γ.subgroupOf q.ker) I) (hf : Smooth Γ f) (a : G) :
    along q σ I (fun x => f (x*a)) = fun b => along q σ I f (b * q a) := by
  funext b
  have he : b * q a = q (σ b * a) := by rw [map_mul, hs b]
  rw [he, along_map Γ q σ hs hI hf]
  apply congrArg I
  funext u
  simp only [slice, mul_assoc]

theorem fiber_lc [CompactSpace (G ⧸ Γ)] (I : (q.ker → ℂ) → ℂ) (hf : Smooth Γ f) :
    IsLocallyConstant (fiber q I f) :=
  (translates_lc Γ hf).comp (fun g => I (fun u => g u.val))

variable [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]

theorem fiber_left (hK : UnipotentPeriodAverage.CompactExhaustion q.ker)
    (hI : Normalized (Γ.subgroupOf q.ker) I) (hf : Smooth Γ f)
    (γ : G) (hγ : γ ∈ Γ) (x : G) :
    fiber q I f (γ * x) = fiber q I f x := by
  let e : MulAut q.ker := MulAut.conjNormal γ⁻¹
  have he : Continuous e := by
    apply Continuous.subtype_mk
    change Continuous (fun u : q.ker => γ⁻¹ * u.val * (γ⁻¹)⁻¹)
    fun_prop
  have h : slice q f (γ*x) = slice q f x ∘ e := by
    funext u
    simp only [Function.comp_apply, slice, e, MulAut.conjNormal_apply, inv_inv]
    rw [mul_assoc, mul_assoc, hf.2 _ (Γ.inv_mem hγ)]
  rw [fiber, fiber, h]
  exact Normalized.reindex _ _ e.toMonoidHom hK hI (slice_smooth Γ q hf x) he
    (conjugation_lattice Γ q γ hγ) e.surjective


variable [TopologicalSpace B] [CompactSpace (G ⧸ Γ)]
  (σ : B → G) (hs : Function.RightInverse σ q)
  (hq : Topology.IsQuotientMap q)
  (hK : UnipotentPeriodAverage.CompactExhaustion q.ker)
  (hI : Normalized (Γ.subgroupOf q.ker) I)

include hs hq hK hI in
theorem along_smooth (hf : Smooth Γ f) : Smooth (Γ.map q) (along q σ I f) := by
  constructor
  · have h : along q σ I f ∘ q = fiber q I f := funext (along_map Γ q σ hs hI hf)
    intro U
    rw [← hq.isOpen_preimage, ← Set.preimage_comp, h]
    exact fiber_lc Γ q I hf U
  · intro b hb y
    obtain ⟨γ,hγ,rfl⟩ := Subgroup.mem_map.mp hb
    rw [show q γ * y = q (γ * σ y) by rw [map_mul, hs y],
      along_map Γ q σ hs hI hf, fiber_left Γ q hK hI hf γ hγ]
    rfl

include hs hq hK hI in
theorem iterated_normalized {J : (B → ℂ) → ℂ} (hJ : Normalized (Γ.map q) J) :
    Normalized Γ (iterated q σ I J) := by
  constructor
  · intro c
    have h : along q σ I (fun _ => c) = fun _ => c := funext fun _ => hI.const c
    rw [iterated, h, hJ.const]
  · intro f g hf hg
    have h : along q σ I (fun x => f x + g x) =
        fun b => along q σ I f b + along q σ I g b := by
      funext b
      exact hI.add _ _ (slice_smooth Γ q hf (σ b)) (slice_smooth Γ q hg (σ b))
    unfold iterated
    rw [h, hJ.add _ _ (along_smooth Γ q σ hs hq hK hI hf)
                       (along_smooth Γ q σ hs hq hK hI hg)]
  · intro f hf a
    unfold iterated
    rw [along_shift Γ q σ hs hI hf]
    exact hJ.shift _ (along_smooth Γ q σ hs hq hK hI hf) _

include hs hq hK hI in
theorem normalized_stages (hG : UnipotentPeriodAverage.CompactExhaustion G)
    {J : (B → ℂ) → ℂ} {M : (G → ℂ) → ℂ} (hJ : Normalized (Γ.map q) J)
    (hM : Normalized Γ M) (hf : Smooth Γ f) :
    M f = J (along q σ I f) :=
  Normalized.unique Γ f hG hf hM (iterated_normalized Γ q σ hs hq hK hI hJ)


omit [IsTopologicalGroup G] in
theorem closed_subgroup_exhaustion (U : Subgroup G) (hu : IsClosed (U : Set G))
    (hG : UnipotentPeriodAverage.CompactExhaustion G) :
    UnipotentPeriodAverage.CompactExhaustion U := by
  intro C hc
  obtain ⟨K,ho,hc',hle⟩ := hG _ (hc.image (continuous_subtype_val : Continuous ((↑) : U → G)))
  exact ⟨K.subgroupOf U, ho.preimage continuous_subtype_val,
    hu.isClosedEmbedding_subtypeVal.isCompact_preimage hc',
    fun x hx => hle (Set.mem_image_of_mem _ hx)⟩

variable [T1Space B] (hG : UnipotentPeriodAverage.CompactExhaustion G)

omit [IsTopologicalGroup G] [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [CompactSpace (G ⧸ Γ)] in
include hq hG in
theorem kernel_exhaustion : UnipotentPeriodAverage.CompactExhaustion q.ker :=
  closed_subgroup_exhaustion _ (isClosed_singleton.preimage hq.continuous) hG

variable [IsTopologicalGroup B] [CompactSpace (B ⧸ Γ.map q)]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)] [BorelSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [MeasurableSpace (B ⧸ Γ.map q)] [BorelSpace (B ⧸ Γ.map q)]
  (μ : Measure (G ⧸ Γ)) (κ : Measure (q.ker ⧸ Γ.subgroupOf q.ker))
  (ν : Measure (B ⧸ Γ.map q))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
  [SMulInvariantMeasure G (G ⧸ Γ) μ]
  [SMulInvariantMeasure q.ker (q.ker ⧸ Γ.subgroupOf q.ker) κ]
  [SMulInvariantMeasure B (B ⧸ Γ.map q) ν]

include hs hq hG in
theorem average_stages (hf : Smooth Γ f) :
    average Γ μ f =
      average (Γ.map q) ν (along q σ (average (Γ.subgroupOf q.ker) κ) f) :=
  normalized_stages Γ q σ hs hq (kernel_exhaustion q hq hG)
    (average_normalized _ κ) hG (average_normalized _ ν) (average_normalized _ μ) hf


section Periods

variable {H : Type*} [Group H] (ι : G →* H) (χ : G →* ℂ) (φ : H → ℂ)

def innerPeriod (z : H) (b : B) : ℂ :=
  period (Γ.subgroupOf q.ker) (ι.comp q.ker.subtype) (χ.comp q.ker.subtype)
    φ κ (ι (σ b) * z)

omit [TopologicalSpace G] [TopologicalSpace B]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [MeasurableSpace (B ⧸ Γ.map q)] [BorelSpace (B ⧸ Γ.map q)]
  [IsTopologicalGroup G] [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [CompactSpace (G ⧸ Γ)] [T1Space B] [IsTopologicalGroup B]
  [CompactSpace (B ⧸ Γ.map q)] [BorelSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [IsProbabilityMeasure κ] [SMulInvariantMeasure q.ker (q.ker ⧸ Γ.subgroupOf q.ker) κ] in
theorem inner_eq (hσ : ∀ b, χ (σ b) = 1) (z : H) :
    innerPeriod Γ q σ κ ι χ φ z =
      along q σ (average (Γ.subgroupOf q.ker) κ) (integrand ι χ φ z) := by
  funext b
  apply congrArg (average (Γ.subgroupOf q.ker) κ)
  funext u
  simp only [integrand, MonoidHom.comp_apply, Subgroup.coe_subtype, slice,
    map_mul, hσ, mul_one, mul_assoc]

variable [TopologicalSpace H] [IsTopologicalGroup H]
  (hi : Continuous ι) (hc : IsLocallyConstant χ) (hf : IsLocallyConstant φ)
  (hχ : ∀ γ ∈ Γ, χ γ = 1) (hr : ∀ γ ∈ Γ, ∀ z, φ (ι γ * z) = φ z)
  (hσ : ∀ b, χ (σ b) = 1)

omit [IsTopologicalGroup B] [CompactSpace (B ⧸ Γ.map q)]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [MeasurableSpace (B ⧸ Γ.map q)] [BorelSpace (B ⧸ Γ.map q)] in
include hs hq hG hi hc hf hχ hr hσ in
theorem inner_smooth (z : H) : Smooth (Γ.map q) (innerPeriod Γ q σ κ ι χ φ z) := by
  rw [inner_eq Γ q σ κ ι χ φ hσ z]
  exact along_smooth Γ q σ hs hq (kernel_exhaustion q hq hG) (average_normalized _ κ)
    (integrand_smooth Γ ι χ φ hi hc hf hχ hr z)

include hs hq hG hi hc hf hχ hr hσ in
theorem period_stages (z : H) :
    period Γ ι χ φ μ z = average (Γ.map q) ν (innerPeriod Γ q σ κ ι χ φ z) := by
  rw [inner_eq Γ q σ κ ι χ φ hσ z]
  exact average_stages Γ q σ hs hq hG μ κ ν (integrand_smooth Γ ι χ φ hi hc hf hχ hr z)

include hs hq hG hi hc hf hχ hr hσ ν in
theorem nonzero_fiber (z : H) (hne : period Γ ι χ φ μ z ≠ 0) :
    ∃ b : B, innerPeriod Γ q σ κ ι χ φ z b ≠ 0 := by
  by_contra! h
  apply hne
  rw [period_stages Γ q σ hs hq hG μ κ ν ι χ φ hi hc hf hχ hr hσ z,
    show innerPeriod Γ q σ κ ι χ φ z = fun _ => 0 from funext h]
  exact (average_normalized _ ν).const 0

end Periods

end Liuxiv.PeriodIntegrationStages
end
