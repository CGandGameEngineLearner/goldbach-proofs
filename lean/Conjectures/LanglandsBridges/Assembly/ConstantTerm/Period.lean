import Conjectures.LanglandsBridges.Assembly.FunctionSpace

open MeasureTheory LiuSynthesis
namespace LiuAssembly

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inversion identifies the left quotient (Γ ∩ N) ∖ N with this space. -/
abbrev PeriodDomain (Γ N : Subgroup G) := N ⧸ Γ.subgroupOf N

local instance periodMeasurable (Γ N : Subgroup G) :
    MeasurableSpace (PeriodDomain Γ N) := borel _
local instance periodBorel (Γ N : Subgroup G) :
    BorelSpace (PeriodDomain Γ N) := ⟨rfl⟩

/-- Geometric data for one constant term. A family needs the actual unipotent
radicals as N, compactness of their arithmetic quotients and invariant measures. -/
structure Period (Γ : Subgroup G) where
  N : Subgroup G
  compact : CompactSpace (PeriodDomain Γ N)
  μ : Measure (PeriodDomain Γ N)
  prob : IsProbabilityMeasure μ
  invariant : ∀ n : N, MeasurePreserving (fun x : PeriodDomain Γ N => n • x) μ μ

variable {Γ : Subgroup G}

namespace Period
variable (d : Period Γ)

/-- Orbit on the compact quotient, with a chosen representative.
The next lemma proves representative independence on the ambient space. -/
noncomputable def integrand (f : G → ℂ) (g : G) (x : PeriodDomain Γ d.N) : ℂ :=
  f (x.out.val⁻¹ * g)

omit [IsTopologicalGroup G] in
theorem integrand_mk (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (g : G) (n : d.N) : d.integrand f g ↑n = f (n.val⁻¹ * g) := by
  obtain ⟨h,he⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf d.N) n
  have hh : h.val.val ∈ Γ := h.property
  unfold integrand
  rw [he,Subgroup.coe_mul,mul_inv_rev,mul_assoc,hf.1 _ (Γ.inv_mem hh)]

theorem integrand_continuous (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (g : G) : Continuous (d.integrand f g) := by
  apply (QuotientGroup.isQuotientMap_mk (Γ.subgroupOf d.N)).continuous_iff.mpr
  have he : d.integrand f g ∘ QuotientGroup.mk = fun n : d.N => f (n.val⁻¹ * g) :=
    funext (d.integrand_mk f hf g)
  rw [he]
  exact hf.2.continuous.comp (continuous_subtype_val.inv.mul continuous_const)

theorem integrable (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (g : G) : Integrable (d.integrand f g) d.μ := by
  let := d.compact
  let := d.prob
  exact (d.integrand_continuous f hf g).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Normalized constant term. On left-invariant locally constant functions
the preceding theorem rules out the non-integrable default value. -/
noncomputable def term (f : G → ℂ) (g : G) : ℂ := ∫ x, d.integrand f g x ∂d.μ

omit [IsTopologicalGroup G] in
theorem term_constant (c : ℂ) (g : G) : d.term (fun _ => c) g = c := by
  let := d.prob
  simp [term,integrand]

theorem term_left (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (g : G) (u : d.N) : d.term f (u.val * g) = d.term f g := by
  have he : d.integrand f (u.val * g) =
      fun x : PeriodDomain Γ d.N => d.integrand f g (u⁻¹ • x) := by
    funext x
    obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective x
    change d.integrand f (u.val * g) ↑n = d.integrand f g ↑(u⁻¹ * n)
    rw [d.integrand_mk f hf,d.integrand_mk f hf]
    simp [mul_assoc]
  have hi := d.invariant u⁻¹
  have hm := integral_map (μ := d.μ) hi.measurable.aemeasurable
    (d.integrand_continuous f hf g).aestronglyMeasurable
  rw [hi.map_eq] at hm
  unfold term
  rw [he]
  exact hm.symm

noncomputable def termMap (g : G) : locallyConstantQuotient Γ →ₗ[ℂ] ℂ where
  toFun f := d.term f.val g
  map_add' f h := integral_add (d.integrable f.val f.property g)
    (d.integrable h.val h.property g)
  map_smul' c f := integral_smul c (d.integrand f.val g)

omit [IsTopologicalGroup G] in
theorem term_right (f : G → ℂ) (g z : G) :
    d.term (fun y => f (y * z)) g = d.term f (g * z) := by
  simp only [term,integrand,mul_assoc]

omit [IsTopologicalGroup G] in
theorem term_star (f : G → ℂ) (g : G) :
    d.term (fun y => star (f y)) g = star (d.term f g) :=
  integral_conj (μ := d.μ) (f := d.integrand f g)

end Period

variable {P : Type} (D : P → Period Γ)

/-- Kernel at all translates in the full locally constant automorphic space. -/
noncomputable def periodKernel : Submodule ℂ (G → ℂ) :=
  (⨅ p : P, ⨅ g : G, LinearMap.ker ((D p).termMap g)).map
    (locallyConstantQuotient Γ).subtype

theorem mem_periodKernel (f : G → ℂ) :
    f ∈ periodKernel D ↔ f ∈ locallyConstantQuotient Γ ∧
      ∀ p g, (D p).term f g = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.property, fun p g => ?_⟩
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx p) g)
  rintro ⟨hf,ht⟩
  refine ⟨⟨f,hf⟩,?_,rfl⟩
  exact (Submodule.mem_iInf _).mpr fun p => (Submodule.mem_iInf _).mpr fun g =>
    LinearMap.mem_ker.mpr (ht p g)

theorem periodKernel_right (f : G → ℂ) (hf : f ∈ periodKernel D) (z : G) :
    (fun g => f (g * z)) ∈ periodKernel D := by
  obtain ⟨ha,ht⟩ := (mem_periodKernel D f).mp hf
  apply (mem_periodKernel D _).mpr
  refine ⟨⟨?_,ha.2.comp_continuous (continuous_id.mul continuous_const)⟩,?_⟩
  · intro γ hγ g
    simpa only [mul_assoc] using ha.1 γ hγ (g * z)
  · intro p g
    rw [Period.term_right,ht]

theorem periodKernel_star (f : G → ℂ) (hf : f ∈ periodKernel D) :
    (fun g => star (f g)) ∈ periodKernel D := by
  obtain ⟨ha,ht⟩ := (mem_periodKernel D f).mp hf
  apply (mem_periodKernel D _).mpr
  refine ⟨⟨fun γ hγ g => congrArg star (ha.1 γ hγ g),ha.2.comp star⟩,?_⟩
  intro p g
  rw [Period.term_star,ht,star_zero]

theorem constant_not_mem_periodKernel (p : P) (c : ℂ) (hc : c ≠ 0) :
    (fun _ => c) ∉ periodKernel D := by
  intro hf
  exact hc (((D p).term_constant c 1).symm.trans (((mem_periodKernel D _).mp hf).2 p 1))

end LiuAssembly

#print axioms LiuAssembly.Period.integrable
#print axioms LiuAssembly.Period.term_left
#print axioms LiuAssembly.Period.termMap
#print axioms LiuAssembly.Period.term_star
#print axioms LiuAssembly.mem_periodKernel
#print axioms LiuAssembly.periodKernel_right
#print axioms LiuAssembly.periodKernel_star
#print axioms LiuAssembly.constant_not_mem_periodKernel
