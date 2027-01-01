import Tail152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open scoped Classical
def cut (K : Subgroup G) (s : Finset G) (f : G → ℂ) (g : G) : ℂ :=
  if (↑g : ModCenter G) ∈ window K s then f g else 0

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cut_fixed {s : Finset G} {f : G → ℂ} (hf : ∀ g, ∀ a ∈ K, f (g*a) = f g)
    (g : G) (a : G) (ha : a ∈ K) : cut K s f (g*a) = cut K s f g := by
  have e : (↑(g*a) : ModCenter G) ∈ window K s ↔ (↑g : ModCenter G) ∈ window K s :=
    ⟨fun h => by simpa only [mul_inv_cancel_right] using window_shift (K.inv_mem ha) h,
      window_shift ha⟩
  simp only [cut,e,hf g a ha]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cut_norm (s : Finset G) (f : G → ℂ) {c : ModCenter G → ℝ}
    (hc : ∀ g : G, c ↑g = ‖f g‖) (g : G) :
    ((window K s)ᶜ.indicator c) ↑g = ‖f g - cut K s f g‖ := by
  by_cases h : (↑g : ModCenter G) ∈ window K s <;> simp [cut,h,hc]


variable [MeasurableSpace (ModCenter G)] [BorelSpace (ModCenter G)]
    [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)] [LocallyCompactSpace (ModCenter G)]
    {μ : Measure (ModCenter G)} [μ.Regular]


omit [InnerProductSpace ℂ V] in
theorem closure_of_tail (ho : IsOpen (K : Set G)) {c : ModCenter G → ℝ}
    (hc : MemLp c 2 μ) {f : V} (b : Finset G → V)
    (hn : ∀ s, ENNReal.ofReal ‖f - b s‖ = eLpNorm ((window K s)ᶜ.indicator c) 2 μ) :
    f ∈ closure (Set.range b) := by
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨s,h⟩ := tail_small ho hc (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  refine ⟨_,Set.mem_range_self s,?_⟩
  rw [dist_eq_norm]
  rw [← hn s] at h
  exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff (half_pos he).le).mp h) (half_lt_self he)

#print axioms cut_fixed
#print axioms closure_of_tail
