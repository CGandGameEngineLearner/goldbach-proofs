import Lead161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

theorem isolate_top {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (s : Finset I) (b : I → V) (m : I → ℝ) (v : V)
    (hm : ∀ i, 0 < m i) (hv : ∃ i ∈ s, b i = v) (hb : ∀ i ∈ s, b i = v ∨ b i ∈ S) :
    ∃ (c : ℂ) (f : V), c ≠ 0 ∧ f ∈ S ∧
      c • v + f = ∑ i ∈ s, (m i : ℂ) • b i := by
  let u := s.filter (fun i => b i = v)
  let t := s.filter (fun i => ¬ b i = v)
  have hp : 0 < ∑ i ∈ u, m i := Finset.sum_pos (fun i _ => hm i)
    (by obtain ⟨i,hi,e⟩ := hv;exact ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩)
  refine ⟨((∑ i ∈ u, m i : ℝ) : ℂ),∑ i ∈ t, (m i : ℂ) • b i,
    Complex.ofReal_ne_zero.mpr hp.ne',?_,?_⟩
  · apply S.sum_mem
    intro i hi
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hi
    exact S.smul_mem _ ((hb i h).resolve_left e)
  · rw [Complex.ofReal_sum,Finset.sum_smul,← Finset.sum_filter_add_sum_filter_not
      (s := s) (fun i => b i = v) (fun i => (m i : ℂ) • b i)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

#print axioms isolate_top
