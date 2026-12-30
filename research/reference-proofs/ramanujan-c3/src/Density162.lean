import Circle162
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

theorem freq_single (a : Lattice r) (i : Fin r) (z : Circle) :
    frequency a (fun j => if j = i then z else 1) = (z : ℂ) ^ (a i) := by
  change (∏ j, ((Circle.toUnits (if j = i then z else 1) : ℂˣ) : ℂ) ^ (a j)) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl];rfl
  · intro j _ hj
    simp [hj]

theorem frequency_inj : Function.Injective (frequency (r := r)) := by
  intro a b he
  funext i
  apply circle_sep
  intro z
  rw [← freq_single a i,← freq_single b i,he]

theorem laurent_dense {f : SatTorus r → ℂ} (hf : f ∈ laurent r)
    (h : ∀ x, dualStar x = x → f x = 0) : f = 0 := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have hi := (linearIndependent_monoidHom (Fin r → Circle) ℂ).comp frequency frequency_inj
  have hc : c = 0 := by
    apply (linearIndependent_iff.mp hi) c
    funext u
    rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]
    have e := h (unitPoint u) (unitPoint_fixed u)
    rw [Finsupp.sum,Finset.sum_apply] at e
    exact e
  simp [hc]

#print axioms laurent_dense
