module

public import EHP.RootWeightDecomposition
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section

open Finset Set

namespace EHP

/-- In the plane, a centered positive combination contains a centered
combination with at most three atoms in its support. -/
private theorem exists_small_centered_weights {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ i, 0≤w i) (hw₀ : ∃ i, 0<w i)
    (hc : ∑ i, w i • ξ i=0) :
    ∃ (k : ℕ) (f : Fin k → Fin m) (v : Fin k → ℝ), 0<k ∧ k≤3 ∧
      (∀ i, 0<w (f i)) ∧ (∀ i, 0<v i) ∧ ∑ i, v i=1 ∧ ∑ i, v i • ξ (f i)=0 := by
  classical
  let s := Finset.univ.filter (fun i => 0<w i)
  have hmem (i : Fin m) : i∈s ↔ 0<w i := by simp [s]
  obtain ⟨j,hj⟩ := hw₀
  have hmass : 0<∑ i∈s, w i := hj.trans_le (Finset.single_le_sum
    (fun i (_ : i∈s) => hw i) ((hmem j).mpr hj))
  have hcenter : ∑ i∈s, w i • ξ i=0 := by
    rw [←hc]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have h := not_lt.mp (mt (hmem i).mpr hi)
    simp [le_antisymm h (hw i)]
  let pts := ξ '' (s : Set (Fin m))
  have hh := Finset.centerMass_mem_convexHull (s:=pts) s (fun i _ => hw i) hmass
    (fun i hi => ⟨i,hi,rfl⟩)
  rw [Finset.centerMass,hcenter,smul_zero] at hh
  obtain ⟨ι,inst,z,a,hz,ha,ha₀,ha₁,hbal⟩ := eq_pos_convex_span_of_mem_convexHull hh
  let : Fintype ι := inst
  have hdim := (Submodule.finrank_le (vectorSpan ℝ (Set.range z))).trans_eq Complex.finrank_real_complex
  have hcard := ha.card_le_finrank_succ.trans (Nat.succ_le_succ hdim)
  have hpos : 0<Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at ha₁
  have hrep (i : ι) : ∃ j, j∈s ∧ ξ j=z i := hz (Set.mem_range_self i)
  choose g hg hgz using hrep
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => g (e i),fun i => a (e i),hpos,hcard,
    fun i => (hmem _).mp (hg _),fun i => ha₀ _,(e.sum_comp a).trans ha₁,?_⟩
  simp_rw [hgz]
  exact (e.sum_comp (fun i => a i • z i)).trans hbal

/-- The indices may repeat. Splitting one weight lets us use the same
three-label inequality on a segment and in the interior of a triangle. -/
theorem exists_centered_three_labels {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ i, 0≤w i) (hw₀ : ∃ i, 0<w i)
    (hc : ∑ i, w i • ξ i=0) :
    ∃ (f : Fin 3 → Fin m) (v : Fin 3 → ℝ), (∀ i, 0<w (f i)) ∧
      (∀ i, 0<v i) ∧ ∑ i, v i=1 ∧ ∑ i, v i • ξ (f i)=0 := by
  obtain ⟨k,f,v,hk,k₃,hf,hv,hm,hb⟩ := exists_small_centered_weights ξ w hw hw₀ hc
  have hk' : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hk' with rfl|rfl|rfl
  · refine ⟨fun _ => f 0, fun _ => v 0/3,fun _ => hf 0,
      fun _ => div_pos (hv 0) (by norm_num),?_,?_⟩
    · rw [Fin.sum_univ_three]
      linarith [show v 0=1 by simpa [Fin.sum_univ_one] using hm]
    · simp only [Fin.sum_univ_three,←add_smul]
      convert (show v 0 • ξ (f 0)=0 by simpa [Fin.sum_univ_one] using hb) using 2; ring
  · let g : Fin 3 → Fin m := ![f 0,f 1,f 1]
    let a : Fin 3 → ℝ := ![v 0,v 1/2,v 1/2]
    refine ⟨g,a,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> apply hf
    · intro i; fin_cases i
      · exact hv 0
      · exact half_pos (hv 1)
      · exact half_pos (hv 1)
    · rw [Fin.sum_univ_three]
      change v 0+v 1/2+v 1/2=1
      linarith [show v 0+v 1=1 by simpa [Fin.sum_univ_two] using hm]
    · rw [Fin.sum_univ_three]
      change v 0 • ξ (f 0)+(v 1/2) • ξ (f 1)+(v 1/2) • ξ (f 1)=0
      rw [add_assoc,←add_smul,add_halves]
      simpa [Fin.sum_univ_two] using hb
  · exact ⟨f,v,hf,hv,hm,hb⟩

end EHP
