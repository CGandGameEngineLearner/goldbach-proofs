import Directed182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped NormedField
open Valued.integer IsLocalRing
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [LocallyCompactSpace L]

open scoped Pointwise in
theorem compact_complete (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [CompactSpace A] :
    IsAdicComplete (maximalIdeal A) A where
  prec' f hf := by
    let I := maximalIdeal A
    let S (n : ℕ) := f n +ᵥ ((I ^ n : Ideal A) : Set A)
    have step (n : ℕ) : S (n+1) ⊆ S n := by
      apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
      simpa [S,I] using (hf n.le_succ).symm
    have closed (n : ℕ) : IsClosed (S n) := (IsNoetherianRing.isClosed_ideal (I ^ n)).vadd _
    obtain ⟨x,hx⟩ := (closed 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S step (by simp [S]) closed
    refine ⟨x,fun n => ?_⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_iInter.mp hx n
    simpa [SModEq.sub_mem,I] using hy

structure LocalFacts {T : Type} [Field T] (A : Subring T) where
  [dvr : IsDiscreteValuationRing A]
  [finite : Finite (ResidueField A)]
  [complete : IsAdicComplete (maximalIdeal A) A]

theorem facts (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [LocallyCompactSpace L] :
    LocalFacts (Valued.integer L) := by
  let _ : ProperSpace L := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace L
  let _ : (Valued.v (R := L)).RankOne := inferInstanceAs (NormedField.valuation (K := L)).RankOne
  let _ : CompactSpace (Valued.integer L) := by
    apply isCompact_iff_compactSpace.mp
    have he : (Valued.integer L : Set L) = Metric.closedBall (0 : L) 1 := by
      ext x
      exact mem_iff.trans mem_closedBall_zero_iff.symm
    rw [he]
    exact isCompact_closedBall _ _
  have h := compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
    (inferInstance : CompactSpace (Valued.integer L))
  let _ := h.2.1
  exact { finite := h.2.2, complete := compact_complete _ }
#print axioms facts
