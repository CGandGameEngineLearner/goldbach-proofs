import Conjectures.GeneralizedRamanujan.FiniteTowerCoordinates.Proof2

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open scoped NormedField
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

omit [CompleteSpace K] in
theorem integral_bound {A B : Type} [CommRing A] [CommRing B]
    {i : A →+* B} (g : B →+* K) (hb : ∀ a, ‖g (i a)‖ ≤ 1)
    {x : B} (hx : i.IsIntegralElem x) : ‖g x‖ ≤ 1 := by
  let p : A →+* Valued.integer K := (g.comp i).codRestrict (Valued.integer K) (fun a => Valued.integer.mem_iff.mpr (hb a))
  have hi : ((algebraMap (Valued.integer K) K).comp p).IsIntegralElem (g x) := hx.map g
  have ht : IsIntegral (Valued.integer K) (g x) := hi.of_comp
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  rw [← hy]
  exact Valued.integer.mem_iff.mp y.property
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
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
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open scoped NormedField
open Valued.integer IsLocalRing
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]

variable {T : Type} [NontriviallyNormedField T] [IsUltrametricDist T]
  [NormedAlgebra L T] [Algebra.IsAlgebraic L T]
  [Algebra (Valued.integer L) T] [IsScalarTower (Valued.integer L) L T]

omit [IsUltrametricDist T] in
theorem bounded_integral (x : T) (hx : ‖x‖ ≤ 1) : IsIntegral (Valued.integer L) x := by
  let P := minpoly L x
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have h : spectralValue P ≤ 1 := by
    rw [NormedAlgebra.norm_eq_spectralNorm L] at hx
    exact hx
  let i := algebraMap (Valued.integer L) L
  have hp : P ∈ Polynomial.lifts i := by
    apply (Polynomial.lifts_iff_coeff_lifts P).mpr
    intro n
    exact ⟨⟨P.coeff n,mem_iff.mpr ((spectralValue_le_one_iff hm).mp h n)⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := (Polynomial.mem_lifts P).mp hp
  have hmon : Q.Monic := Polynomial.monic_of_injective (IsFractionRing.injective _ L)
    (hQ.symm ▸ hm)
  refine ⟨Q,hmon,?_⟩
  rw [IsScalarTower.algebraMap_eq (Valued.integer L) L T,← Polynomial.eval₂_map,hQ]
  exact minpoly.aeval L x

theorem integral_disc :
    (integralClosure (Valued.integer L) T).toSubring = Valued.integer T := by
  ext x
  rw [mem_iff]
  constructor
  · intro hx
    apply integral_bound (i := algebraMap (Valued.integer L) T) (RingHom.id T) _ hx
    intro a
    rw [RingHom.id_apply,IsScalarTower.algebraMap_apply (Valued.integer L) L T,
      norm_algebraMap']
    exact mem_iff.mp a.property
  exact bounded_integral _
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open scoped NormedField
open Valued.integer IsLocalRing
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [LocallyCompactSpace L]

variable [CompleteSpace L] {E : Type} [Field E] [Algebra L E]
  [Algebra (Valued.integer L) E] [IsScalarTower (Valued.integer L) L E]

theorem local_finite (F : IntermediateField L E) [FiniteDimensional L F] :
    FiniteRing (Valued.integer L) F := by
  let _ : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField L F
  let _ : NormedAlgebra L F := spectralNorm.normedAlgebra L F
  let _ : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := L) (L := F))
  let _ : ProperSpace F := FiniteDimensional.proper L F
  have h : LocalFacts (integralClosure (Valued.integer L) F).toSubring := by
    rw [integral_disc]
    exact facts F
  exact { dvr := h.dvr, finite := h.finite, complete := h.complete }
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
