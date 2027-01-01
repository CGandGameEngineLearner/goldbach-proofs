import Mathlib

namespace V1Assembly.TraceRoute
open MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise ENNReal

variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    (K : ℕ → Subgroup N) (hc : ∀ i, IsCompact (K i : Set N))
    (cover : ∀ x : N, ∃ i, x ∈ K i)

include hc cover

theorem exhaustionRight [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [IsHaarMeasure μ] :
    IsMulRightInvariant μ := by
  constructor
  intro x
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨C,hC,hn⟩ : ∃ C : Set N, IsCompact C ∧ C ∈ 𝓝 (1 : N) := exists_compact_mem_nhds 1
  let D := C * (K i : Set N)
  have comp : IsCompact D := hC.mul (hc i)
  have pos : 0 < μ D := by
    apply measure_pos_of_mem_nhds μ (x := (1 : N))
    exact Filter.mem_of_superset hn (fun y hy => ⟨y,hy,1,(K i).one_mem,mul_one y⟩)
  have inv : (fun y => y * x) ⁻¹' D = D := by
    ext y
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      change a*b = y*x at e
      exact ⟨a,ha,b*x⁻¹,(K i).mul_mem hb ((K i).inv_mem hi),by
        change a * (b * x⁻¹) = y
        rw [← mul_assoc,e,mul_inv_cancel_right]⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨a,ha,b*x,(K i).mul_mem hb hi,(mul_assoc _ _ _).symm⟩
  let c := haarScalarFactor (map (· * x) μ) μ
  have eq : map (· * x) μ = c • μ := isMulLeftInvariant_eq_smul _ μ
  have h : (c : ℝ≥0∞) * μ D = μ D := by
    rw [← smul_eq_mul, ← ENNReal.smul_def, ← smul_apply, ← eq,
      map_apply (continuous_mul_const x).measurable comp.measurableSet, inv]
  rw [ENNReal.mul_eq_right pos.ne' comp.measure_ne_top, ENNReal.coe_eq_one] at h
  rwa [h,one_smul] at eq

theorem exhaustionSubgroupRight [LocallyCompactSpace N] [SecondCountableTopology N]
    (H : Subgroup N) (closed : IsClosed (H : Set N))
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ] :
    IsMulRightInvariant μ := by
  let _ : LocallyCompactSpace H := closed.locallyCompactSpace
  let _ : SecondCountableTopology H := closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  exact exhaustionRight (fun i => (K i).comap H.subtype)
    (fun i => closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hc i))
    (fun x => cover x.val) μ

omit [IsTopologicalGroup N] [T2Space N] in
theorem exhaustionDegree (H : Subgroup N) (closed : IsClosed (H : Set N))
    {n : ℕ} (h : H →* Multiplicative (Fin n → ℤ))
    (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j)) (x : H) : h x = 1 := by
  obtain ⟨i,hi⟩ := cover x.val
  let L := (K i).comap H.subtype
  have comp : IsCompact (L : Set H) :=
    closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hc i)
  apply Multiplicative.toAdd.injective
  funext j
  have fin := (comp.image (lc j).continuous).finite_of_discrete
  by_contra hn
  have nz : (h x).toAdd j ≠ 0 := hn
  have sub : Set.range (fun z : ℤ => z * (h x).toAdd j) ⊆
      (fun p => (h p).toAdd j) '' (L : Set H) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨x ^ z,L.zpow_mem hi z,by simp⟩
  exact (Set.infinite_range_of_injective (fun _ _ e => mul_right_cancel₀ nz e)) (fin.subset sub)

#print axioms exhaustionRight
#print axioms exhaustionSubgroupRight
#print axioms exhaustionDegree
end V1Assembly.TraceRoute
