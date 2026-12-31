import Mathlib
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.CongruenceSpan

namespace GD
open Filter Topology

theorem normalDist {D : Type*} [Group D] (G : Subgroup D) [hG : G.Normal]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type*} [MetricSpace Y] [IsUltrametricDist Y] (f : D → Y) (g : G) (hg : f g.val ≠ f 1)
    (hc : ∀ᶠ x in 𝓝 (1 : G), ∀ u ∈ G, ∀ d : D,
      dist (f (u * (d * x.val * d⁻¹))) (f u) < dist (f g.val) (f 1)) :
    ∃ N : Subgroup D, N.Normal ∧ N ≤ G ∧ IsOpen ((N.comap G.subtype) : Set G) ∧ g.val ∉ N := by
  let ε := dist (f g.val) (f 1)
  have he : 0 < ε := dist_pos.mpr hg
  let N : Subgroup D :=
    { carrier := {x | x ∈ G ∧ ∀ u ∈ G, ∀ d : D, dist (f (u * (d * x * d⁻¹))) (f u) < ε}
      one_mem' := by
        refine ⟨G.one_mem, fun u hu d => ?_⟩
        simpa using he
      mul_mem' := by
        intro x y hx hy
        refine ⟨G.mul_mem hx.1 hy.1, fun u hu d => ?_⟩
        have ht := hy.2 _ (G.mul_mem hu (hG.conj_mem x hx.1 d)) d
        rw [show u * (d * (x * y) * d⁻¹) = u * (d * x * d⁻¹) * (d * y * d⁻¹) by group]
        exact (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt ht (hx.2 u hu d))
      inv_mem' := by
        intro x hx
        refine ⟨G.inv_mem hx.1, fun u hu d => ?_⟩
        have ht := hx.2 _ (G.mul_mem hu (hG.conj_mem _ (G.inv_mem hx.1) d)) d
        rw [show u * (d * x⁻¹ * d⁻¹) * (d * x * d⁻¹) = u by group, dist_comm] at ht
        exact ht }
  refine ⟨N, ⟨?_⟩, fun x hx => hx.1, ?_, ?_⟩
  · intro x hx c
    refine ⟨hG.conj_mem x hx.1 c, fun u hu d => ?_⟩
    rw [show d * (c * x * c⁻¹) * d⁻¹ = (d * c) * x * (d * c)⁻¹ by group]
    exact hx.2 u hu _
  · apply Subgroup.isOpen_of_mem_nhds _ (g := (1 : G))
    filter_upwards [hc] with x hx
    exact ⟨x.property, hx⟩
  · intro hx
    have h := hx.2 1 G.one_mem 1
    simp [ε] at h

theorem congruence {D : Type*} [Group D] (G : Subgroup D) [hG : G.Normal]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (ρ : D →* Matrix (Fin n) (Fin n) E)
    (hc : Continuous (fun x : G => ρ x.val)) (g : G) (hg : ρ g.val ≠ 1) :
    ∃ N : Subgroup D, N.Normal ∧ N ≤ G ∧ IsOpen ((N.comap G.subtype) : Set G) ∧ g.val ∉ N := by
  haveI : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra ℚ_[ℓ]
  obtain ⟨i, j, hij⟩ : ∃ i j, ρ g.val i j ≠ ρ 1 i j := by
    by_contra! h
    exact hg ((Matrix.ext h).trans (map_one ρ))
  let ε := dist (ρ g.val i j) (ρ 1 i j)
  let o := {M : Matrix (Fin n) (Fin n) E | ‖M i j‖ < ε}
  have ho : IsOpen o := isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have h0 : 0 ∈ o := by simpa [o] using (show 0 < ε from dist_pos.mpr hij)
  apply normalDist G (fun d => ρ d i j) g hij
  filter_upwards [compactSpan ℚ_[ℓ] hc (1 : G) o ho h0] with x hx
  intro u hu d
  let f := (LinearMap.mulRight ℚ_[ℓ] (ρ d⁻¹)).comp (LinearMap.mulLeft ℚ_[ℓ] (ρ (u*d)))
  have hf (y : G) : f (ρ y.val) = ρ (u * (d * y.val * d⁻¹)) := by
    change ρ (u*d) * ρ y.val * ρ d⁻¹ = _
    rw [← map_mul, ← map_mul, mul_assoc u d, mul_assoc u]
  have ht := hx f (fun y =>
    ⟨⟨_, G.mul_mem hu (hG.conj_mem _ y.property d)⟩, (hf y).symm⟩)
  rw [map_sub, hf, hf] at ht
  simpa [o, ε, dist_eq_norm] using ht

end GD
