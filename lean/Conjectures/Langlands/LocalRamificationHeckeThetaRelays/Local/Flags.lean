import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

namespace LanglandsBCKit.LocalInterfaces

/-! Finite double cosets from a compact flag variety. Right translation
on left parabolic cosets is expressed via inversion on G / P. -/

noncomputable section
namespace LanglandsBCLocal.Parabolic

open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : Subgroup G) (K : OpenSubgroup G)

theorem doubleFinite [CompactSpace (G ⧸ P)] :
    Finite (DoubleCoset.Quotient (P : Set G) K.toSubgroup) := by
  let f : (G ⧸ P) → DoubleCoset.Quotient (P : Set G) K.toSubgroup :=
    Quotient.lift (fun x => DoubleCoset.mk P K.toSubgroup x⁻¹) (by
      intro x y h
      refine DoubleCoset.eq.mpr ⟨_, P.inv_mem (QuotientGroup.leftRel_apply.mp h),
        1, K.one_mem, ?_⟩
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_right, mul_one])
  have hf : IsLocallyConstant f := by
    intro S
    rw [← (QuotientGroup.isQuotientMap_mk P).isOpen_preimage]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : ∀ᶠ y in 𝓝 x, x * y⁻¹ ∈ K :=
      ((continuous_const.mul continuous_id.inv).continuousAt
        (x := x)).preimage_mem_nhds (K.isOpen.mem_nhds (by simp))
    filter_upwards [h] with y hy
    have e := DoubleCoset.mk_mul_mem (H := P) (K := K.toSubgroup) ⟨_, hy⟩ x⁻¹
    change DoubleCoset.mk P K.toSubgroup (x⁻¹ * (x * y⁻¹)) = _ at e
    rw [inv_mul_cancel_left] at e
    change DoubleCoset.mk P K.toSubgroup y⁻¹ ∈ S
    rw [e]
    exact hx
  have onto : Function.Surjective f := fun y =>
    ⟨QuotientGroup.mk (y.out⁻¹), by
      change DoubleCoset.mk P K.toSubgroup (y.out⁻¹)⁻¹ = y
      rw [inv_inv, DoubleCoset.out_eq']⟩
  exact Set.finite_univ_iff.mp (onto.range_eq ▸ hf.range_finite)

theorem flagReps [CompactSpace (G ⧸ P)] :
    ∃ S : Finset G, Function.Bijective (fun s : S => DoubleCoset.mk P K.toSubgroup s.val) := by
  let D := DoubleCoset.Quotient (P : Set G) K.toSubgroup
  let _ := doubleFinite P K
  let r := fun q : D => q.out
  let S := (Set.finite_range r).toFinset
  refine ⟨S, ?_, ?_⟩
  · rintro ⟨s,hs⟩ ⟨t,ht⟩ e
    obtain ⟨a,rfl⟩ := ((Set.finite_range r).mem_toFinset).mp hs
    obtain ⟨b,rfl⟩ := ((Set.finite_range r).mem_toFinset).mp ht
    change DoubleCoset.mk P K.toSubgroup a.out = DoubleCoset.mk P K.toSubgroup b.out at e
    rw [DoubleCoset.out_eq', DoubleCoset.out_eq'] at e
    exact Subtype.ext (congrArg r e)
  · intro q
    exact ⟨⟨r q, ((Set.finite_range r).mem_toFinset).mpr (Set.mem_range_self q)⟩,DoubleCoset.out_eq' q⟩

omit [IsTopologicalGroup G]

theorem compactCharacter (δ : G →* ℝ) (hc : Continuous δ) (pos : ∀ g, 0 < δ g)
    (hP : IsCompact (P : Set G)) (g : G) (hg : g ∈ P) : δ g = 1 := by
  obtain ⟨x,hx,hm⟩ := hP.exists_isMaxOn ⟨1,P.one_mem⟩ hc.continuousOn
  have bound (y : G) (hy : y ∈ P) : δ y ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pos x)
    rw [one_mul, ← map_mul]
    exact hm (P.mul_mem hy hx)
  refine le_antisymm (bound g hg) ?_
  have h := mul_le_mul_of_nonneg_right (bound _ (P.inv_mem hg)) (pos g).le
  rwa [← map_mul, inv_mul_cancel, map_one, one_mul] at h

def Positive (d : G →* ℂˣ) : Prop :=
  ∃ δ : G →* ℝ, Continuous δ ∧ (∀ g, 0 < δ g) ∧ ∀ g, (d g : ℂ) = (δ g : ℂ)

theorem Positive.trivial {d : G →* ℂˣ} (hd : Positive d)
    (hP : IsCompact (P : Set G)) (g : G) (hg : g ∈ P) : d g = 1 := by
  obtain ⟨δ,hc,hp,he⟩ := hd
  exact Units.ext (by rw [he, compactCharacter P δ hc hp hP g hg, Complex.ofReal_one, Units.val_one])

end LanglandsBCLocal.Parabolic
end

end LanglandsBCKit.LocalInterfaces
