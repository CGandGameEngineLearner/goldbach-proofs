import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Homogeneous

namespace LanglandsBCKit.GlobalInterfaces

/-! Coordinates on Δ ∖ G over Γ ∖ G from an additive parametrization
of Δ ∖ Γ. Both measurable directions follow from the topology and the
algebraic coset test. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory
variable {G R : Type*} [Group G] [AddGroup R] (Γ Δ : Subgroup G)
  (H : AddSubgroup R) (n : R → G) (incl : Δ ≤ Γ)
  (rangeEq : ∀ g, g ∈ Γ ↔ ∃ r, n r = g)
  (test : ∀ r t, n r * (n t)⁻¹ ∈ Δ ↔
    (QuotientAddGroup.mk r : R ⧸ H) = QuotientAddGroup.mk t)

include incl rangeEq test in
theorem fiberBijective (s : Base Γ → G) (hs : Function.RightInverse s (project Γ))
    (l : R ⧸ H → R) (hl : Function.RightInverse l QuotientAddGroup.mk) :
    Function.Bijective (fun p : Base Γ × (R ⧸ H) => project Δ (n (l p.2) * s p.1)) := by
  have eq (x : Base Γ) (r : R) : project Γ (n r * s x) = x :=
    (projectLeft Γ ((rangeEq _).mpr ⟨_,rfl⟩) _).trans (hs x)
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    replace h := (projectEq Δ _ _).mp h
    change n (l b) * s y * (n (l a) * s x)⁻¹ ∈ Δ at h
    have hxy := (projectEq Γ _ _).mpr (incl h)
    rw [eq, eq] at hxy
    subst y
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, test, hl b, hl a] at h
    exact Prod.ext rfl h.symm
  · intro z
    obtain ⟨g,rfl⟩ := onto Δ z
    let x := project Γ g
    have hx : g * (s x)⁻¹ ∈ Γ := (projectEq _ _ _).mp (hs x)
    obtain ⟨r,hr⟩ := (rangeEq _).mp hx
    refine ⟨(x, QuotientAddGroup.mk r), (projectEq Δ _ _).mpr ?_⟩
    change g * (n (l (QuotientAddGroup.mk r)) * s x)⁻¹ ∈ Δ
    rw [mul_inv_rev, ← mul_assoc, ← hr, test, hl _]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace R] [IsTopologicalAddGroup R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

include incl rangeEq test in
theorem fiberCoordinates (hΓ : IsClosed (Γ : Set G)) (hΔ : IsClosed (Δ : Set G))
    (hH : IsClosed (H : Set R)) (hn : Continuous n) :
    ∃ s : Base Γ → G, Measurable s ∧ Function.RightInverse s (project Γ) ∧
      ∃ e : Base Γ × (R ⧸ H) ≃ᵐ Base Δ,
        ∀ z x, e (z,x) = project Δ (n x.out * s z) := by
  let _ := polish R
  let _ := polish (R ⧸ H)
  let _ := basePolish Γ hΓ
  let _ := basePolish Δ hΔ
  let _ := baseBorel Γ hΓ
  let _ := baseBorel Δ hΔ
  obtain ⟨s,sm,hs⟩ := baseSelector Γ hΓ
  obtain ⟨l,lm,hl⟩ := selector (QuotientAddGroup.continuous_mk (N := H))
    QuotientAddGroup.isOpenMap_coe QuotientAddGroup.mk_surjective
  have hb := fiberBijective Γ Δ H n incl rangeEq test s hs l hl
  have hm := (measurableProject Δ).comp
    (((hn.measurable.comp lm).comp (measurable_snd (α := Base Γ))).mul (sm.comp measurable_fst))
  refine ⟨s,sm,hs,bimeasurable _ hm hb, fun z x => (projectEq Δ _ _).mpr ?_⟩
  change n x.out * s z * (n (l x) * s z)⁻¹ ∈ Δ
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, test, hl x, QuotientAddGroup.out_eq']

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
