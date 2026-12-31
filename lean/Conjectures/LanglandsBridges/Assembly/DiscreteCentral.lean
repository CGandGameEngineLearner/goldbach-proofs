import Conjectures.LanglandsBridges.Assembly.CuspLift
import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
namespace V1Assembly
open MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem discreteCentral (Γ Ξ : Subgroup G) [DiscreteTopology Γ]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (deg : G →* Λ) (hd : Continuous deg) (hr : Γ ≤ deg.ker)
    (hc : Ξ ≤ Subgroup.center G)
    (hi : ∀ z ∈ Ξ, deg z = 1 → z = 1) :
    DiscreteTopology ↥(Γ ⊔ Ξ) := by
  have : Ξ.Normal := by
    constructor
    intro z hz g
    rw [(Subgroup.mem_center_iff.mp (hc hz) g),mul_inv_cancel_right]
    exact hz
  obtain ⟨V,hV,h⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_induced_iff.mpr
  refine ⟨V ∩ deg ⁻¹' {1},hV.inter ((isOpen_discrete _).preimage hd),?_⟩
  ext x
  constructor
  · rintro ⟨hv,hx⟩
    change deg x.val = 1 at hx
    obtain ⟨a,ha,z,hz,he⟩ := Subgroup.mem_sup_of_normal_right.mp x.property
    have e : deg a = 1 := hr ha
    have dz := congrArg deg he
    rw [map_mul,e,one_mul,hx] at dz
    have ez := hi z hz dz
    rw [ez,mul_one] at he
    have mem : x.val ∈ Γ := by exact he ▸ ha
    have hh : (⟨x.val,mem⟩ : Γ) ∈ Subtype.val ⁻¹' V := hv
    rw [h,Set.mem_singleton_iff] at hh
    exact Subtype.ext (congrArg (fun y : Γ => y.val) hh)
  · rintro (rfl : x = 1)
    exact ⟨show (1 : Γ) ∈ Subtype.val ⁻¹' V by rw [h];simp, map_one deg⟩
def TwoSidedHaar (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  letI : MeasurableSpace G := borel G
  ∃ m : Measure G, m.IsHaarMeasure ∧ m.IsMulRightInvariant

theorem centralVolume (Γ Ξ : Subgroup G) [DiscreteTopology Γ]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (deg : G →* Λ) (hd : Continuous deg) (hr : Γ ≤ deg.ker)
    (hc : Ξ ≤ Subgroup.center G)
    (hi : ∀ z ∈ Ξ, deg z = 1 → z = 1) (haar : TwoSidedHaar G) :
    CentralVolume (Γ ⊔ Ξ) := by
  let Δ := Γ ⊔ Ξ
  have : DiscreteTopology Δ := discreteCentral Γ Ξ deg hd hr hc hi
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (G ⧸ Δ) := borel _
  let : BorelSpace (G ⧸ Δ) := ⟨rfl⟩
  obtain ⟨m,h₁,h₂⟩ := haar
  obtain ⟨h,q,r,μ,hf,hp,inv,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume G Δ m
  exact ⟨G ⧸ Δ,inferInstance,inferInstance,inferInstance,inferInstance,
    (fun x : G => (↑(x⁻¹) : G ⧸ Δ)),μ,hf,hp,(fun g y => g⁻¹ • y),h,q,inv,r⟩
#print axioms Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
#print axioms centralVolume
#print axioms discreteCentral
end V1Assembly
