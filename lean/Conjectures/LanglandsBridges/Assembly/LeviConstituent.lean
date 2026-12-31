import Conjectures.LanglandsBridges.Assembly.CuspAdmissible
import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
import Conjectures.LanglandsBridges.BridgeV2SingleLevelCuspidalConstituent
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
open scoped Topology
set_option maxHeartbeats 3000000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def HasVolume (Δ : Subgroup G) : Prop :=
  ∃ (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
    (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : DiscreteTopology Δ)
    (m : Measure G), m.IsHaarMeasure ∧ m.IsMulRightInvariant

theorem HasVolume.toQuotient {Δ : Subgroup G} (D : HasVolume Δ) : QuotientVolume Δ := by
  obtain ⟨_,_,_,_,_,_,m,_,_⟩ := D
  let : MeasurableSpace (G ⧸ Δ) := borel _
  let : BorelSpace (G ⧸ Δ) := ⟨rfl⟩
  obtain ⟨a,b,c,μ,d,e,g,_⟩ := BridgeV2DiscreteQuotientVolume G Δ m
  exact ⟨G ⧸ Δ,inferInstance,inferInstance,inferInstance,inferInstance,
    fun x => (↑(x⁻¹) : G ⧸ Δ),μ,d,e,fun x y => x⁻¹ • y,a,b,g,c⟩

theorem orbitSmooth {J : Subgroup G} {f : G → ℂ} (ho : IsOpen (J : Set G))
    (fix : ∀ a ∈ J, ∀ x, f (x*a) = f x) {y : G → ℂ} (hy : y ∈ orbit f) :
    IsLocallyConstant (fun g => fun x => y (x*g)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have cont : Continuous (fun b : G => (g*a)⁻¹*(b*a)) := by fun_prop
    have ev : ∀ᶠ b in 𝓝 g, (g*a)⁻¹*(b*a) ∈ J :=
      cont.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simp))
    filter_upwards [ev] with b hb
    funext x
    simpa only [mul_assoc,mul_inv_cancel_left] using fix _ hb (x*(g*a))
  | zero => exact IsLocallyConstant.const (0 : G → ℂ)
  | add _ _ _ _ h k => exact h.add k
  | smul c _ _ h => exact h.comp (fun z => c • z)

def Constituent (Δ J : Subgroup G) (f h : G → ℂ) : Prop :=
  let A := orbit h
  h ≠ 0 ∧ (∀ a ∈ J, ∀ x, h (x*a) = h x) ∧ A ≤ orbit f ∧
  (∀ y ∈ A, ∀ g, (fun x => y (x*g)) ∈ A) ∧
  (∀ y ∈ A, y ≠ 0 → orbit y = A) ∧
  (∀ L : Subgroup G, IsOpen (L : Set G) → FiniteDimensional ℂ (Invariants A L)) ∧
  (∀ y ∈ A, IsLocallyConstant (fun g => fun x => y (x*g)) ∧
    (∀ a ∈ Δ, ∀ x, y (a*x) = y x) ∧ SupportMod Δ y) ∧
  (∃ (ω : ↥(Subgroup.center G) →* ℂˣ) (m : ℕ), 0 < m ∧ (∀ z, ω z ^ m = 1) ∧
    ∀ z, ∀ y ∈ A, ∀ x, y (x*z.val) = (ω z : ℂ) * y x) ∧
  (∀ (D : Type) [MeasurableSpace D] (μ : Measure D) (u : D → G),
    (∀ x, Integrable (fun a => f (u a*x)) μ ∧ (∫ a, f (u a*x) ∂μ) = 0) →
    ∀ y ∈ A, ∀ x, Integrable (fun a => y (u a*x)) μ ∧ (∫ a, y (u a*x) ∂μ) = 0) ∧
  ∀ (n : ℕ) (r : Fin n → G) (c : Fin n → ℂ) (b : ℂ),
    (∀ x, ∑ i, c i * f (x*r i) = b * f x) →
    ∀ x, ∑ i, c i * h (x*r i) = b * h x

theorem extractConstituent {Δ J : Subgroup G} {f : G → ℂ}
    (dom : CuspDomain Δ f) (vol : HasVolume Δ) (ho : IsOpen (J : Set G))
    (hc : IsCompact (J : Set G)) (left : ∀ a ∈ Δ, ∀ x, f (a*x) = f x)
    (fix : ∀ a ∈ J, ∀ x, f (x*a) = f x) (cf : Continuous f) (nf : f ≠ 0) :
    ∃ h, Constituent Δ J f h := by
  obtain ⟨law,P,pos,sym,scale⟩ := dom.pairing vol.toQuotient ho hc left fix cf
  obtain ⟨B,bs⟩ := dom.uniform ho left
  obtain ⟨h,ω,nh,fh,inc,st,irr,⟨m,pm,ord⟩,cen,eq⟩ :=
    BridgeV2SingleLevelCuspidalConstituent G Δ J f P nf ho hc
      (fun a ha => funext (fix a ha)) left
      ⟨B,fun y hy fy => bs y hy (fun j hj => congrFun (fy j hj))⟩ pos sym scale
  refine ⟨h,nh,fun a ha => congrFun (fh a ha),inc,st,irr,
    dom.admissible left (fun y hy => (law y hy).2.1) _ inc,?_,
    ⟨ω,m,pm,ord,fun z y hy x => congrFun (cen z y hy) x⟩,?_,eq⟩
  · exact fun y hy => ⟨orbitSmooth ho fix (inc hy),(law y (inc hy)).2⟩
  exact fun _ _ μ u hz y hy => orbitPeriods (inc hy) μ u hz
#print axioms extractConstituent
end V1Assembly.TraceRoute
