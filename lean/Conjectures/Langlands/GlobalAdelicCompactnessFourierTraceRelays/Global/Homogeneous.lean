import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Polish
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Transversal

namespace LanglandsBCKit.GlobalInterfaces

/-! Standard Borel structures and sections of homogeneous spaces.
The measurable structure on the quotient agrees with its Borel one. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory Topology MulOpposite
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (Γ : Subgroup G)

omit [LocallyCompactSpace G] [T2Space G] in
theorem baseSecond : SecondCountableTopology (Base Γ) := by
  let _ : SecondCountableTopology Gᵐᵒᵖ :=
    opHomeomorph.symm.isEmbedding.secondCountableTopology
  infer_instance

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
theorem baseHausdorff (h : IsClosed (Γ : Set G)) : T2Space (Base Γ) := by
  let _ : IsClosed (Γ.op : Set Gᵐᵒᵖ) := h.preimage opHomeomorph.symm.continuous
  infer_instance

omit [T2Space G] in
theorem basePolish (h : IsClosed (Γ : Set G)) : PolishSpace (Base Γ) := by
  let _ := baseHausdorff Γ h
  let _ := baseSecond Γ
  exact polish _

variable [MeasurableSpace G] [BorelSpace G]

theorem baseBorel (h : IsClosed (Γ : Set G)) : BorelSpace (Base Γ) := by
  let _ := polish G
  let _ := baseHausdorff Γ h
  let _ := baseSecond Γ
  exact ⟨(QuotientGroup.continuous_mk (N := Γ.op) |>.comp opHomeomorph.continuous).map_eq_borel
    (onto Γ)⟩

theorem baseSelector (h : IsClosed (Γ : Set G)) :
    ∃ s : Base Γ → G, Measurable s ∧ Function.RightInverse s (project Γ) := by
  let _ := polish G
  let _ := baseHausdorff Γ h
  let _ := baseBorel Γ h
  exact selector (QuotientGroup.continuous_mk.comp opHomeomorph.continuous)
    (QuotientGroup.isOpenMap_coe.comp opHomeomorph.isOpenMap) (onto Γ)

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
