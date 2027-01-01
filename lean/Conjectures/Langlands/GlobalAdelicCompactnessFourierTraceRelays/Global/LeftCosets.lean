import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Transversal

namespace LanglandsBCKit.GlobalInterfaces

/-! Representatives for left cosets of a nested subgroup, indexed
by the quotient itself. No normality or cardinality hypothesis. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

variable {G : Type*} [Group G] (Γ Δ : Subgroup G)

abbrev Indices := Base (Δ.subgroupOf Γ)

def cosetRep (c : Indices Γ Δ) : Γ := (onto (Δ.subgroupOf Γ) c).choose

theorem projectCoset (c : Indices Γ Δ) :
    project (Δ.subgroupOf Γ) (cosetRep Γ Δ c) = c :=
  (onto (Δ.subgroupOf Γ) c).choose_spec

def cosets (inc : Δ ≤ Γ) : Transversal Γ Δ (Indices Γ Δ) := by
  refine ⟨fun c => (cosetRep Γ Δ c).val, inc, fun c => (cosetRep Γ Δ c).property, ?_, ?_⟩
  · intro c d h
    have e := (projectEq (Δ.subgroupOf Γ) (cosetRep Γ Δ d) (cosetRep Γ Δ c)).mpr h
    rwa [projectCoset, projectCoset, eq_comm] at e
  · intro g hg
    let c := project (Δ.subgroupOf Γ) ⟨g,hg⟩
    exact ⟨c, (projectEq (Δ.subgroupOf Γ) (cosetRep Γ Δ c) ⟨g,hg⟩).mp (projectCoset Γ Δ c)⟩

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
