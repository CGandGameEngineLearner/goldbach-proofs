import Section172
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

open Module
variable {I J E H L : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [MeasurableSpace A]

structure FourthWindow where
  X : Type
  [groupX : Group X]
  [topX : TopologicalSpace X]
  [tgX : IsTopologicalGroup X]
  [measX : MeasurableSpace X]
  Γ : Subgroup X
  [ct : Countable Γ]
  discrete : IsDiscrete (Γ : Set X)
  [mc : MeasurableConstSMul Γ X]
  μ : Measure X
  [inv : SMulInvariantMeasure Γ X μ]
  D : Set X
  domain : IsFundamentalDomain Γ D μ
  u : Γ → X → ℂ
  phase : ∀ a x, conj (u a x) * u a x = 1
  C : Set X
  compact : IsCompact C
  Y : Type
  [groupY : Group Y]
  [topY : TopologicalSpace Y]
  [nonarch : NonarchimedeanGroup Y]
  [sep : T2Space Y]
  p : X →* Y
  detects : ∀ g ∈ Γ, p g = 1 → g = 1
  U : Set Y
  nhd : U ∈ 𝓝 1
  cu : IsCompact U

attribute [local instance] FourthWindow.groupX FourthWindow.topX FourthWindow.tgX
  FourthWindow.measX FourthWindow.ct FourthWindow.mc FourthWindow.inv
  FourthWindow.groupY FourthWindow.topY FourthWindow.nonarch FourthWindow.sep

namespace FourthWindow
variable (W : FourthWindow)
def window (K : OpenSubgroup W.Y) : Set W.X := W.C ∩ W.p ⁻¹' (K : Set W.Y)

theorem separate : ∃ K : OpenSubgroup W.Y, (K : Set W.Y) ⊆ W.U ∧ IsCompact (K : Set W.Y) ∧
    ∀ x : W.X, ∀ a b : W.Γ, a • x ∈ W.window K → b • x ∈ W.window K → a = b := by
  obtain ⟨K,sub,hk,h⟩ := shrink_fourth W.Γ W.discrete W.p W.detects W.C W.compact W.U W.nhd W.cu
  refine ⟨K,sub,hk,fun x a b ha hb => ?_⟩
  have hd : (a.val * x) / (b.val * x) ∈ W.Γ := by
    rw [mul_div_mul_right_eq_div]
    exact W.Γ.div_mem a.property b.property
  exact Subtype.ext (mul_right_cancel (h _ ha.1 ha.2 _ hb.1 hb.2 hd))
#print axioms separate
