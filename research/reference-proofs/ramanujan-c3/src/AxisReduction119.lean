import AxisEscape119
import CofinalReduction118
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

variable (Λ : CenterLattice G.group k)
theorem axis_compact (h : AxisEscape (G := G) P k K Λ) :
    ReducedOutsideCompact (G := G) k P K Λ := by
  obtain ⟨C,hc,he⟩ := finite_representatives (G := G) P k K Λ (axis_point P k K Λ h)
  refine ⟨C,hc.isCompact,fun g => ?_⟩
  rcases he g with he|⟨R,hr,hb,_,hu⟩
  · exact Or.inl he
  · exact Or.inr ⟨R,hr,hb,hu⟩

def AxisLevels : Prop :=
  ∀ K : BundleLevel G.group.adelic, ∃ L : BundleLevel G.group.adelic,
    L.group ≤ K.group ∧ AxisEscape (G := G) P k L Λ

theorem axis_at_level (h : AxisLevels (G := G) P k Λ) :
    ReducedOutsideCompact (G := G) k P K Λ := by
  obtain ⟨L,hl,ha⟩ := h K
  exact reduction_mono (G := G) k P K Λ hl (axis_compact P k L Λ ha)

variable (I : PureInnerIndex G.group)
    (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
def AxisBundle : Prop :=
  AxisLevels (G := G) (InnerPresentation.identity G.group) k Λ ∧
  ∀ i (hi : i ≠ I.neutral), AxisLevels (G := G) (J i hi) k Λ

theorem axis_bundle_reduction (h : AxisBundle (G := G) k Λ I J) :
    BundleReduction (G := G) k Λ I J := by
  intro K
  exact ⟨axis_at_level _ k K Λ h.1, fun i hi => axis_at_level _ k K Λ (h.2 i hi)⟩

#print axioms axis_bundle_reduction
