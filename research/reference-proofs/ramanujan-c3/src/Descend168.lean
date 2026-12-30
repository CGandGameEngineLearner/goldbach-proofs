import Algebra168
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

variable {W : Type} [Group W] (P : WeylAction r W)
include ho hc in
theorem all_symmetric (h : F.Laws) (hm : P.MonomialAction)
    (hr : A.RankOneCharts μ P) (b : A.bi) : ∀ w x, A.sphericalMap μ b (P.act w x) = A.sphericalMap μ b x := by
  obtain ⟨S,hS,hR⟩ := hr
  intro w
  have hw : w ∈ Subgroup.closure S := by rw [hS];trivial
  induction hw using Subgroup.closure_induction with
  | mem w hw => exact A.root_symmetry μ ho hc P h hm w (hR w hw) _
  | one => intro x;rw [P.one]
  | mul u v _ _ hu hv => intro x;rw [P.mul,hu,hv]
  | inv u _ hu =>
    intro x
    have e := hu (P.act u⁻¹ x)
    rw [← P.mul,mul_inv_cancel,P.one] at e
    exact e.symm


variable [Fintype W]
def Descent : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : A.bi → End ℂ H), A.UnitaryLevel R → A.CentralLevel R → A.SatakeAction μ P R

include ho hc in
theorem descent_of_reps (h : F.Laws) (hm : P.MonomialAction)
    (hr : A.RankOneCharts μ P) {C : A.Chamber P} (T : C.Tests)
    (D : A.Representatives P C) : A.Descent μ P := by
  intro H _ _ R hu hz
  have hl := A.unitary_laws hu
  obtain ⟨L,hL⟩ := A.linear_factor ho hc μ T D h hl hz
  have hC := A.cartan_of_weights P ⟨C,⟨T⟩⟩
  have hS := A.symmetric_of_rank_one μ ho hc P h hm hr
  exact A.build_action μ P h hl (A.triangular ho hc μ P hC hS)
    (A.all_symmetric ho hc μ P h hm hr) L hL

omit [IsTopologicalGroup G] [LocallyCompactSpace N] [Fintype W] in
theorem retune_descent (y : SatTorus r) (hu : dualStar y = y) (h : A.Descent μ P) :
    (A.retune y hu).Descent μ P := by
  intro H _ _ R hR hz
  obtain ⟨Φ,hΦ⟩ := h H R hR hz
  refine ⟨Φ,fun b => ?_⟩
  obtain ⟨g,hg,e⟩ := hΦ b
  exact ⟨g,hg.trans (A.retune_map y hu μ b).symm,e⟩
#print axioms descent_of_reps
#print axioms retune_descent
