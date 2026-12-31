
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Examples
import Mathlib.RingTheory.LaurentSeries
import Mathlib.NumberTheory.Padics.RingHoms


namespace LanglandsGroups.HigherRankBT.Regression
open Weyl Matrix Building IsLocalRing
open scoped Matrix
noncomputable section

abbrev O₂ := PowerSeries (ZMod 2)
abbrev F₂ := LaurentSeries (ZMod 2)

theorem ht : Irreducible (PowerSeries.X : O₂) := PowerSeries.irreducible_X
theorem h₃ : Irreducible ((3 : ℕ) : ℤ_[3]) := PadicInt.irreducible_p
def t : F₂ := algebraMap O₂ F₂ PowerSeries.X

theorem laurent_two (w : Extended 2) :
    (matrix₂ F₂ ht).val = !![t⁻¹,t + t⁻¹;0,t] ∧
      (Hecke.Cell (iw PowerSeries.X F₂ 2 ht) (mono F₂ ht) w (matrix₂ F₂ ht) ↔
        w = elem ![1,-1] 1) :=
  ⟨entries_two F₂ ht,by rw [label_two, normal_two]⟩

theorem laurent_three (w : Extended 3) :
    (matrix₃ F₂ ht).val = !![1,t⁻¹,1;1,0,1;0,0,t] ∧
      (Hecke.Cell (iw PowerSeries.X F₂ 3 ht) (mono F₂ ht) w (matrix₃ F₂ ht) ↔
        w = elem ![1,0,-1] (Equiv.swap 0 1)) :=
  ⟨entries_three F₂ ht,by rw [label_three, normal_three]⟩

theorem padic_two (w : Extended 2) :
    (matrix₂ ℚ_[3] h₃).val = !![3⁻¹,3 + 3⁻¹;0,3] ∧
      (Hecke.Cell (iw _ ℚ_[3] 2 h₃) (mono ℚ_[3] h₃) w (matrix₂ ℚ_[3] h₃) ↔
        w = elem ![1,-1] 1) := by
  refine ⟨?_,by rw [label_two, normal_two]⟩
  rw [entries_two, map_natCast]
  simp

theorem padic_three (w : Extended 3) :
    (matrix₃ ℚ_[3] h₃).val = !![1,3⁻¹,1;1,0,1;0,0,3] ∧
      (Hecke.Cell (iw _ ℚ_[3] 3 h₃) (mono ℚ_[3] h₃) w (matrix₃ ℚ_[3] h₃) ↔
        w = elem ![1,0,-1] (Equiv.swap 0 1)) := by
  refine ⟨?_,by rw [label_three, normal_three]⟩
  rw [entries_three, map_natCast]
  simp

/-- In both local fields the affine reflection stabilizes the non-base vertex
of the standard edge but cannot be integral. -/
theorem edge_laurent :
    mono F₂ ht a₂ ∈ faceFix ht F₂ {1} ∧
    mono F₂ ht a₂ ∉ (parahoric F₂ ht {1}).map (embed F₂) ∧
    mono F₂ ht b₂ ∈ (parahoric F₂ ht {0}).map (embed F₂) :=
  ⟨(panel_two F₂ ht {1}).1.mpr (by simp), (panel_two F₂ ht {1}).2.2,
    (panel_two F₂ ht {0}).2.1.mpr (by simp)⟩

theorem edge_padic :
    mono ℚ_[3] h₃ a₂ ∈ faceFix h₃ ℚ_[3] {1} ∧
    mono ℚ_[3] h₃ a₂ ∉ (parahoric ℚ_[3] h₃ {1}).map (embed ℚ_[3]) ∧
    mono ℚ_[3] h₃ b₂ ∈ (parahoric ℚ_[3] h₃ {0}).map (embed ℚ_[3]) :=
  ⟨(panel_two ℚ_[3] h₃ {1}).1.mpr (by simp), (panel_two ℚ_[3] h₃ {1}).2.2,
    (panel_two ℚ_[3] h₃ {0}).2.1.mpr (by simp)⟩

theorem triangle_laurent :
    mono F₂ ht a₃ ∈ faceFix ht F₂ {1,2} ∧
    mono F₂ ht a₃ ∉ (parahoric F₂ ht {1,2}).map (embed F₂) ∧
    mono F₂ ht b₃ ∈ (parahoric F₂ ht {0,1}).map (embed F₂) ∧
    mono F₂ ht c₃ ∈ (parahoric F₂ ht {0,2}).map (embed F₂) :=
  ⟨(panel_three F₂ ht {1,2}).1.mpr (by decide), (panel_three F₂ ht {1,2}).2.2.2,
    (panel_three F₂ ht {0,1}).2.1.mpr (by decide),
    (panel_three F₂ ht {0,2}).2.2.1.mpr (by decide)⟩

theorem triangle_padic :
    mono ℚ_[3] h₃ a₃ ∈ faceFix h₃ ℚ_[3] {1,2} ∧
    mono ℚ_[3] h₃ a₃ ∉ (parahoric ℚ_[3] h₃ {1,2}).map (embed ℚ_[3]) ∧
    mono ℚ_[3] h₃ b₃ ∈ (parahoric ℚ_[3] h₃ {0,1}).map (embed ℚ_[3]) ∧
    mono ℚ_[3] h₃ c₃ ∈ (parahoric ℚ_[3] h₃ {0,2}).map (embed ℚ_[3]) :=
  ⟨(panel_three ℚ_[3] h₃ {1,2}).1.mpr (by decide), (panel_three ℚ_[3] h₃ {1,2}).2.2.2,
    (panel_three ℚ_[3] h₃ {0,1}).2.1.mpr (by decide),
    (panel_three ℚ_[3] h₃ {0,2}).2.2.1.mpr (by decide)⟩

end
end LanglandsGroups.HigherRankBT.Regression
