import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup044
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SubspaceTheorem

-- AdicProof
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Places

open NumberField Height

theorem apart {l : ℤ} (hl : l ≠ 0) {ε : ℝ} (he : 0 < ε) : Apart l ε := by
  intro S
  obtain ⟨T,hT,h⟩ := NumberField.exists_finset_submodule_of_approxProd_le
    univ S (pencil l) (fun _ _ => pencil_li hl _) (fun _ _ => pencil_li hl _) he
  filter_upwards [escape hT] with n hn
  by_contra! hu
  obtain ⟨U,hU,hx⟩ := h (point n) (point_ne _) (by
    have hc : Fintype.card (Fin 2) = 2 := Fintype.card_fin _
    rw [hc,Nat.cast_ofNat]
    exact hu)
  exact hn U hU hx
end Places

end DM
end
