import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspTorsion
namespace LiuGlobalTransfer.SatTw
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN SatakeCount
open SatakeData.Descent Parabolic
set_option maxHeartbeats 6000000
noncomputable section
variable {K E k : Type} [Field K] [Field E] [Field k] {n r q : ℕ}
  (P : PlaceData K E n) {w : Fin n → Lattice r} (hd : P.Diagonals w) (t : P.Fˣ)

def embed : Spherical.Xi w P.σ →* P.H :=
  MonoidHom.mk' (fun i => P.torEl hd t ⟨i.toAdd.val,i.toAdd.property⟩) (by
    intro i j
    apply Subtype.ext
    apply Units.ext
    change (element P.F w (i.toAdd.val+j.toAdd.val) t).val =
      (element P.F w i.toAdd.val t).val * (element P.F w j.toAdd.val t).val
    unfold element diagUnit
    dsimp only
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    simp [SatakeData.grade,pair_right_add,zpow_add])

theorem stageTrivial (p : ℕ) [Fact p.Prime] [CharP E p] (ψ : P.H →* ℂˣ)
    (tor : ∀ x : P.H, ∀ m : ℕ, 0 < m → x^m=1 → ψ x=1)
    (v : Fin n → ℤ) (x : P.H) (hx : x ∈ stages P.H v 1) : ψ x=1 := by
  let : Algebra (ZMod p) E := ZMod.algebra _ _
  let ρ := (Units.coeHom _).comp P.H.subtype
  have hi : Function.Injective ρ := fun _ _ e => Subtype.ext (Units.ext e)
  have hu := commonAverage ρ v hi p
  have h : Radical v (ρ x) := by
    intro i j hij
    rw [Matrix.one_apply]
    exact (tri_stage.mpr hx) i j hij
  obtain ⟨m,hm,e⟩ := torsionOfAverage hu x h
  exact tor x m hm e
end
end LiuGlobalTransfer.SatTw
