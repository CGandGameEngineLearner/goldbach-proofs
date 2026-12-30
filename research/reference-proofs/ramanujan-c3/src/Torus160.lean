import Detect160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

abbrev SatTorus (r : ℕ) := Fin r → ℂˣ
def coords (x : SatTorus r) : SpaceVec r := fun i => x i
def dualStar (x : SatTorus r) : SatTorus r := fun i => star (x i)⁻¹

theorem coords_embedding : IsEmbedding (coords (r := r)) :=
  IsEmbedding.piMap fun _ => Units.isEmbedding_val₀

theorem star_cont : Continuous (dualStar (r := r)) := by
  unfold dualStar
  fun_prop

theorem unitary_iff (x : SatTorus r) :
    dualStar x = x ↔ ∀ i, ‖(x i : ℂ)‖ = 1 := by
  constructor
  · intro e i
    have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (congrFun e i)
    change ‖(↑(star (x i)⁻¹) : ℂ)‖ = _ at h
    simp only [Units.coe_star,Units.val_inv_eq_inv_val,norm_star,norm_inv] at h
    have hp := norm_pos_iff.mpr (x i).ne_zero
    have hs := inv_mul_cancel₀ hp.ne'
    rw [h] at hs
    nlinarith
  · intro h
    funext i
    apply Units.ext
    change (↑(star (x i)⁻¹) : ℂ) = _
    rw [Units.coe_star,Units.val_inv_eq_inv_val,star_inv₀]
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num

#print axioms unitary_iff
#print axioms coords_embedding
#print axioms star_cont
