import OppositePair
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

namespace Pair
variable (p : Pair T a)

theorem scale_action (z : Kˣ) (t : SplitPoints r K) :
    T.t t * p.ρ (scale z) * (T.t t)⁻¹ = p.ρ (scale z) := by
  let g := (MulAut.conj (T.t t)).toMonoidHom
  have hf (w : Kˣ) : g (p.ρ (flip w)) = p.ρ (flip (wtEval a t * w)) := p.flip_action t w
  change g (p.ρ (scale z)) = _
  apply mul_right_cancel (b := g (p.ρ (flip 1)))
  rw [← map_mul,← map_mul,scale_flip,hf,hf,← map_mul,scale_flip,mul_one,mul_one,mul_comm]

theorem scale_inside (z : Kˣ) : p.ρ (scale z) ∈ T.t.range := by
  apply T.maximal
  · rw [show scale z = flip z * (flip 1)⁻¹ from by
      rw [eq_mul_inv_iff_mul_eq,scale_flip,mul_one],map_mul,map_inv]
    exact J.mul_mem (p.flip_inside _) (J.inv_mem (p.flip_inside _))
  intro t
  exact (mul_inv_eq_iff_eq_mul.mp (p.scale_action z t)).symm
end Pair
