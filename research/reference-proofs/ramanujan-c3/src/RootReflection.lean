import RootScale
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

namespace Pair
variable (p : Pair T a)

def diagonal (z : Kˣ) : SplitPoints r K := (p.scale_inside z).choose

theorem diagonal_spec (z : Kˣ) : T.t (p.diagonal z) = p.ρ (scale z) :=
  (p.scale_inside z).choose_spec

theorem diagonal_one : p.diagonal 1 = 1 := by
  apply T.injective
  rw [p.diagonal_spec,map_one,show scale (1 : Kˣ) = 1 by
    apply mul_right_cancel (b := flip 1)
    rw [scale_flip,one_mul,one_mul],map_one]

theorem diagonal_weight (z : Kˣ) : wtEval a (p.diagonal z) = z ^ 2 := by
  have e := p.pos.2.2.2.2.2.2 (p.diagonal z) 1
  dsimp only at e
  rw [mul_one,p.diagonal_spec,← map_mul,scale_up,mul_one,map_mul,mul_inv_cancel_right] at e
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact p.faithful_up e.symm

theorem reflect (t : SplitPoints r K) :
    p.ρ (flip 1) * T.t t * (p.ρ (flip 1))⁻¹ =
    T.t (t / p.diagonal (wtEval a t)) := by
  have e := p.flip_action t 1
  rw [← scale_flip,map_mul] at e
  have h := mul_inv_eq_iff_eq_mul.mp e
  rw [map_div,p.diagonal_spec]
  have hc := mul_inv_eq_iff_eq_mul.mp (p.scale_action (wtEval a t) t)
  rw [mul_inv_eq_iff_eq_mul]
  calc
    _ = (p.ρ (scale (wtEval a t)))⁻¹ * (T.t t * p.ρ (flip 1)) := by rw [h]; group
    _ = _ := by rw [← mul_assoc,← (Commute.inv_right hc).eq,div_eq_mul_inv]

end Pair
