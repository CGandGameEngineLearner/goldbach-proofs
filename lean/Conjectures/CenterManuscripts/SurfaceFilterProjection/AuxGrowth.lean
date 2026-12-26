import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxShear

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

variable {c r e : ℕ} {w : Word} {T : ℤ} {p : Pt}

lemma pos_piece {m a : ℤ} (hm : 2 ≤ m) (ha : 2 * |a| ≤ m) : 1 ≤ m-a := by
  have := le_abs_self a;omega

/- The shift is measured on the actual first and second orbit coordinates.
Both are positive on reduced words even if the read-out coordinates are not. -/
set_option maxHeartbeats 650000 in
lemma growth (B : R.Large T) (hr : Reduced w) (hp : (R.sys c r).link T e w p) :
    1 ≤ p 2 ∧ T ^ w.length ≤ T ^ R.lenCost * p 2 := by
  have h := forward_growth _ _ _ _ _ (gh R.good T) w hr
  have hv : ∀ i, 1 ≤ orbAt R.D w T i := h.1
  have ht := B.base.T2
  have hz := B.pZ
  have htd : 2 ≤ T^R.d * R.Wz.eval T :=
    (ht.trans (le_self_pow₀ (by omega) (by unfold d;omega))).trans
      (le_mul_of_one_le_right (by positivity) (by omega))
  have hM : 1 ≤ (R.M:ℤ) := by exact_mod_cast R.Mpos
  have h0 := pos_piece htd B.s0
  have he := mul_nonneg (show 0 ≤ T^R.d * R.Wz.eval T - R.We.eval T from
    le_trans (by decide) (pos_piece htd B.se)) (Int.natCast_nonneg e)
  have h1 := le_mul_of_one_le_left (show 0 ≤ orbAt R.D w T 0 by have := hv 0;omega)
    (pos_piece htd B.sx)
  have h2 := le_mul_of_one_le_left (show 0 ≤ orbAt R.D w T 1 by have := hv 1;omega)
    (pos_piece htd B.sy)
  have h3 := le_mul_of_one_le_left (show 0 ≤ orbAt R.D w T 2 by have := hv 2;omega) hM
  have hpos (i : I) : orbAt R.D w T i ≤ R.Wz.eval T * p 2 := by
    have := R.key hp
    have a := hv 0;have b := hv 1;have c := hv 2
    rcases (by decide : ∀ i : I, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> omega
  have hlen : T^w.length ≤ R.Wz.eval T * p 2 := by
    cases w with
    | nil =>
      rw [List.length_nil,pow_zero]
      exact (hv 0).trans (hpos 0)
    | cons i u =>
      have hh := (h.2 i u rfl).2.2
      rw [Ks_eq] at hh
      exact (pow_le_pow_left₀ (by omega) B.base.Ks _).trans (hh.trans (hpos i))
  have hp2 : 1 ≤ p 2 := by
    have h1 := (hv 0).trans (hpos 0)
    by_contra! hx
    have := mul_nonpos_of_nonneg_of_nonpos hz.le (show p 2 ≤ 0 by omega)
    omega
  exact ⟨hp2,hlen.trans (mul_le_mul_of_nonneg_right B.uZ (by omega))⟩

end Tilt

end
end SFD
