import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxMonotone
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxDescent

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

variable {W : ℕ → Prop} {c r b e : ℕ} {p : Pt} {w : Word}

lemma digit_length (hb : 2 ≤ b) (hr : Reduced w)
    (hp : (R.sys c r).link (R.T c r b e (dig b (p 2))) e w p) :
    w.length ≤ R.lenCost + dig b (p 2) := by
  let t := dig b (p 2)
  let U := R.T c r b e t
  have ht : 2 ≤ U := (R.size c r b e t).base.T2
  have hb' : (b:ℤ) ≤ U :=
    (le_add_of_nonneg_right (by positivity : (0:ℤ) ≤ R.C c r)).trans (Tv_ge _ _ _ _ _)
  obtain ⟨hz,hw⟩ := R.growth (R.size c r b e t) hr hp
  apply (pow_le_pow_iff_right₀ (by omega : 1 < U)).mp
  rw [pow_add]
  exact hw.trans (mul_le_mul_of_nonneg_left ((lt_pow_dig hb hz).le.trans
    (pow_le_pow_left₀ (by positivity) hb' _)) (by positivity))

-- As in SurfaceFilterBarrier.Digit.lift_digit.
lemma crossing_bound {t : ℕ} (hb : 2 ≤ b) (hlen : w.length ≤ R.lenCost+t) :
    (c:ℤ)*(1+e+(w.length:ℤ))^r < R.T c r b e t := by
  let u := R.T c r b e t
  by_contra! hh
  let v : ℤ := 1+e+(t:ℤ)^2
  have hv : 1 ≤ v := by unfold v; nlinarith [Int.natCast_nonneg e]
  have h1 : (1:ℤ)+e+w.length ≤ (1+R.lenCost)*v := by
    have h1 : (w.length:ℤ) ≤ R.lenCost + t := by exact_mod_cast hlen
    have h2 : (R.lenCost:ℤ) ≤ R.lenCost*v := le_mul_of_one_le_right (by positivity) hv
    have h3 : (t:ℤ) ≤ (t:ℤ)^2 := by rcases Nat.eq_zero_or_pos t with h|h; simp [h]; exact le_self_pow₀ (by omega) (by decide)
    unfold v at *; nlinarith
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 r)
    (Int.natCast_nonneg c)
  rw [mul_pow,← mul_assoc] at h2
  have h3 : (c:ℤ)*(1+(R.lenCost:ℤ))^r ≤ (R.C c r) := by unfold C;push_cast;omega
  have h4 := mul_le_mul h3 (pow_le_pow_right₀ hv (Nat.le_succ r))
    (by positivity) (Int.natCast_nonneg _)
  have h5 : u ≤ ((R.C c r):ℤ)*v^(R.A r) := hh.trans (h2.trans h4)
  change (b:ℤ)+(R.C c r)*v^(R.A r) ≤ _ at h5
  omega


lemma positive (hc : R.Complete W) (c r : ℕ) (hb : 2 ≤ b) (he : W e) :
    ∃ p : Pt, (R.sys c r).solves b e (dig b (p 2)) p := by
  let S := R.sys c r
  have hcomp : ∀ Mt : ℕ, ∃ (x y z : ℤ → ℤ) (k j : ℕ), ∀ T : ℤ, (R.t0:ℤ) ≤ T →
      evP S.P T e (x T) (y T) (z T) = 0 ∧ T ^ Mt ≤ z T ∧ z T ≤ z (T+1) ∧
        z T ≤ (k:ℤ) * T ^ j := by
    intro Mt
    obtain ⟨w,f,hr,hlen,hf⟩ := hc e he (Mt+R.lenCost)
    let g := R.pushPoly e f
    let p (T : ℤ) : Pt := fun i => (g i).eval T
    have hp : ∀ T, S.link T e w (p T) := R.push_word c r hf
    refine ⟨fun T => p T 0,fun T => p T 1,fun T => p T 2,
      (cB (g 2)).toNat,(g 2).natDegree,?_⟩
    intro T hT
    have B := R.big hT
    have B' := R.big (T:=T+1) (by omega)
    have hT2 := B.base.T2
    refine ⟨(S.evP_eval T e (p T)).trans (S.ev_link (hp T)),?_,
      R.mono_at B B' hr (hp T) (hp (T+1)),?_⟩
    · have h1 : T ^ (Mt+R.lenCost) ≤ T ^ w.length := pow_le_pow_right₀ (by omega) hlen
      rw [Nat.add_comm,pow_add] at h1
      exact le_of_mul_le_mul_left (h1.trans (R.growth B hr (hp T)).2) (pow_pos (by omega) _)
    have h1 := abs_eval_le (g 2) T (by omega)
    rw [Int.toNat_of_nonneg (cB_nonneg _)]
    exact (le_abs_self _).trans h1
  obtain ⟨x,y,z,_,h⟩ := complete_digit (r:=R.A r) (R.leC c r) e b hb hcomp R.t2 0
  let p : Pt := ![x,y,z]
  exact ⟨p,R.linked (R.size c r b e (dig b z)) ((S.evP_eval _ e p).symm.trans h)⟩

lemma digits (hs : R.Sound W c r) (hc : R.Complete W) (hb : 2 ≤ b) (e : ℕ) :
    W e ↔ ∃ p : Pt, (R.sys c r).solves b e (dig b (p 2)) p := by
  refine ⟨R.positive hc c r hb,?_⟩
  rintro ⟨p,w,hr,hp⟩
  exact hs hr (R.crossing_bound hb (R.digit_length hb hr hp)) ((R.link_iff c r).mp hp)

end Tilt

end
end SFD
