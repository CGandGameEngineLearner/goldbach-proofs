import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxShear

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

-- Integral descent from SurfaceDigitLength.SecProof with triangular congruences.
lemma desc_hyp {T : ℤ} (B : R.Large T) :
    DescHyp (R.D.K.eval T) (R.D.a.eval T) (R.D.b.eval T) (R.D.c.eval T) (R.D.S.eval T) R.M (seedAt R.D T)
      ![R.D.α.eval T, R.D.β.eval T, R.D.γ.eval T] := by
  rw [seedAt_val]
  have h1 := R.good.α_pos T; have h2 := R.good.β_pos T; have h3 := R.good.γ_pos T; have h4 := R.good.S_pos T
  have dS : ∀ {p : ℤ[X]}, R.D.S ^ 2 ∣ p → R.D.S.eval T ∣ p.eval T := fun h =>
    Polynomial.eval_dvd ((dvd_pow_self R.D.S two_ne_zero).trans h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp <;> omega
  · simpa [P0, L1] using B.base.d1
  · simpa [P0] using B.base.d2
  · simpa [P0] using B.base.d3
  · simpa [P0, L1] using B.base.d4
  · simpa [P0, L1] using B.base.d5
  · exact_mod_cast R.Mpos
  · simpa using dS R.good.cong_K
  · simpa using dS R.good.cong_a
  · simpa using dS R.good.cong_b
  · simpa using dS R.good.cong_c
  · intro j; fin_cases j <;> simp <;> omega
  · intro j; fin_cases j
    · simpa using B.cα
    · simpa using B.cβ
    · simpa using B.cγ


set_option maxHeartbeats 950000 in
theorem linked {c r e : ℕ} {T : ℤ} {p : Pt} (B : R.Large T)
    (h0 : (R.sys c r).cval T e p = 0) :
    ∃ w : Word, Reduced w ∧ (R.sys c r).link T e w p := by
  let x := p 0
  let y := p 1
  let z := p 2 - R.shift T e p
  set u := R.D.α.eval T + R.D.cX.eval T * x with hu
  set v := R.D.β.eval T + R.B1.eval T * x + R.D.cY.eval T * y with hv
  set w' := R.W0.eval T + R.We.eval T * e + R.Wx.eval T * x + R.Wy.eval T * y + R.Wz.eval T * z with hw'
  have h0 : Gp (R.M:ℤ) (R.D.K.eval T) (R.D.a.eval T) (R.D.b.eval T) (R.D.c.eval T) (R.D.κ.eval T) u v w' = 0 := by
    simp only [Sys.cval,sys,eval_sub,eval_mul] at h0
    rw [hu,hv,hw']
    simp only [x,y,z,shift]
    convert h0 using 2
    ring
  have hM0 : (R.M : ℤ) ≠ 0 := by exact_mod_cast R.Mpos.ne'
  have hMq : (R.M : ℚ) ≠ 0 := by exact_mod_cast R.Mpos.ne'
  -- integrality of the third coordinate
  set rq : ℚ := (w' : ℚ) / R.M with hrq
  have hr : (R.M : ℚ) * rq = w' := by rw [hrq]; field_simp
  have hq : rq ^ 2 - (((R.D.K.eval T * u * v + R.D.c.eval T : ℤ)) : ℚ) * rq
      + ((u ^ 2 + v ^ 2 - R.D.a.eval T * u - R.D.b.eval T * v - R.D.κ.eval T : ℤ) : ℚ) = 0 := by
    have h1 := congrArg (Int.castRingHom ℚ) h0
    rw [Gp_map, map_zero] at h1
    simp only [eq_intCast, Int.cast_natCast] at h1
    rw [← hr, Gp_cub] at h1
    have h2 : cub ((R.D.K.eval T : ℤ) : ℚ) ((R.D.a.eval T : ℤ) : ℚ) ((R.D.b.eval T : ℤ) : ℚ)
        ((R.D.c.eval T : ℤ) : ℚ) ![(u : ℚ), (v : ℚ), rq] - ((R.D.κ.eval T : ℤ) : ℚ) = 0 := by
      have := mul_eq_zero.mp h1
      rcases this with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hMq
      · exact h
    simp [cub] at h2
    push_cast
    linear_combination h2
  obtain ⟨n, hn⟩ := int_root hq
  have hwn : w' = R.M * n := by
    have : ((w' : ℤ) : ℚ) = ((R.M * n : ℤ) : ℚ) := by push_cast; rw [← hr, hn]
    exact_mod_cast this
  -- the integer point
  have hcub : cub (R.D.K.eval T) (R.D.a.eval T) (R.D.b.eval T) (R.D.c.eval T) ![u, v, n] =
      cub (R.D.K.eval T) (R.D.a.eval T) (R.D.b.eval T) (R.D.c.eval T) (seedAt R.D T) := by
    rw [hwn, Gp_cub] at h0
    have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hM0)
    rw [← kappa_eval]; linarith

  have hS : R.D.S.eval T ∣ R.D.cX.eval T := Polynomial.eval_dvd R.good.cong_fwd.1
  have hS' : R.D.S.eval T ∣ R.D.cY.eval T := Polynomial.eval_dvd R.good.cong_fwd.2.1
  have hcong : Cong (R.D.S.eval T) R.M ![R.D.α.eval T, R.D.β.eval T, R.D.γ.eval T] ![u,v,n] := by
    intro j;fin_cases j
    · show R.D.S.eval T ∣ (R.M:ℤ) * (u - R.D.α.eval T)
      rw [hu,add_sub_cancel_left]
      exact (hS.mul_right _).mul_left _
    · show R.D.S.eval T ∣ (R.M:ℤ) * (v - R.D.β.eval T)
      rw [hv,add_assoc,add_sub_cancel_left,B1,eval_mul]
      exact (dvd_add ((hS.mul_right _).mul_right _) (hS'.mul_right _)).mul_left _
    · show R.D.S.eval T ∣ (R.M:ℤ) * (n - R.D.γ.eval T)
      rw [mul_sub,← hwn,hw',W0,We,Wx,Wy,Wz,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,eval_mul,eval_mul,
        eval_natCast]
      rw [show (R.M:ℤ)*R.D.γ.eval T + R.D.S.eval T*R.g0.eval T +
          R.D.S.eval T*R.ge.eval T*e + R.D.cX.eval T*(R.gx+R.gy*R.L).eval T*x +
          R.D.cY.eval T*R.gy.eval T*y + R.D.S.eval T*R.H.eval T*z - (R.M:ℤ)*R.D.γ.eval T =
          R.D.S.eval T*(R.g0.eval T+R.ge.eval T*e+R.H.eval T*z) +
          R.D.cX.eval T*((R.gx+R.gy*R.L).eval T*x) + R.D.cY.eval T*(R.gy.eval T*y) by ring]
      exact dvd_add (dvd_add (dvd_mul_right _ _) (hS.mul_right _)) (hS'.mul_right _)
  have hscong : Cong (R.D.S.eval T) R.M ![R.D.α.eval T, R.D.β.eval T, R.D.γ.eval T] (seedAt R.D T) := by
    rw [seedAt_val]
    intro j; fin_cases j
    · simp
    · simp
    · simp [eval_add]
  obtain ⟨w, hred, hpt⟩ := descent (R.desc_hyp B) hscong ![u, v, n] hcub hcong
  have hpt' : ∀ j, ![u, v, n] j = orbAt R.D w T j := fun j => congrFun hpt j

  refine ⟨w,hred,(R.link_iff c r).mpr ⟨hpt' 0,hpt' 1,?_⟩⟩
  change w' = _
  rw [hwn,← hpt' 2];rfl

lemma value_iff (c r b e : ℕ) (t : ℤ) (p : Pt) :
    (R.sys c r).val b e t p = 0 ↔ (R.sys c r).solves b e t p := by
  rw [Sys.value_eval]
  constructor
  · exact R.linked (R.size c r b e t)
  rintro ⟨w,_,hw⟩
  exact (R.sys c r).ev_link hw

end Tilt

end
end SFD
