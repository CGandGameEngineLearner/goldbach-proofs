import Mathlib
import Conjectures.CenterManuscripts.MazurRemainingOrders.NIsogeny

/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

namespace MazurTorsion.Kubert

/- In primitive coordinates the cubic m³ − 8m²n + 5mn² + n³ is
   odd and mn(m−n) is even. Thus the Fricke parameter cannot agree
   with a level seven parameter of a rational marked point. -/
private lemma homogeneous_pair (d : ℚ) :
    ∃ a b : ℤ, ∃ t : ℚ, t ≠ 0 ∧ (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 0 ∧
      (a : ℚ) = (d^3 - 8*d^2 + 5*d + 1)*t ∧ (b : ℚ) = d*(d-1)*t := by
  let m := d.num
  let n := (d.den : ℤ)
  have hmn : IsCoprime m n := Rat.isCoprime_num_den d
  have hn : (n : ℚ) ≠ 0 := by dsimp [n]; exact_mod_cast d.den_ne_zero
  have hd : d = (m : ℚ) / n := by simpa [m,n] using d.num_div_den.symm
  have hnon : (m : ZMod 2) ≠ 0 ∨ (n : ZMod 2) ≠ 0 := by
    by_contra! hzero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have : IsUnit (2 : ℤ) := hmn.isUnit_of_dvd' hzero.1 hzero.2
    norm_num [Int.isUnit_iff] at this
  have hpar : ∀ u v : ZMod 2, (u ≠ 0 ∨ v ≠ 0) →
      u^3 - 8*u^2*v + 5*u*v^2 + v^3 = 1 ∧ u*(u-v)*v = 0 := by decide
  refine ⟨m^3 - 8*m^2*n + 5*m*n^2 + n^3, m*(m-n)*n, (n : ℚ)^3, pow_ne_zero _ hn, ?_, ?_, ?_, ?_⟩
  · push_cast
    exact (hpar _ _ hnon).1
  · push_cast
    exact (hpar _ _ hnon).2
  · push_cast
    rw [hd]
    field_simp
  · push_cast
    rw [hd]
    field_simp

theorem fricke_ne_tate (d e : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    orderSevenFrickeParameter d ≠
      49 * e * (e - 1) / (e^3 - 8*e^2 + 5*e + 1) := by
  obtain ⟨a,b,t,_,ha,hb,haq,hbq⟩ := homogeneous_pair d
  obtain ⟨c,f,u,_,hc,hf,hcq,hfq⟩ := homogeneous_pair e
  have he : e^3 - 8*e^2 + 5*e + 1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hcq
    have hc0 : c = 0 := by exact_mod_cast hcq
    rw [hc0, Int.cast_zero] at hc
    exact zero_ne_one hc
  intro h
  unfold orderSevenFrickeParameter at h
  have hcross := (div_eq_div_iff (mul_ne_zero hd0 (sub_ne_zero.mpr hd1)) he).mp h
  have hq : (a : ℚ)*c = 49*b*f := by
    rw [haq,hcq,hbq,hfq]
    linear_combination (t*u) * hcross
  have hi : a*c = 49*b*f := by exact_mod_cast hq
  have hz := congrArg (fun z : ℤ ↦ (z : ZMod 2)) hi
  push_cast at hz
  rw [ha,hc,hb,hf] at hz
  norm_num at hz

theorem fricke_ne_residual (d x y : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    orderSevenFrickeParameter d ≠ orderSevenResidualHauptmodul d x y :=
  fricke_ne_tate d (pointTateParameter (orderSevenQuotient d)
    (orderSevenVeluX d x) (orderSevenVeluY d x y)) hd0 hd1

end MazurTorsion.Kubert
