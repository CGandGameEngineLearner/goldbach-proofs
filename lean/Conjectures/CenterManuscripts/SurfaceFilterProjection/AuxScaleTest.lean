import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltTransport
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCorrectionBase

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {f s a : K[X]} {j m k : ℕ} {u L p : K[X][X]} {t z b d n x y : R}

variable {g h r q : K[X]}

omit [IsDomain R] in
lemma scale_test (t x y : R) (hr : f ∣ r*g-1) (hq : f ∣ q*h-1) (a : K[X]) (p : K[X][X]) :
    aeval t f ∣ aeval t (a*q) * (aeval t h*y) +
      val t (aeval t g*x) (p.comp (C r * X)) ↔
    aeval t f ∣ aeval t a * y + val t x p := by
  let J := Ideal.span ({aeval t f} : Set R)
  let φ := Ideal.Quotient.mk J
  have inv {u v : K[X]} (hu : f ∣ u*v-1) :
      φ (aeval t u)*φ (aeval t v) = 1 := by
    have hh := map_dvd (aeval t) hu
    rw [map_sub,map_mul,map_one] at hh
    rw [← map_mul,← map_one φ]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hh)
  have hv : val t (aeval t g*x) (p.comp (C r*X)) = val t (aeval t r*(aeval t g*x)) p := by
    rw [val,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X];rfl
  have hx : φ (aeval t r*(aeval t g*x)) = φ x := by
    rw [map_mul,map_mul,← mul_assoc,inv hr,one_mul]
  have eq (x : R) : aeval t f ∣ x ↔ φ x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [hv,eq,eq,map_add,map_add,map_val φ (rfl : φ t = φ t) hx]
  simp only [map_mul]
  rw [mul_assoc (φ (aeval t a)),← mul_assoc (φ (aeval t q)),inv hq,one_mul]

omit [IsDomain R] in
lemma test_mod (t : R) (a : K[X]) (p : K[X][X]) {x' y' : R}
    (hx : aeval t f ∣ x'-x) (hy : aeval t f ∣ y'-y) (ht : aeval t f ∣ aeval t a*y+val t x p) :
    aeval t f ∣ aeval t a*y'+val t x' p := by
  have hp : x'-x ∣ val t x' p-val t x p := by
    rw [val,val,eval₂_eq_eval_map,eval₂_eq_eval_map]
    exact eval_dvd _
  convert dvd_add ht (dvd_add (hy.mul_left (aeval t a)) (hx.trans hp)) using 1;ring

omit [IsDomain R] in
lemma val_mod (t : R) {n n' : R} (p : K[X][X]) : n'-n ∣ val t n' p-val t n p := by
  rw [val,val,eval₂_eq_eval_map,eval₂_eq_eval_map]
  exact eval_dvd _

omit [IsDomain R] in
lemma Solution.shift {n' : R} (h : Solution f k u L a p t n x y)
    (h' : aeval t f^(k+2) ∣ n'-n) :
    ∃ x' y', Solution f k u L a p t n' x' y' := by
  obtain ⟨hu,hL,hp⟩ := h
  obtain ⟨v,hv⟩ := h'.trans (val_mod t u)
  obtain ⟨w,hw⟩ := h'.trans (val_mod t L)
  refine ⟨x+aeval t f^2*v,y+aeval t f*w,?_,?_,?_⟩
  · rw [hu,pow_add] at hv;linear_combination hv
  · rw [hL,pow_succ _ (k+1)] at hw;linear_combination hw
  exact test_mod _ _ _ (by simp [pow_two,mul_assoc]) (by simp) hp

end
end SFD.Alt
