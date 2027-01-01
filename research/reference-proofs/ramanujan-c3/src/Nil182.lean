import Full181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable (φ : Polynomial k →+* R) {n : ℕ} (hn : φ Polynomial.X ^ n = 0)

include hn in
theorem truncated (p : Polynomial k) : φ ((p : PowerSeries k).trunc n) = φ p := by
  have h : Polynomial.X^n ∣ (p : PowerSeries k).trunc n - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    rw [Polynomial.coeff_sub,coeff_trunc,ite_eq_left hd,Polynomial.coeff_coe,sub_self]
  obtain ⟨q,hq⟩ := h
  rw [← sub_eq_zero,← map_sub,hq,map_mul,map_pow,hn,zero_mul]

def nilEval (hn : φ Polynomial.X ^ n = 0) : PowerSeries k →+* R where
  toFun x := φ (x.trunc n)
  map_zero' := by simp
  map_one' := by simpa using truncated φ hn 1
  map_add' x y := by rw [map_add,map_add]
  map_mul' x y := by
    have h := truncated φ hn (x.trunc n * y.trunc n)
    rw [Polynomial.coe_mul,trunc_trunc_mul_trunc,map_mul φ] at h
    exact h
#print axioms nilEval
