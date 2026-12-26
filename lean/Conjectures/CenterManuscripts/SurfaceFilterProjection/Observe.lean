import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Iterate

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

variable (K : Type*) [Field K] [CharZero K] {D : Type*} [CommRing D] [Algebra K D]

lemma bin_eval (φ : D →+* A.R) (n : A.I → ℕ) (d : ℕ) :
    (binom K D d).eval₂ φ (A.natZ n) = A.natZ (fun k => (n k).choose d) := by
  rw [binom,eval₂_mul,eval₂_C,eval₂_eq_eval_map,descPochhammer_map,
    descPochhammer_eval_eq_prod_range,A.germ_binom,← mul_assoc]
  have h : (d.factorial:K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  rw [← map_natCast φ d.factorial,← map_mul,← map_natCast (algebraMap K D) d.factorial,
    ← map_mul,inv_mul_cancel₀ h,map_one,map_one,one_mul]

lemma observe (t : A.I → ℤ) (a u : A.I → Word) (i j : Fin 3) (n : A.I → ℕ)
    (φ : D →+* A.R) (x : A.R) (hx : A.π S.G t x = A.π S.G t (A.natZ n))
    (U N V : Mat D)
    (hu : (A.π S.G t).mapMatrix (φ.mapMatrix U) = (A.π S.G t).mapMatrix (A.mw S.G t a))
    (hv : (A.π S.G t).mapMatrix (φ.mapMatrix V) = (A.π S.G t).mapMatrix (A.mw S.G t u))
    (hn : φ.mapMatrix N = (atP (A.zz t)).mapMatrix (loopM S.G i j)) :
    (A.π S.G t).mapMatrix ((windowR K S.G.m U N V).map (Polynomial.eval₂ φ x)) =
      (A.π S.G t).mapMatrix (A.mw S.G t (fun k => a k ++ alt i j (2*n k) ++ u k)) := by
  apply Matrix.ext;intro r s
  change A.π S.G t ((windowR K S.G.m U N V r s).eval₂ φ x) = A.π S.G t _
  rw [A.repeated S]
  have he (p : D[X]) : A.π S.G t (p.eval₂ φ x) = A.π S.G t (p.eval₂ φ (A.natZ n)) := by
    rw [hom_eval₂,hom_eval₂,hx]
  rw [he]
  simp only [windowR,Matrix.of_apply,eval₂_finsetSum,eval₂_mul,eval₂_C,A.bin_eval K,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul,map_mul]
  congr 1
  change (A.π S.G t).mapMatrix (φ.mapMatrix (U*N^d*V)) r s =
    (A.π S.G t).mapMatrix (A.mw S.G t a * _ ^ d * A.mw S.G t u) r s
  simp only [map_mul,map_pow,hn,hu,hv]


end Frame

end
end SFP
