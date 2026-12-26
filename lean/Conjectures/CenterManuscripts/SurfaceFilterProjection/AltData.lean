import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.General

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)
open SFD.Alt
variable {K D : Type*} [Field K] [CharZero K] [CommRing D] [Algebra ℚ D] [Algebra K D]

lemma baseAt (K : Type*) [Field K] [Algebra K D] (t : D) (p : ℤ[X]) :
    aeval t (baseP K p) = atP t p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow, map_mul,map_pow]
    simp [baseP,atP]

lemma atX (p : ℤ[X]) : atP (X:D[X]) p = baseP D p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    simp [baseP,atP]
lemma baseX (K : Type*) [Field K] [Algebra K D] (p : ℤ[X]) :
    aeval (X:D[X]) (baseP K p) = baseP D p := by
  rw [baseAt]; exact atX _

lemma rationalAt (K : Type*) [Field K] [CharZero K] [Algebra K D] (t : D) (p : ℚ[X]) :
    aeval t (liftRat (baseP K) p) = liftRat (atP t) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,lift_C,lift_C]
    have he : aeval t (algebraMap ℚ K[X] a) = algebraMap ℚ D a := by
      exact DFunLike.congr_fun (Subsingleton.elim
        ((aeval t : K[X] →ₐ[K] D).toRingHom.comp (algebraMap ℚ K[X])) (algebraMap ℚ D)) a
    rw [he]
    simp [liftRat,baseP,atP]

lemma rationalX (K : Type*) [Field K] [CharZero K] [Algebra K D] (p : ℚ[X]) :
    aeval (X:D[X]) (liftRat (baseP K) p) = liftRat (baseP D) p := by
  rw [rationalAt]
  have he : atP (X:D[X]) = baseP D := RingHom.ext fun p => atX _
  rw [he]

def testK (i : Fin S.G.n) (d : K) : K[X][X] :=
  let a := fun j => liftRat (baseP K) (S.cfs P i j)
  C (a 0) + C (a 1) * C (C d) + C (a 2) * X + C (a 4) * X^2

lemma evalTestK (i : Fin S.G.n) (d : K) (t x y : D) :
    aeval t (liftRat (baseP K) (S.cfs P i 3))*y + val t x (S.testK P i d) =
    S.check P (atP t) i (algebraMap K D d) x y := by
  simp only [testK,SFD.Alt.val,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,aeval_C,check,checkAt,rationalAt]


lemma evalXK (i : Fin S.G.n) (d : K) (x y : D[X]) :
    aeval X (liftRat (baseP K) (S.cfs P i 3))*y + val X x (S.testK P i d) =
    S.check P (baseP D) i (C (algebraMap K D d)) x y := by
  rw [S.evalTestK P]
  have he : atP (X:D[X]) = baseP D := RingHom.ext fun p => atX _
  rw [he];rfl

lemma evalVal (u : K[X][X]) (t : D) (p : D[X]) :
    (val X p u).eval t = val t (p.eval t) u := by
  have he : (evalRingHom t).comp (aeval (X:D[X]) : K[X] →ₐ[K] D[X]).toRingHom =
      (aeval t : K[X] →ₐ[K] D).toRingHom := by
    ext x <;> simp [Polynomial.algebraMap_apply]
  change evalRingHom t _ = _
  rw [SFD.Alt.val,hom_eval₂,he]; rfl

end Chart

end
end SFP
