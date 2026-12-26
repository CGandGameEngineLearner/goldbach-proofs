import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxScaleTest

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {f s a : K[X]} {j m k : ℕ} {u L p : K[X][X]} {t z b d n x y : R}

omit [IsDomain R] in
lemma C_eval (t : R) (u : K[X]) : C (aeval t u) = aeval (C t) u := by
  rw [aeval_def,hom_eval₂,aeval_def];rfl

omit [IsDomain R] in
lemma C_val (t n : R) (u : K[X][X]) : C (val t n u) = val (C t) (C n) u := by
  have he : C.comp (aeval t : K[X] →ₐ[K] R).toRingHom =
      (aeval (C t) : K[X] →ₐ[K] R[X]).toRingHom :=
    RingHom.ext fun _ => C_eval _ _
  rw [val,val,hom_eval₂,he]

omit [IsDomain R] in
lemma C_solution (h : Solution f k u L a p t n x y) :
    Solution f k u L a p (C t) (C n) (C x) (C y) := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [← C_val,h1,map_mul,map_pow,C_eval]
  · rw [← C_val,h2,map_mul,map_pow,C_eval]
  rw [← C_val,← C_eval,← C_eval,← map_mul,← map_add]
  exact map_dvd C h3

lemma aeval_X_ne (R : Type*) [CommRing R] [IsDomain R] [Algebra K R]
    (hf : Irreducible f) : aeval (X : R[X]) f ≠ 0 := by
  rw [← aeval_map_algebraMap R,aeval_X_left_apply]
  exact fun h => hf.ne_zero (map_injective _ (algebraMap K R).injective (h.trans (Polynomial.map_zero _).symm))

lemma inverse {g : K[X]} (h : IsCoprime f g) : ∃ q : K[X], f ∣ q*g-1 := by
  obtain ⟨s,t,hst⟩ := h
  exact ⟨t,-s,by linear_combination hst⟩

set_option maxHeartbeats 1000000 in
theorem transport_at {F g : K[X]} (hf : Irreducible f) (hk : j ≤ k)
    (ht : Reflects (C t) f) (hu : Shape f j u) (hL : Shape f j L)
    (hl : ¬ f^(j+1) ∣ L.coeff 1) (hF : F = f*g) (hg : ¬ f ∣ g)
    (hx : val t n u = aeval t F^k*x)
    (hy : val t n L = aeval t F^(k+1)*y)
    (hp : aeval t f ∣ aeval t a*y + val t x p) :
    ∃ n' : R[X], n'.eval t = n ∧ ∀ m : R[X], aeval X f^(k+2) ∣ m-n' →
      aeval X f^k ∣ val X m u ∧ aeval X f^(k+1) ∣ val X m L ∧
      ∀ x' y' : R[X], val X m u = aeval X F^k*x' → val X m L = aeval X F^(k+1)*y' →
        aeval X f ∣ aeval X a*y' + val X x' p := by
  have hc := hf.coprime_iff_not_dvd.mpr hg
  obtain ⟨r,hr⟩ := inverse (hc.pow_right (n:=k))
  obtain ⟨q,hq⟩ := inverse (hc.pow_right (n:=k+1))
  have h : Solution f k u L (a*q) (p.comp (C r*X)) t n (aeval t (g^k)*x)
      (aeval t (g^(k+1))*y) := by
    refine ⟨?_,?_,(scale_test t x y hr hq a p).mpr hp⟩
    · rw [hx,hF,map_mul,mul_pow,map_pow,mul_assoc]
    rw [hy,hF,map_mul,mul_pow,map_pow,mul_assoc]
  let J := RingHom.ker (evalRingHom t)
  have hJ : C t-X ∈ J := by rw [RingHom.mem_ker];simp
  obtain ⟨n',X',Y',h',hn',_,_⟩ := transport hf hk ht hJ hu hL hl (C_solution h)
  rw [RingHom.mem_ker] at hn'
  simp at hn'
  refine ⟨n',(sub_eq_zero.mp hn').symm,?_⟩
  intro m hm
  obtain ⟨s,v,hs,hv,hp'⟩ := h'.shift hm
  refine ⟨⟨s,hs⟩,⟨v,hv⟩,?_⟩
  intro x' y' hx' hy'
  have hn := aeval_X_ne R hf
  rw [hs,hF,map_mul,mul_pow,mul_assoc] at hx'
  rw [hv,hF,map_mul,mul_pow,mul_assoc] at hy'
  rw [mul_left_cancel₀ (pow_ne_zero k hn) hx',mul_left_cancel₀ (pow_ne_zero (k+1) hn) hy'] at hp'
  apply (scale_test X x' y' hr hq a p).mp
  rw [map_pow,map_pow]
  exact hp'

end
end SFD.Alt
