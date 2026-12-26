import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltInterface

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {f s a : K[X]} {j m k : ℕ} {u L p : K[X][X]} {t z b d n x y : R}

omit [IsDomain R] in
lemma map_aeval {B : Type*} [CommRing B] (g : R →+* B) (ht : g t = g z) (A : K[X]) :
    g (aeval t A) = g (aeval z A) := by
  rw [aeval_def,aeval_def,hom_eval₂,hom_eval₂,ht]

omit [IsDomain R] in
lemma map_val {B : Type*} [CommRing B] (g : R →+* B) (ht : g t = g z)
    (hn : g n = g x) (u : K[X][X]) :
    g (val t n u) = g (val z x u) := by
  have he : g.comp (aeval t : K[X] →ₐ[K] R).toRingHom =
      g.comp (aeval z : K[X] →ₐ[K] R).toRingHom := RingHom.ext (fun _ => map_aeval g ht _)
  rw [val,val,hom_eval₂,hom_eval₂,he,hn]

lemma Reflects.power (h : Reflects t f) {A : K[X]} (hm : aeval t f ^ m ∣ aeval t A) :
    f^m ∣ A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    obtain ⟨q,rfl⟩ := h.2 A ((dvd_pow_self _ (Nat.succ_ne_zero m)).trans hm)
    rw [pow_succ',map_mul,mul_dvd_mul_iff_left h.1] at hm
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hm)

lemma Reflects.extract (h : Reflects t f) {A : K[X]} (he : aeval t A = aeval t f ^ m * d) :
    ∃ D : K[X], A = f^m * D ∧ aeval t D = d := by
  obtain ⟨D,hD⟩ := h.power (A:=A) (m:=m) ⟨d,he⟩
  refine ⟨D,hD,?_⟩
  rw [hD,map_mul,map_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero _ h.1) he

def Slope (f : K[X]) (j : ℕ) (u : K[X][X]) (s : K[X]) :=
  ∀ A : K[X], ∃ P : K[X][X],
    u = C (u.eval A) + C (f^j) * (X - C A) * (C s + C f * P)

lemma Shape.slope (h : Shape f j u) :
    ∃ s : K[X], u.coeff 1 = f^j*s ∧ Slope f j u s := by
  obtain ⟨s,hs⟩ := h.1
  have hdiv : C (f^(j+1)) ∣ u - C (u.coeff 0) - C (u.coeff 1)*X := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rcases i with _|_|i
    · simp
    · simp
    simpa [coeff_sub,coeff_C,coeff_C_mul_X] using h.2 (i+2) (by omega)
  obtain ⟨P,hP⟩ := hdiv
  have hu : u = C (u.coeff 0) + C (f^j*s) * X + C (f^(j+1)) * P := by
    rw [← hP,← hs];ring
  refine ⟨s,hs,?_⟩
  intro A
  have hp : X-C A ∣ P-C (P.eval A) := by rw [dvd_iff_isRoot,IsRoot.def];simp
  obtain ⟨Q,hQ⟩ := hp
  refine ⟨Q,?_⟩
  have hA : C (u.eval A) = C (u.coeff 0) + C (f^j*s)*C A + C (f^(j+1))*C (P.eval A) := by
    conv => lhs; rw [hu]
    simp
  rw [hA]
  conv => lhs;rw [hu]
  rw [pow_succ,map_mul,map_mul]
  linear_combination C (f^j) * C f * hQ

def near (t : R) (A f : K[X]) (m : ℕ) (b : R) := aeval t A + aeval t f^m*b

omit [IsDomain R] in
lemma Slope.expand (h : Slope f j u s) (A : K[X]) (m : ℕ) :
    ∃ P : K[X][X], ∀ x b : R,
      val x (near x A f m b) u = aeval x (u.eval A) +
        aeval x f ^ (j+m) * b * (aeval x s + aeval x f * val x (near x A f m b) P) := by
  obtain ⟨P,hP⟩ := h A
  refine ⟨P,?_⟩
  intro x b
  conv => lhs; rw [hP]
  have H (p : K[X]) : (aeval x : K[X] →ₐ[K] R).toRingHom p = aeval x p := rfl
  simp only [val,near,eval₂_add,eval₂_mul,eval₂_C,eval₂_sub,eval₂_X,H]
  simp only [map_pow]
  rw [pow_add]
  ring

end
end SFD.Alt
