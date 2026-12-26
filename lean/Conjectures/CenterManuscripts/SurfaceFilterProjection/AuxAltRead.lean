import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltDigits

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {f s a : K[X]} {j m k : ℕ} {u L p : K[X][X]} {t z b d n x y : R}

variable {A D : K[X]} {P : K[X][X]} {δ : ℕ}

def read (A f : K[X]) (m δ : ℕ) (D s : K[X]) (P : K[X][X]) (t b : R) :=
  aeval t D + aeval t f^δ * b * (aeval t s + aeval t f * val t (near t A f m b) P)

lemma quotient (ht : Reflects t f) (h : Slope f j u s) (A : K[X]) (he : j+m = k+δ)
    (hu : val t (near t A f m b) u = aeval t f^k*x) :
    ∃ (D : K[X]) (P : K[X][X]),
      x = read A f m δ D s P t b ∧
      ∀ z c : R, val z (near z A f m c) u = aeval z f^k * read A f m δ D s P z c := by
  obtain ⟨P,hP⟩ := h.expand (R:=R) A m
  rw [hP,he,pow_add] at hu
  have he' : aeval t (u.eval A) = aeval t f^k *
      (x - aeval t f^δ*b*(aeval t s + aeval t f*val t (near t A f m b) P)) := by
    linear_combination hu
  obtain ⟨D,hD,hD'⟩ := ht.extract he'
  refine ⟨D,P,?_,?_⟩
  · rw [read,hD'];ring
  intro z c
  rw [hP,he,pow_add,hD,map_mul,map_pow,read];ring

omit [IsDomain R] in
lemma map_near {B : Type*} [CommRing B] (g : R →+* B) (ht : g t = g z)
    (hb : g b = g d) (A f : K[X]) (m : ℕ) :
    g (near t A f m b) = g (near z A f m d) := by
  simp only [near,map_add,map_mul,map_pow,map_aeval g ht,hb]

omit [IsDomain R] in
lemma map_read {B : Type*} [CommRing B] (g : R →+* B) (ht : g t = g z)
    (hb : g b = g d) (A f : K[X]) (m δ : ℕ) (D s : K[X]) (P : K[X][X]) :
    g (read A f m δ D s P t b) = g (read A f m δ D s P z d) := by
  simp only [read,map_add,map_mul,map_pow,map_aeval g ht,hb,map_val g ht (map_near g ht hb A f m)]

omit [IsDomain R] in
lemma test_rewrite (t b : R) (A f : K[X]) (m : ℕ) (U s L r : K[X]) (P Q : K[X][X])
    (a : K[X]) (p : K[X][X]) :
    aeval t f ∣ aeval t a * read A f m 0 L r Q t b + val t (read A f m 1 U s P t b) p ↔
    aeval t f ∣ aeval t (a*L+p.eval U) + aeval t (a*r)*b := by
  let J := Ideal.span ({aeval t f} : Set R)
  let g := Ideal.Quotient.mk J
  have h : g (aeval t f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hx : g (read A f m 1 U s P t b) = g (aeval t U) := by
    simp [read,h]
  have hy : g (read A f m 0 L r Q t b) = g (aeval t L) + g b * g (aeval t r) := by
    simp [read,h]
  have hp : g (val t (read A f m 1 U s P t b) p) = g (aeval t (p.eval U)) := by
    rw [map_val g (rfl : g t = g t) hx]
    exact congrArg g (eval₂_at_apply (p:=p) (aeval t : K[X] →ₐ[K] R).toRingHom U)
  have eq (x : R) : aeval t f ∣ x ↔ g x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [eq,eq,map_add,map_mul,hy,hp,map_add,map_mul,map_add,map_mul,map_mul,map_add,map_mul,map_mul]
  ring_nf

end
end SFD.Alt
