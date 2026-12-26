import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltPoly

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {f s a : K[X]} {j m k : ℕ} {u L p : K[X][X]} {t z b d n x y : R}

omit [IsDomain R] in
lemma low_digit (hf : Irreducible f) (hs : ¬ f ∣ s) (D : K[X])
    (h : aeval t f ∣ aeval t D + aeval t s*b) :
    ∃ (A : K[X]) (c : R), b = aeval t A + aeval t f*c := by
  obtain ⟨r,l,hb⟩ := hf.coprime_iff_not_dvd.mpr hs
  obtain ⟨d,hd⟩ := h
  have he := congrArg (aeval t) hb
  simp only [map_add,map_mul,map_one] at he
  refine ⟨-(l*D),aeval t r*b + aeval t l*d,?_⟩
  rw [map_neg,map_mul]
  linear_combination -b * he + aeval t l * hd

lemma approximate (hf : Irreducible f) (ht : Reflects t f)
    (hL : Slope f j L s) (hs : ¬ f ∣ s) (h : aeval t f^(j+m) ∣ val t n L) :
    ∃ (A : K[X]) (b : R), n = near t A f m b := by
  induction m with
  | zero => exact ⟨0,n,by simp [near]⟩
  | succ m ih =>
    rw [← Nat.add_assoc,pow_succ] at h
    obtain ⟨A,b,hn⟩ := ih ((dvd_mul_right _ _).trans h)
    obtain ⟨P,hP⟩ := hL.expand (R:=R) A m
    obtain ⟨v,hv⟩ := h
    rw [hn,hP] at hv
    have hp : aeval t (L.eval A) = aeval t f^(j+m) *
        (aeval t f*v - b*(aeval t s + aeval t f*val t (near t A f m b) P)) := by
      linear_combination hv
    obtain ⟨D,_,hD⟩ := ht.extract hp
    have hdiv : aeval t f ∣ aeval t D + aeval t s*b := by
      exact ⟨v-b*val t (near t A f m b) P,by rw [hD];ring⟩
    obtain ⟨d,c,hb⟩ := low_digit hf hs D hdiv
    refine ⟨A+f^m*d,c,?_⟩
    rw [hn,hb,near,near,map_add,map_mul,map_pow,pow_succ];ring

omit [IsDomain R] in
lemma transfer_digit (hf : Irreducible f) (ht : Reflects t f) {J : Ideal R} (hz : t-z ∈ J)
    (D s : K[X]) (h : aeval t f ∣ aeval t D + aeval t s*b) :
    ∃ b' : R, b-b' ∈ J ∧ aeval z f ∣ aeval z D + aeval z s*b' := by
  by_cases hs : f ∣ s
  · have hd : f ∣ D := by
      apply ht.2
      have hh := dvd_sub h ((map_dvd (aeval t) hs).mul_right b)
      simpa using hh
    exact ⟨b,by simp,dvd_add (map_dvd (aeval z) hd) ((map_dvd (aeval z) hs).mul_right b)⟩
  obtain ⟨d,c,hb⟩ := low_digit hf hs D h
  have hd : f ∣ D+s*d := by
    apply ht.2
    rw [map_add,map_mul]
    rw [hb,mul_add,← add_assoc] at h
    have hh := dvd_sub h (((dvd_mul_right (aeval t f) c).mul_left (aeval t s)))
    simpa using hh
  refine ⟨aeval z d+aeval z f*c,?_,?_⟩
  · rw [← Ideal.Quotient.eq] at hz ⊢
    rw [hb,map_add,map_mul,map_add,map_mul,map_aeval _ hz d,map_aeval _ hz f]
  have hd' := map_dvd (aeval z) hd
  rw [map_add,map_mul] at hd'
  rw [mul_add,← add_assoc]
  exact dvd_add hd' ((dvd_mul_right _ _).mul_left _)

end
end SFD.Alt
