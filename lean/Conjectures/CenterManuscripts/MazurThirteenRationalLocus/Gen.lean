import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Core
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Sextic

namespace X13
open Polynomial NumberField IntermediateField
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

theorem sextic_eq (hm : minpoly ℚ (θ : K) = F) :
    θ^6 + 2*θ^5 + θ^4 + 2*θ^3 + 6*θ^2 + 4*θ + 1 = 0 := by
  have h := minpoly.aeval ℚ (θ : K)
  rw [hm] at h
  apply (RingOfIntegers.coe_eq_zero_iff).mp
  simpa only [F, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] using h

theorem hasIota (hm : minpoly ℚ (θ : K) = F) :
    ∃ i : 𝓞 K, i^2 = -1 ∧ θ^3+θ^2-2*θ-1 + 2*i*θ*(θ+1) = 0 := by
  let t : K := θ
  let a := t^3+t^2-2*t-1
  let b := 2*t*(t+1)
  have h0 := minpoly.aeval ℚ (θ : K)
  rw [hm] at h0
  have hf : t^6 + 2*t^5 + t^4 + 2*t^3 + 6*t^2 + 4*t + 1 = 0 := by
    simpa only [t, F, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] using h0
  have hb : b ≠ 0 := by
    have h1 : t ≠ 0 := by intro h; rw [h] at hf; norm_num at hf
    have h2 : t+1 ≠ 0 := by
      intro h
      rw [show t = -1 by linear_combination h] at hf
      norm_num at hf
    exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
  have hab : a^2+b^2 = 0 := by unfold a b; linear_combination hf
  let i := -a/b
  have hi : i^2 = -1 := by
    unfold i
    rw [div_pow, neg_sq, div_eq_iff (pow_ne_zero _ hb)]
    linear_combination hab
  have hint : IsIntegral ℤ i := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [hi]
    exact isIntegral_one.neg
  refine ⟨⟨i,hint⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact hi
  · apply (RingOfIntegers.coe_eq_zero_iff).mp
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    change a+2*i*t*(t+1) = 0
    have h : i*b = -a := div_mul_cancel₀ (-a) hb
    unfold b at h
    linear_combination h

def GP {R : Type*} [CommRing R] (x : R) : R :=
  x^6 - 4*x^5 + 9*x^4 - 12*x^3 + 10*x^2 - 4*x + 1

def TP {R : Type*} [CommRing R] (x : R) : R :=
  -(x^4) + 2*x^3 - 3*x^2 + 2*x - 1

/-- Multiplication by a square root of minus one gives a generator
    whose power basis has discriminant -10816. -/
theorem small_gen (hm : minpoly ℚ (θ : K) = F) :
    ∃ w : 𝓞 K, GP w = 0 ∧ θ = TP w := by
  obtain ⟨i, hi, ht⟩ := hasIota hm
  let w := i*θ
  have ht' : θ = -i*w := by
    unfold w
    linear_combination θ*hi
  rw [ht'] at ht
  let a := -w^2 + 2*w-1
  let b := w^3 - 2*w^2 + 2*w
  have ha : a+i*b = 0 := by
    unfold a b
    linear_combination ht + w*(w-2)*(i*w-1)*hi
  refine ⟨w, ?_, ?_⟩
  · have he : a^2+b^2 = 0 := by
      linear_combination (a-i*b)*ha + b^2*hi
    unfold a b at he
    unfold GP
    linear_combination he
  · rw [ht']
    have he : TP w + i*w = 0 := by
      unfold TP
      linear_combination (1+i*w)*ha - w*b*hi
    linear_combination -he

theorem w_minpoly (hm : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6)
    {w : 𝓞 K} (hw : GP w = 0) (ht : θ = TP w) :
    minpoly ℚ (w : K) = G ∧ ℚ⟮(w : K)⟯ = ⊤ := by
  have ht0 : ℚ⟮(θ : K)⟯ = ⊤ := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, hd, hm]
    unfold F
    compute_degree!
  have htop : ℚ⟮(w : K)⟯ = ⊤ := by
    apply top_unique
    rw [← ht0, adjoin_simple_le_iff, ht]
    have ha : (w : K) ∈ ℚ⟮(w : K)⟯ := mem_adjoin_simple_self _ _
    change algebraMap (𝓞 K) K (TP w) ∈ _
    simp only [TP, map_neg, map_add, map_mul, map_pow, map_ofNat, map_one, map_sub]
    exact sub_mem (add_mem (sub_mem (add_mem (neg_mem (pow_mem ha 4))
      (mul_mem (by norm_num) (pow_mem ha 3)))
      (mul_mem (by norm_num) (pow_mem ha 2))) (mul_mem (by norm_num) ha)) (one_mem _)
  refine ⟨?_, htop⟩
  have hroot : aeval (w : K) G = 0 := by
    have hh := RingOfIntegers.coe_eq_zero_iff.mpr hw
    simpa only [GP, G, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X] using hh
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ (w : K)))
    G_monic (minpoly.dvd ℚ (w : K) hroot)
  rw [G_deg, (Field.primitive_element_iff_minpoly_natDegree_eq _ _).mp htop, hd]

end
end X13
