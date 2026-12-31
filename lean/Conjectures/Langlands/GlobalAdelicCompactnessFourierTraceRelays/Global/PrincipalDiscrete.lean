import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicTopology

namespace LanglandsBCKit.GlobalInterfaces

/-! An adelic open neighborhood meeting the rational diagonal only at
zero. Only the norm on the infinite factor is used as a continuous map. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

def box : Set 𝔸[K] :=
  {x : K∞ | ‖x‖ < 1} ×ˢ {x : 𝔸ᶠ[K] | ∀ v, x v ∈ v.adicCompletionIntegers K}

theorem boxOpen : IsOpen (box K) := by
  have h : Continuous (fun x : K∞ => ‖x‖) := by
    exact continuous_finsetProd Finset.univ fun v _ => (continuous_apply v).norm.pow _
  exact (isOpen_lt h continuous_const).prod
    (RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => v.adicCompletionIntegers K) (fun _ => Valued.isOpen_valuationSubring _))

theorem zeroMem : (0 : 𝔸[K]) ∈ box K := by
  refine ⟨?_, fun v => (v.adicCompletionIntegers K).zero_mem⟩
  change ‖(0 : K∞)‖ < 1
  rw [← map_zero (algebraMap K K∞), InfiniteAdeleRing.coe_norm_eq_abs_norm]
  simp

theorem integralNorm {x : 𝔸ᶠ[K]} (u : IsUnit x)
    (h : ∀ v, x v ∈ v.adicCompletionIntegers K) : ‖x‖ ≤ 1 := by
  have hs : Function.HasFiniteMulSupport (fun v => ‖x v‖) :=
    NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm u.unit
  rw [NumberField.FiniteAdeleRing.norm_eq_finprod_of_isUnit u, finprod_eq_prod _ hs]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun v _ =>
    Valued.toNormedField.norm_le_one_iff.mpr (h v))

theorem isolated (x : K) (h : algebraMap K 𝔸[K] x ∈ box K) : x = 0 := by
  by_contra hn
  have u := (isUnit_iff_ne_zero.mpr hn).map (algebraMap K 𝔸[K])
  have e := AdeleRing.norm_algebraMap_eq_one_of_ne_zero hn
  rw [AdeleRing.norm_def] at e
  have hi : 0 ≤ ‖(algebraMap K 𝔸[K] x).1‖ := by
    rw [InfiniteAdeleRing.norm_def]
    exact Finset.prod_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _)
  have hl := mul_le_mul_of_nonneg_left (integralNorm K (Prod.isUnit_iff.mp u).2 h.2) hi
  rw [mul_one, e] at hl
  exact (not_lt_of_ge hl) h.1

theorem principalDiscrete : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : {0} = (Subtype.val : AdeleRing.principalSubgroup (𝓞 K) K → 𝔸[K]) ⁻¹' box K := by
    ext x
    constructor
    · rintro rfl
      exact zeroMem K
    · intro h
      obtain ⟨a, ha⟩ := x.property
      change algebraMap K 𝔸[K] a = x.val at ha
      change x.val ∈ box K at h
      rw [← ha] at h
      rw [isolated K a h, map_zero] at ha
      exact Subtype.ext ha.symm
  rw [he]
  exact (boxOpen K).preimage continuous_subtype_val

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
