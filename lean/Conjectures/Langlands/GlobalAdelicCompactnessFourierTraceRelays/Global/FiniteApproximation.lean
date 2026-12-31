import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicCompactness

namespace LanglandsBCKit.GlobalInterfaces

/-! Approximation modulo the integral finite adeles. Use the Chinese
remainder theorem on the finite pole set of a scalar to retain its
principal part at one place and remove all other poles. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing
variable (K : Type*) [Field K] [NumberField K]

theorem cutPoles (x : K) (a : HeightOneSpectrum (𝓞 K) → 𝓞 K) :
    ∃ b : 𝓞 K, ∀ w : HeightOneSpectrum (𝓞 K),
      w.valuation K ((algebraMap (𝓞 K) K (b - a w)) * x) ≤ 1 := by
  classical
  let S := HeightOneSpectrum.Support (𝓞 K) x
  let _ : Finite S := (HeightOneSpectrum.Support.finite (𝓞 K) x).to_subtype
  let n : S → ℕ := fun w => (w.val.valuation K x).log.toNat
  let I : S → Ideal (𝓞 K) := fun w => w.val.asIdeal ^ n w
  have hc : Pairwise (Function.onFun IsCoprime I) :=
    fun i j h => (i.val.isCoprime_of_ne j.val (fun e => h (Subtype.ext e))).pow
  obtain ⟨q,hq⟩ := Ideal.quotientInfToPiQuotient_surj hc
    (fun w => Ideal.Quotient.mk (I w) (a w.val))
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨b,fun w => ?_⟩
  rw [map_mul]
  by_cases h : 1 < w.valuation K x
  · let i : S := ⟨w,h⟩
    have e := congrFun hq i
    rw [Ideal.quotientInfToPiQuotient_mk',Ideal.Quotient.eq] at e
    have hb := (w.intValuation_le_pow_iff_mem (b - a w) (n i)).mpr e
    have hx := WithZero.exp_log ((zero_le.trans_lt h).ne')
    rw [w.valuation_of_algebraMap]
    apply le_trans (mul_le_mul_of_nonneg_right hb zero_le)
    rw [← hx, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    change -((w.valuation K x).log.toNat : ℤ) + (w.valuation K x).log ≤ 0
    omega
  · apply le_trans (mul_le_mul_of_nonneg_right (w.valuation_le_one _) zero_le)
    rw [one_mul]
    exact le_of_not_gt h

theorem onePlace (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    ∃ b : K, Valued.v (x - algebraMap K (v.adicCompletion K) b) ≤ 1 ∧
      ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K b ≤ 1 := by
  classical
  obtain ⟨a,ha⟩ := (v.denseRange_algebraMap K).exists_dist_lt x (by norm_num : (0 : ℝ) < 1)
  rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at ha
  obtain ⟨b,hb⟩ := cutPoles K a (fun w => if w = v then 1 else 0)
  let t := algebraMap (𝓞 K) K b * a
  refine ⟨t,?_,?_⟩
  · let f := algebraMap K (v.adicCompletion K)
    have h : v.valuation K (t - a) ≤ 1 := by
      simpa [t,sub_mul] using hb v
    have he : Valued.v (f a - f t) ≤ 1 := by
      rw [Valuation.map_sub_swap, ← map_sub]
      exact (v.valuedAdicCompletion_eq_valuation' _).trans_le h
    rw [← sub_add_sub_cancel x (f a)]
    exact Valued.v.map_add_le ha.le he
  · intro w hw
    simpa [t,hw] using hb w

theorem finiteApproximation (x : 𝔸ᶠ[K]) :
    ∃ a : K, ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v (x v - algebraMap K (v.adicCompletion K) a) ≤ 1 := by
  classical
  let s := (IsDedekindDomain.FiniteAdeleRing.finite_valued_one_lt x).toFinset
  choose b hb good using fun v => onePlace K v (x v)
  refine ⟨∑ v ∈ s, b v,fun w => ?_⟩
  let f := algebraMap K (w.adicCompletion K)
  have h (v) (hv : w ≠ v) : Valued.v (f (b v)) ≤ 1 :=
    (w.valuedAdicCompletion_eq_valuation' _).trans_le (good v w hv)
  by_cases hw : w ∈ s
  · rw [← Finset.add_sum_erase s b hw,map_add,map_sum,← sub_sub]
    exact Valued.v.map_sub_le (hb w) (Valued.v.map_sum_le fun i hi =>
      h i (Finset.mem_erase.mp hi).1.symm)
  · rw [map_sum]
    apply Valued.v.map_sub_le
    · exact le_of_not_gt (fun he => hw (by rw [show s = _ from rfl,Set.Finite.mem_toFinset]; exact he))
    · exact Valued.v.map_sum_le fun i hi => h i (fun e => hw (e.symm ▸ hi))

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
