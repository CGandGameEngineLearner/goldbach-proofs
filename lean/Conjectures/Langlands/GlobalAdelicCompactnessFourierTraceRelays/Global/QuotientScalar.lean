import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CompactAdditive

namespace LanglandsBCKit.GlobalInterfaces

/-! Scalar multiplication on the additive quotient, with a continuous
inverse for a nonzero scalar. No new module data are registered. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]

abbrev projectAdd := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 K) K)

theorem projectAddOnto : Function.Surjective (projectAdd K) := QuotientAddGroup.mk'_surjective _

theorem projectDiagonal (a : K) : projectAdd K (algebraMap K 𝔸[K] a) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩

def scale (a : K) : AdditiveSpace K →+ AdditiveSpace K :=
  QuotientAddGroup.lift _ ((projectAdd K).comp (AddMonoidHom.mulLeft (algebraMap K 𝔸[K] a)))
    (by
      rintro _ ⟨b,rfl⟩
      change projectAdd K (algebraMap K 𝔸[K] a * algebraMap K 𝔸[K] b) = 0
      rw [← map_mul,projectDiagonal])

theorem scaleApply (a : K) (x : 𝔸[K]) :
    scale K a (projectAdd K x) = projectAdd K (algebraMap K 𝔸[K] a * x) := rfl

theorem continuousScale (a : K) : Continuous (scale K a) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id'))

theorem scaleZero (x : AdditiveSpace K) : scale K 0 x = 0 := by
  obtain ⟨y,rfl⟩ := projectAddOnto K x
  rw [scaleApply,map_zero,zero_mul,map_zero]

theorem scaleOne (x : AdditiveSpace K) : scale K 1 x = x := by
  obtain ⟨y,rfl⟩ := projectAddOnto K x
  rw [scaleApply,map_one,one_mul]

theorem scaleAdd (a b : K) (x : AdditiveSpace K) :
    scale K (a+b) x = scale K a x + scale K b x := by
  obtain ⟨y,rfl⟩ := projectAddOnto K x
  rw [scaleApply,scaleApply,scaleApply,map_add (algebraMap K 𝔸[K]),add_mul,map_add]

theorem scaleMul (a b : K) (x : AdditiveSpace K) :
    scale K (a*b) x = scale K a (scale K b x) := by
  obtain ⟨y,rfl⟩ := projectAddOnto K x
  rw [scaleApply,scaleApply,scaleApply,map_mul (algebraMap K 𝔸[K]),mul_assoc]

def scaleEquiv (a : Kˣ) : AdditiveSpace K ≃ₜ+ AdditiveSpace K where
  toFun := scale K (a : K)
  invFun := scale K ((a⁻¹ : Kˣ) : K)
  left_inv x := by rw [← scaleMul,Units.inv_mul,scaleOne]
  right_inv x := by rw [← scaleMul,Units.mul_inv,scaleOne]
  map_add' := map_add _
  continuous_toFun := continuousScale K _
  continuous_invFun := continuousScale K _

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
