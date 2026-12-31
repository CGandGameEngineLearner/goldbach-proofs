import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CoordinateDuality
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.QuotientScalar

namespace LanglandsBCKit.GlobalInterfaces

/-! Rational multiples of a single continuous character separate
additive classes. Clear the dual lattice once, then use unboundedness
of K in every finite completion. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]

variable (i : CoordinateIndex K)

def Silent (x : AdditiveSpace K) : Prop :=
  ∀ t : K, circlePhase K i (scale K t x) = 0

theorem silentScale (a : K) {x : AdditiveSpace K} (hx : Silent K i x) :
    Silent K i (scale K a x) := fun t => by rw [← scaleMul]; exact hx _

theorem finiteMultiply (u : 𝓞 K) {x : 𝔸[K]} (h : x.2 ∈ integralFinite K) :
    (algebraMap K 𝔸[K] (u : K) * x).2 ∈ integralFinite K := by
  intro v
  have h₀ : algebraMap K (v.adicCompletion K) (u : K) ∈ v.adicCompletionIntegers K :=
    (v.valuedAdicCompletion_eq_valuation' (u : K)).trans_le (v.valuation_le_one _)
  exact (v.adicCompletionIntegers K).mul_mem _ _ h₀ (h v)

variable {a : 𝓞 K} (dual : ∀ j, ∃ b : 𝓞 K, ∀ z : InfiniteAdeleRing K,
  coordinate K i (algebraMap K (InfiniteAdeleRing K) (b : K) * z) =
    coordinate K j (algebraMap K (InfiniteAdeleRing K) (a : K) * z))

include dual in
theorem silentIntegral {x : 𝔸[K]} (hx : Silent K i (projectAdd K x))
    (hi : x.2 ∈ integralFinite K) :
    ∃ b : 𝓞 K, algebraMap K (InfiniteAdeleRing K) (b : K) =
      algebraMap K (InfiniteAdeleRing K) (a : K) * x.1 := by
  apply latticeKernel K
  intro j
  obtain ⟨u,hu⟩ := dual j
  have h := finiteMultiply K u hi

  have he : circlePhase K i (projectAdd K (algebraMap K 𝔸[K] (u : K) * x)) = 0 := hx u
  have hz := (finiteExtensionApply K _ (phaseIntegral K i) _ h).symm.trans he
  change ((coordinate K i (algebraMap K (InfiniteAdeleRing K) (u : K) * x.1) : ℝ) : Phase) = 0 at hz
  rw [hu] at hz
  exact hz

include dual in
theorem silentDiagonal {x : 𝔸[K]} (hx : Silent K i (projectAdd K x)) :
    ∃ b : K, algebraMap K (InfiniteAdeleRing K) b =
      algebraMap K (InfiniteAdeleRing K) (a : K) * x.1 := by
  obtain ⟨z,hz⟩ := reduceFinite K x
  have hs : Silent K i (projectAdd K (x - algebraMap K 𝔸[K] z)) := by
    rw [map_sub,projectDiagonal,sub_zero]
    exact hx
  obtain ⟨u,hu⟩ := silentIntegral K i dual hs hz
  let f := algebraMap K (InfiniteAdeleRing K)
  change f (u : K) = f (a : K) * (x.1 - f z) at hu
  refine ⟨(u : K) + a * z,?_⟩
  rw [map_add,map_mul,hu,mul_sub,sub_add_cancel]

include dual in
theorem silentFinite {x : 𝔸[K]} (hx : Silent K i (projectAdd K x)) (he : x.1 = 0) :
    (algebraMap K 𝔸[K] (a : K) * x).2 ∈ integralFinite K := by
  obtain ⟨b,hb⟩ := reduceFinite K x
  have hs : Silent K i (projectAdd K (x - algebraMap K 𝔸[K] b)) := by
    rw [map_sub,projectDiagonal,sub_zero]
    exact hx
  obtain ⟨u,hu⟩ := silentIntegral K i dual hs hb
  let f := algebraMap K (InfiniteAdeleRing K)
  change f (u : K) = f (a : K) * (x.1 - f b) at hu
  rw [he,zero_sub,mul_neg,← map_mul,← map_neg] at hu
  have eu : (u : K) = -(a * b) := f.injective hu
  let y := algebraMap K 𝔸[K] (a : K) * (x - algebraMap K 𝔸[K] b)
  have hy : y.2 ∈ integralFinite K := finiteMultiply K a hb

  have eq : algebraMap K 𝔸[K] (a : K) * x = y - algebraMap K 𝔸[K] (u : K) := by
    dsimp [y]
    rw [eu,mul_sub,map_neg,map_mul,sub_neg_eq_add,sub_add_cancel]
  rw [eq]
  exact reduceIntegral K hy u

theorem finiteNull (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    (h : ∀ t : K, algebraMap K (v.adicCompletion K) t * x ∈ v.adicCompletionIntegers K) :
    x = 0 := by
  by_contra ne
  have nz : Valued.v x ≠ 0 := (Valued.v.pos_iff.mpr ne).ne'
  obtain ⟨t,ht⟩ := v.valuation_surjective K (WithZero.exp 1 / Valued.v x)
  have e : Valued.v (algebraMap K (v.adicCompletion K) t * x) ≤ 1 := h t
  have eq : Valued.v (algebraMap K (v.adicCompletion K) t) = v.valuation K t :=
    v.valuedAdicCompletion_eq_valuation' t
  rw [map_mul,eq,ht,div_mul_cancel₀ _ nz,
    ← WithZero.exp_zero,WithZero.exp_le_exp] at e
  exact zero_lt_one.not_ge e

theorem silentZero (q : AdditiveSpace K) (hq : Silent K i q) : q = 0 := by
  obtain ⟨a,ha,h⟩ := clearDual K i
  obtain ⟨x,rfl⟩ := projectAddOnto K q
  obtain ⟨b,hb⟩ := silentDiagonal K i h hq
  let y := algebraMap K 𝔸[K] (a : K) * x - algebraMap K 𝔸[K] b
  have he : y.1 = 0 := sub_eq_zero.mpr hb.symm
  have hy : projectAdd K y = scale K (a : K) (projectAdd K x) := by
    rw [scaleApply]
    dsimp only [y]
    rw [map_sub,projectDiagonal,sub_zero]
  have hs : Silent K i (projectAdd K y) := hy.symm ▸ silentScale K i _ hq
  have hi (t : K) : (algebraMap K 𝔸[K] t * y).2 ∈ integralFinite K := by
    let r := (a : K)⁻¹ * t
    have hz : (algebraMap K 𝔸[K] r * y).1 = 0 :=
      (congrArg (algebraMap K (InfiniteAdeleRing K) r * ·) he).trans (mul_zero _)
    have e : Silent K i (projectAdd K (algebraMap K 𝔸[K] r * y)) := silentScale K i r hs
    have hh := silentFinite K i h e hz
    rwa [← mul_assoc,← map_mul,show (a : K) * r = t from mul_inv_cancel_left₀ ha t] at hh
  have zero : y = 0 := Prod.ext he (RestrictedProduct.ext _ _ fun v =>
    finiteNull K v (y.2 v) fun t => hi t v)
  apply (scaleEquiv K (Units.mk0 (a : K) ha)).injective
  rw [map_zero]
  exact hy.symm.trans (by rw [zero,map_zero])

theorem separates (x y : AdditiveSpace K) (h : x ≠ y) :
    ∃ a : K, character K i (scale K a x) ≠ character K i (scale K a y) := by
  by_contra! he
  apply h
  apply sub_eq_zero.mp
  apply silentZero K i
  intro t
  rw [map_sub,map_sub,sub_eq_zero]
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (he t))

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
