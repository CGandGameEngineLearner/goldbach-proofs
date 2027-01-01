import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CompactAdditive

namespace LanglandsBCKit.GlobalInterfaces

/-! Extend an additive map at the infinite places to the adelic quotient.
The restriction to integral finite components characterizes this extension. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]
variable {T : Type*} [AddCommGroup T]

def IntegralKernel (f : InfiniteAdeleRing K →+ T) : Prop :=
  ∀ a : 𝓞 K, f (algebraMap K (InfiniteAdeleRing K) (a : K)) = 0

variable (f : InfiniteAdeleRing K →+ T) (hf : IntegralKernel K f)

include hf

theorem finiteIndependent (x : 𝔸[K]) (a b : K)
    (ha : (x - algebraMap K 𝔸[K] a).2 ∈ integralFinite K)
    (hb : (x - algebraMap K 𝔸[K] b).2 ∈ integralFinite K) :
    f (x - algebraMap K 𝔸[K] a).1 = f (x - algebraMap K 𝔸[K] b).1 := by
  have eq : x - algebraMap K 𝔸[K] a - (x - algebraMap K 𝔸[K] b) =
      algebraMap K 𝔸[K] (b - a) := by rw [map_sub]; abel
  have h : (algebraMap K 𝔸[K] (b - a)).2 ∈ integralFinite K := by
    rw [← eq]
    intro v
    exact (v.adicCompletionIntegers K).sub_mem (ha v) (hb v)
  obtain ⟨z,hz⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K (b - a) fun v =>
    (v.valuedAdicCompletion_eq_valuation' (b - a)).symm.trans_le (h v)
  apply sub_eq_zero.mp
  rw [← map_sub]
  change f (x - algebraMap K 𝔸[K] a - (x - algebraMap K 𝔸[K] b)).1 = 0
  rw [eq,← hz]
  exact hf z

def finiteExtension : 𝔸[K] →+ T where
  toFun x := f (x - algebraMap K 𝔸[K] (reduceFinite K x).choose).1
  map_zero' := by
    rw [finiteIndependent K f hf 0 _ 0 (reduceFinite K 0).choose_spec]
    · rw [map_zero,sub_zero]
      exact map_zero f
    · rw [map_zero,sub_zero]
      exact fun v => (v.adicCompletionIntegers K).zero_mem
  map_add' x y := by
    let a := (reduceFinite K x).choose
    let b := (reduceFinite K y).choose
    have hx := (reduceFinite K x).choose_spec
    have hy := (reduceFinite K y).choose_spec
    have eq : x + y - algebraMap K 𝔸[K] (a + b) =
        x - algebraMap K 𝔸[K] a + (y - algebraMap K 𝔸[K] b) := by rw [map_add]; abel
    rw [finiteIndependent K f hf (x + y) _ (a + b) (reduceFinite K (x + y)).choose_spec]
    · rw [eq,← map_add]
      rfl
    · rw [eq]
      exact fun v => (v.adicCompletionIntegers K).add_mem _ _ (hx v) (hy v)

theorem finiteExtensionApply (x : 𝔸[K]) (hx : x.2 ∈ integralFinite K) :
    finiteExtension K f hf x = f x.1 := by
  have h := finiteIndependent K f hf x _ 0 (reduceFinite K x).choose_spec
  rw [map_zero,sub_zero] at h
  exact h hx

theorem finiteExtensionContinuous [TopologicalSpace T] [IsTopologicalAddGroup T]
    (hc : Continuous f) : Continuous (finiteExtension K f hf) := by
  apply continuous_of_continuousAt_zero
  apply (hc.comp continuous_fst).continuousAt.congr
  have h : {x : 𝔸[K] | x.2 ∈ integralFinite K} ∈ 𝓝 (0 : 𝔸[K]) :=
    ((integralOpen K).preimage continuous_snd).mem_nhds fun v => (v.adicCompletionIntegers K).zero_mem
  exact Filter.eventually_of_mem h fun x hx => (finiteExtensionApply K f hf x hx).symm

theorem diagonalKernel :
    AdeleRing.principalSubgroup (𝓞 K) K ≤ (finiteExtension K f hf).ker := by
  rintro _ ⟨a,rfl⟩
  have h := finiteIndependent K f hf (algebraMap K 𝔸[K] a) _ a
    (reduceFinite K (algebraMap K 𝔸[K] a)).choose_spec
  rw [sub_self] at h
  exact (h fun v => (v.adicCompletionIntegers K).zero_mem).trans (map_zero f)

def descend : AdditiveSpace K →+ T :=
  QuotientAddGroup.lift _ _ (diagonalKernel K f hf)

theorem descendContinuous [TopologicalSpace T] [IsTopologicalAddGroup T]
    (hc : Continuous f) : Continuous (descend K f hf) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (finiteExtensionContinuous K f hf hc)

theorem descendOnto (hs : Function.Surjective f) : Function.Surjective (descend K f hf) := by
  intro y
  obtain ⟨a,rfl⟩ := hs y
  exact ⟨QuotientAddGroup.mk (a, (0 : 𝔸ᶠ[K])),
    finiteExtensionApply K f hf (a,0) fun v => (v.adicCompletionIntegers K).zero_mem⟩

theorem descendUnique (g : AdditiveSpace K →+ T) (hg :
    ∀ x : 𝔸[K], x.2 ∈ integralFinite K → g (QuotientAddGroup.mk x) = f x.1) :
    g = descend K f hf := by
  let H := AdeleRing.principalSubgroup (𝓞 K) K
  let p := QuotientAddGroup.mk' H
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H q
  obtain ⟨a,ha⟩ := reduceFinite K x
  have eq : p (x - algebraMap K 𝔸[K] a) = p x := by
    have he : p (algebraMap K 𝔸[K] a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
    rw [map_sub,he,sub_zero]
  change g (p x) = descend K f hf (p x)
  rw [← eq]
  exact (hg _ ha).trans (finiteExtensionApply K f hf _ ha).symm

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
