import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicCharacter
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer

namespace LanglandsBCKit.GlobalInterfaces

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]

open scoped Classical
abbrev CoordinateIndex := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
variable (i j : CoordinateIndex K)

/-! A nonzero integral coordinate and multiplication by elements of K
give the full rational dual. A single denominator clears the finite
basis of this dual. This works without a principal different. -/

theorem dualCoordinate :
    ∃ a : K, ∀ t : K, (integralBasis K).coord i (a*t) = (integralBasis K).coord j t := by
  let b := integralBasis K
  let p : K →ₗ[ℚ] Module.Dual ℚ K :=
    (LinearMap.llcomp ℚ K K ℚ (b.coord i)).comp (LinearMap.mul ℚ K)
  have inj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra ne
    have he : b.coord i (x * (x⁻¹ * b i)) = 0 := LinearMap.congr_fun hx (x⁻¹ * b i)
    rw [mul_inv_cancel_left₀ ne,Module.Basis.coord_apply,Module.Basis.repr_self,
      Finsupp.single_eq_same] at he
    exact one_ne_zero he
  have sur : Function.Surjective p :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℚ K = Module.finrank ℚ (Module.Dual ℚ K) from Subspace.dual_finrank_eq.symm)).mp inj
  obtain ⟨a,ha⟩ := sur (b.coord j)
  exact ⟨a,fun t => LinearMap.congr_fun ha t⟩

theorem dualMixed :
    ∃ a : K, ∀ x : InfiniteAdeleRing K,
      coordinate K i (algebraMap K (InfiniteAdeleRing K) a * x) = coordinate K j x := by
  obtain ⟨a,ha⟩ := dualCoordinate K i j
  let b := mixedEmbedding.latticeBasis K
  let p := LinearMap.mulLeft ℝ (mixedEmbedding K a)
  have eq : (b.coord i).comp p = b.coord j := by
    apply b.ext
    intro k
    change b.coord i (mixedEmbedding K a * b k) = b.coord j (b k)
    rw [mixedEmbedding.latticeBasis_apply,← map_mul,Module.Basis.coord_apply,
      Module.Basis.coord_apply,mixedEmbedding.latticeBasis_repr_apply,
      mixedEmbedding.latticeBasis_repr_apply]
    exact congrArg Rat.cast (ha _)
  refine ⟨a,fun x => ?_⟩
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  change b.coord i (e (_ * _)) = b.coord j (e x)
  rw [map_mul,← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  exact LinearMap.congr_fun eq _

theorem clearDual :
    ∃ a : 𝓞 K, (a : K) ≠ 0 ∧ ∀ j, ∃ b : 𝓞 K, ∀ x : InfiniteAdeleRing K,
      coordinate K i (algebraMap K (InfiniteAdeleRing K) (b : K) * x) =
        coordinate K j (algebraMap K (InfiniteAdeleRing K) (a : K) * x) := by
  choose f hf using dualMixed K i
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) f
  have nz := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  refine ⟨a.val,nz,fun j => ?_⟩
  obtain ⟨b,hb⟩ := ha j
  rw [Algebra.smul_def,mul_comm] at hb
  refine ⟨b,fun x => ?_⟩
  change (b : K) = f j * (a.val : K) at hb
  rw [hb,map_mul (algebraMap K (InfiniteAdeleRing K)),mul_assoc,hf]

theorem latticeKernel (x : InfiniteAdeleRing K) (h : ∀ j, phase K j x = 0) :
    ∃ b : 𝓞 K, algebraMap K (InfiniteAdeleRing K) (b : K) = x := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  have hx : e x ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis K)) := by
    rw [Module.Basis.mem_span_iff_repr_mem]
    intro j
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (show ((coordinate K j x : ℝ) : Phase) = 0 from h j)
    rw [zsmul_eq_mul,mul_one] at hn
    exact ⟨n,by rw [algebraMap_int_eq]; exact hn⟩
  obtain ⟨b,hb⟩ := (mixedEmbedding.mem_span_latticeBasis K).mp hx
  change mixedEmbedding K (b : K) = e x at hb
  exact ⟨b,e.injective ((InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm.trans hb)⟩

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
