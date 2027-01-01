import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CompactAdditive
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.AddChar

namespace LanglandsBCKit.GlobalInterfaces

/-! A real coordinate in the mixed embedding sends the lattice of integers
into ℤ. Reducing modulo one gives a continuous epimorphism to the circle. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]

open scoped Classical
variable (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K))

def coordinate : InfiniteAdeleRing K →+ ℝ :=
  ((mixedEmbedding.latticeBasis K).coord i).toAddMonoidHom.comp
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).toAddEquiv.toAddMonoidHom

theorem continuousCoordinate : Continuous (coordinate K i) :=
  ((mixedEmbedding.latticeBasis K).coord i).continuous_of_finiteDimensional.comp (continuousMixed K)

theorem coordinateOnto : Function.Surjective (coordinate K i) := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let b := mixedEmbedding.latticeBasis K
  intro t
  refine ⟨e.symm (t • b i),?_⟩
  change b.coord i (e (e.symm _)) = _
  rw [RingEquiv.apply_symm_apply,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self]
  simp

theorem coordinateIntegral (a : 𝓞 K) :
    ∃ n : ℤ, coordinate K i (algebraMap K (InfiniteAdeleRing K) (a : K)) = (n : ℝ) := by
  let b := mixedEmbedding.latticeBasis K
  let x := mixedEmbedding K (a : K)
  have hx : x ∈ Submodule.span ℤ (Set.range b) :=
    (mixedEmbedding.mem_span_latticeBasis K).mpr ⟨a,rfl⟩
  have eq := ZSpan.repr_floor_apply b x i
  rw [ZSpan.floor_eq_self_of_mem b x hx] at eq
  refine ⟨⌊b.repr x i⌋,?_⟩
  change b.coord i ((InfiniteAdeleRing.ringEquiv_mixedSpace K) _) = _
  rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,Module.Basis.coord_apply]
  exact eq

abbrev Phase := AddCircle (1 : ℝ)

def phase : InfiniteAdeleRing K →+ Phase :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (coordinate K i)

theorem continuousPhase : Continuous (phase K i) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (continuousCoordinate K i)

theorem phaseOnto : Function.Surjective (phase K i) :=
  (QuotientAddGroup.mk'_surjective _).comp (coordinateOnto K i)

theorem phaseIntegral (a : 𝓞 K) :
    phase K i (algebraMap K (InfiniteAdeleRing K) (a : K)) = 0 := by
  obtain ⟨n,hn⟩ := coordinateIntegral K i a
  refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n,?_⟩
  rw [zsmul_eq_mul,mul_one,hn]

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
