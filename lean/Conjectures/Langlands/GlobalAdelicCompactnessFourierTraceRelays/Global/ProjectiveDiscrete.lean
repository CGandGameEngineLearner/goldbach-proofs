import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.PrincipalDiscrete
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! Discreteness after dividing by the entire adelic center.
A finite set of rational transvections detects central elements. -/

noncomputable section
namespace LanglandsBCGlobal.Centered

variable {H G I : Type*} [Group H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Finite I]

theorem finiteTest (r : H →* G) (test : I → H) (U : Set G) (ho : IsOpen U) (hu : 1 ∈ U)
    (isolate : ∀ a, r a ∈ U → a = 1)
    (cert : ∀ a, (∀ i, a * test i = test i * a) → r a ∈ Subgroup.center G) :
    DiscreteTopology (image r.range) := by
  let V : Set G := ⋂ i, {g | g * r (test i) * g⁻¹ * (r (test i))⁻¹ ∈ U}
  have hv : IsOpen V := isOpen_iInter_of_finite fun i =>
    ho.preimage (show Continuous (fun g : G => g * r (test i) * g⁻¹ * (r (test i))⁻¹) by
      fun_prop)
  have key (g : G) (a : H) (h : g ∈ V) (e : quotient g = quotient (r a)) :
      r a ∈ Subgroup.center G := by
    have hc : g⁻¹ * r a ∈ Subgroup.center G := QuotientGroup.eq.mp e
    apply cert
    intro i
    have comm := Subgroup.mem_center_iff.mp hc (r (test i))
    have w : r a * r (test i) * (r a)⁻¹ = g * r (test i) * g⁻¹ := by
      calc
        _ = g * ((g⁻¹ * r a) * r (test i)) * (r a)⁻¹ := by simp [← mul_assoc]
        _ = _ := by rw [← comm]; simp [mul_assoc]
    have eq : a * test i * a⁻¹ * (test i)⁻¹ = 1 := by
      apply isolate
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, w]
      exact Set.mem_iInter.mp h i
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp eq)
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have eq : {1} = (Subtype.val : image r.range → Adj G) ⁻¹' (quotient '' V) := by
    ext x
    constructor
    · rintro rfl
      exact ⟨1, Set.mem_iInter.mpr (fun i => by simpa using hu), map_one _⟩
    · rintro ⟨g, hg, e⟩
      obtain ⟨_, ⟨a, rfl⟩, he⟩ := x.property
      apply Subtype.ext
      change x.val = 1
      rw [← he]
      exact (QuotientGroup.eq_one_iff _).mpr (key g a hg (e.trans he.symm))
  rw [eq]
  exact (QuotientGroup.isOpenMap_coe V hv).preimage continuous_subtype_val

end LanglandsBCGlobal.Centered

namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K] (n : Type*) [Fintype n] [DecidableEq n]

def windows : Set (Matrix.GeneralLinearGroup n 𝔸[K]) :=
  ⋂ i, ⋂ j, {g | g.val i j - (1 : Matrix n n 𝔸[K]) i j ∈ box K}

theorem openWindows : IsOpen (windows K n) := by
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact (boxOpen K).preimage
    (((continuous_apply j).comp (Matrix.GeneralLinearGroup.continuous_apply id continuous_id i)).sub
      continuous_const)

theorem windowsTest (g : Matrix.GeneralLinearGroup n K)
    (h : Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) g ∈ windows K n) : g = 1 := by
  apply Units.ext
  ext i j
  apply sub_eq_zero.mp
  apply isolated K
  rw [map_sub]
  have e := Set.mem_iInter.mp (Set.mem_iInter.mp h i) j
  change (Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) g).val i j -
    (1 : Matrix n n 𝔸[K]) i j ∈ box K at e
  simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply, apply_ite] using e

theorem projectiveDiscrete :
    DiscreteTopology (Centered.image (Matrix.GeneralLinearGroup.map (n := n)
      (algebraMap K 𝔸[K])).range) := by
  let t (p : {ij : n × n // ij.1 ≠ ij.2}) :=
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection p.property (1 : K))
  apply Centered.finiteTest _ t (windows K n) (openWindows K n) _ (windowsTest K n)
  · intro g h
    apply Matrix.GeneralLinearGroup.map_center_le
    apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j hij
    have e := congrArg Units.val (h ⟨(i,j), hij⟩).symm
    change (Matrix.SpecialLinearGroup.transvection hij (1 : K)).val * g.val =
      g.val * (Matrix.SpecialLinearGroup.transvection hij (1 : K)).val at e
    simpa [Commute, SemiconjBy, Matrix.SpecialLinearGroup.transvection_coe, add_mul, mul_add] using e
  · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j => by
      change (1 : Matrix n n 𝔸[K]) i j - (1 : Matrix n n 𝔸[K]) i j ∈ box K
      rw [sub_self]
      exact zeroMem K

theorem arithmeticDiscrete : DiscreteTopology (arithmetic K) := projectiveDiscrete K (Fin 2)

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
