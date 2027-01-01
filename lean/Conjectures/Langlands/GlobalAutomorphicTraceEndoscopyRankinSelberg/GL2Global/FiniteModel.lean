
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.AdelicMatrices
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-! A nonzero finite-model test on all 48 matrices in GL₂(F₃).
The rational subgroup in this test is the split diagonal torus modulo the center. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global.FiniteModel
open MeasureTheory Matrix
open scoped ENNReal

abbrev K := ZMod 3
abbrev G := GL₂ K

theorem torus_mul {R : Type*} [CommRing R] (a b : Rˣ) :
    torus (a*b) = torus a * torus b := by
  apply Units.ext
  change !![(a*b).val, 0; 0, 1] = !![a.val, 0; 0, 1] * !![b.val, 0; 0, 1]
  rw [Matrix.mul_fin_two, Units.val_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]

theorem first_column {R : Type*} [CommRing R] (a : Rˣ) (g : GL₂ R) :
    (torus a * g).val 1 0 = g.val 1 0 ∧ (torus a * g).val 0 0 = a.val * g.val 0 0 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, torus]

def diag : Kˣ →* G where
  toFun := torus
  map_one' := by apply Units.ext; simp [torus, Matrix.one_fin_two]
  map_mul' := torus_mul

def μ : Measure K := (3 : ℝ≥0∞)⁻¹ • Measure.count

theorem probability : IsProbabilityMeasure μ := by
  rw [isProbabilityMeasure_iff, μ, smul_apply, smul_eq_mul, Measure.count_univ]
  norm_num [ENat.card_eq_coe_fintype_card, ZMod.card]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def scaling (a : Kˣ) : K ≃ᵐ K where
  toEquiv := Equiv.mulLeft₀ a.val a.ne_zero
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

theorem preserves (a : Kˣ) : MeasurePreserving (scaling a) μ μ := by
  apply MeasurePreserving.smul_measure
  refine ⟨(scaling a).measurable, ?_⟩
  ext s hs
  rw [Measure.count_apply hs, Measure.map_apply (scaling a).measurable hs,
    Measure.count_apply ((scaling a).measurable hs),
    Set.encard_preimage_of_bijective (scaling a).bijective]

theorem dual_mul (a x : K) :
    AddChar.zmodAddEquiv (1 : K) (a * x) = AddChar.zmodAddEquiv a x := by
  have he : a.val • (1 : K) = a := by simp [nsmul_eq_mul]
  have hx : a.val • x = a * x := by simp [nsmul_eq_mul]
  rw [← hx, AddChar.map_nsmul_eq_pow, ← AddChar.nsmul_apply, ← map_nsmul, he]

def test (x : K) : ℂ := if x = 0 then 2 else -1

def form (g : G) : ℂ := if g.val 1 0 = 0 then 0 else test (g.val 0 0)

theorem test_mean : ∑ x, test x = 0 := by
  rw [show (∑ x, test x) = ∑ i : Fin 3, test (ZMod.finEquiv 3 i) from
    (Equiv.sum_comp (ZMod.finEquiv 3).toEquiv test).symm, Fin.sum_univ_three]
  have h₀ : ZMod.finEquiv 3 0 = 0 := by decide
  have h₁ : ZMod.finEquiv 3 1 ≠ 0 := by decide
  have h₂ : ZMod.finEquiv 3 2 ≠ 0 := by decide
  norm_num [test, h₀, h₁, h₂]

theorem profile_matrix (g : G) (x : K) : form (upper x * g) =
    if g.val 1 0 = 0 then 0 else test (g.val 0 0 + x * g.val 1 0) := by
  simp [form, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, upper]

theorem sum_matrix (g : G) : (∑ x : K, form (upper x * g)) = 0 := by
  simp_rw [profile_matrix]
  by_cases h : g.val 1 0 = 0
  · simp [h]
  · simp only [h, ite_false]
    let e := (Equiv.mulLeft₀ _ h).trans (Equiv.addLeft (g.val 0 0))
    rw [← test_mean]
    apply Fintype.sum_equiv e
    intro x
    change test _ = test (g.val 0 0 + g.val 1 0 * x)
    rw [mul_comm x]

theorem left_diag (a : Kˣ) (g : G) : form (torus a * g) = form g := by
  unfold form test
  simp only [(first_column a g).1, (first_column a g).2, mul_eq_zero, or_iff_right a.ne_zero]

section Discrete
def frame : letI : TopologicalSpace K := ⊥; Frame K K G μ := by
  let topo : TopologicalSpace K := ⊥
  let hd : DiscreteTopology K := ⟨rfl⟩
  exact {
    rat := diag.range
    n := upper
    t := torus
    n_zero := by
      have he : upper (0 : K) = 1 := by apply Units.ext; simp [upper, Matrix.one_fin_two]
      rw [he]; exact diag.range.one_mem
    n_add x y := ⟨1, diag.range.one_mem, by rw [one_mul, upper_add]⟩
    t_rat a := ⟨a, rfl⟩
    scale := scaling
    preserves := preserves
    conjugate a x := ⟨1, diag.range.one_mem, by rw [one_mul]; exact upper_torus a x⟩
    dual := ⟨AddChar.zmodAddEquiv, fun _ => IsLocallyConstant.of_discrete _,
      AddChar.zmodAddEquiv.injective, fun χ _ => AddChar.zmodAddEquiv.surjective χ⟩
    trivial := map_zero _
    pairing a x := dual_mul a.val x }

theorem cuspidal : letI : TopologicalSpace K := ⊥; Cusp frame form := by
  let topo : TopologicalSpace K := ⊥
  let hd : DiscreteTopology K := ⟨rfl⟩
  constructor
  · rintro _ ⟨a, rfl⟩ g
    exact left_diag a g
  · exact fun _ => IsLocallyConstant.of_discrete _
  · intro g
    change (∫ x : K, form (upper x * g) ∂μ) = 0
    rw [μ, integral_smul_measure, integral_count, sum_matrix, smul_zero]

end Discrete

def swap : G := GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

theorem nontrivial : form swap = 2 := by
  change (if (1 : K) = 0 then (0 : ℂ) else test 0) = _
  simp [test]

/-- The specialization includes both nonzero frequencies and asserts a nonzero value. -/
theorem regression :
    letI : TopologicalSpace K := ⊥
    letI : DiscreteTopology K := ⟨rfl⟩
    form swap = 2 ∧ whittaker frame form ≠ 0 ∧
    ∀ g, form g = ∑ a : Kˣ, whittaker frame form (torus a * g) := by
  let topo : TopologicalSpace K := ⊥
  let hd : DiscreteTopology K := ⟨rfl⟩
  have hp := probability
  have hi : μ.IsAddLeftInvariant := by unfold μ; infer_instance
  refine ⟨nontrivial, mt cuspidal.zero_iff.mpr ?_, fun g => ?_⟩
  · intro h
    have he := nontrivial
    rw [h] at he
    norm_num at he
  · have he := cuspidal.fourier_whittaker g
    rw [tsum_fintype] at he
    exact he

end LanglandsAutomorphic.GL2Global.FiniteModel
