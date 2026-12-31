-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.TaylorSeries
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal Topology
open Function Filter Finset IsUltrametricDist

open MvPowerSeries (coeff)

section
variable {K σ : Type*} [NormedField K] [Fintype σ] {F G : MvPowerSeries σ K} {x : σ → K} {u v : K} {r : ℝ≥0}

def Sums (F : MvPowerSeries σ K) (x : σ → K) (v : K) : Prop := HasSum (fun α => coeff α F * ∏ i, x i ^ α i) v

theorem nnnorm_monomial_le (h : ∀ i, ‖x i‖₊ ≤ r) (c : K) (α : σ →₀ ℕ) : ‖c * ∏ i, x i ^ α i‖₊ ≤ ‖c‖₊ * r ^ α.degree := by
  simp only [nnnorm_mul, nnnorm_prod, nnnorm_pow, α.degree_eq_sum, ← prod_pow_eq_pow_sum]; gcongr; apply h

theorem sums_monomial (α : σ →₀ ℕ) (c : K) : Sums (.monomial α c) x (c * ∏ i, x i ^ α i) := by
  simpa [Sums] using hasSum_single (f := fun β => coeff β (.monomial α c) * ∏ i, x i ^ β i) α fun β n => by simp [MvPowerSeries.coeff_monomial_ne n]

theorem sums_C (c : K) : Sums (.C c) x c := by simpa using sums_monomial (x := x) 0 c
theorem Sums.add (a : Sums F x u) (b : Sums G x v) : Sums (F + G) x (u + v) := by simpa only [Sums, map_add, add_mul] using HasSum.add a b

variable [IsUltrametricDist K]

theorem Sums.mul (a : Sums F x u) (b : Sums G x v) : Sums (F * G) x (u * v) := by
  classical
  have : NonarchimedeanRing K := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  refine (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 (HasSum.mul_of_nonarchimedean a b)).sigma fun α => ?_
  convert hasSum_fintype (β := antidiagonal α) _
  · rw [MvPowerSeries.coeff_mul, sum_mul, ← sum_coe_sort]
    refine sum_congr rfl fun ⟨p, m⟩ _ => ?_
    obtain rfl := mem_antidiagonal.1 m
    simp only [Finsupp.add_apply, pow_add, prod_mul_distrib]; exact mul_mul_mul_comm ..
  all_goals infer_instance

omit [Fintype σ] in
theorem coeff_inv_le (h : ∀ α, ‖coeff α F‖₊ * r ^ α.degree ≤ ‖F.constantCoeff‖₊) (α) : ‖coeff α F⁻¹‖₊ * r ^ α.degree ≤ ‖F.constantCoeff‖₊⁻¹ := by
  classical
  induction α using WellFoundedLT.induction with | _ α ih
  rw [MvPowerSeries.coeff_inv]; split
  · simp [*]
  rw [nnnorm_mul, nnnorm_neg, nnnorm_inv, mul_assoc]
  refine mul_le_of_le_one_right' ((mul_le_mul_left (nnnorm_sum_le_sup_nnnorm ..) _).trans ?_)
  rw [NNReal.finset_sup_mul]
  refine Finset.sup_le fun p m => ?_
  obtain rfl := mem_antidiagonal.1 m
  split
  next l => rw [nnnorm_mul, map_add, pow_add, mul_mul_mul_comm]; exact (mul_le_mul' (h _) (ih _ l)).trans mul_inv_le_one
  simp

end

variable [Datum] {σ : Type*} [Fintype σ] {F : MvPowerSeries σ Cl} {x : σ → Cl} {v : Cl} {r s B : ℝ≥0}

theorem Sums.inv (a : Sums F x v) (n : F.constantCoeff ≠ 0) (m : ∀ i, ‖x i‖₊ ≤ r) (l : r < s)
    (h : ∀ α, ‖coeff α F‖₊ * s ^ α.degree ≤ ‖F.constantCoeff‖₊) : Sums F⁻¹ x v⁻¹ := by
  let ι := algebraMap Cl ℂ_[ℓ]
  have e {F v} : Sums (.map ι F) (fun i => ι (x i)) (ι v) ↔ Sums F x v := by
    refine .trans ?_ ((algebraMap_isometry Cl ℂ_[ℓ]).isEmbedding.isInducing.hasSum_iff _ _)
    simp only [Sums, comp_def, map_mul, map_prod, map_pow, MvPowerSeries.coeff_map, ι]
  obtain ⟨w, b⟩ : ∃ w, Sums (.map ι F⁻¹) (fun i => ι (x i)) w := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    have d : Tendsto (fun α : σ →₀ ℕ => α.degree) cofinite atTop :=
      tendsto_atTop.2 fun n => (Finsupp.finite_of_degree_le n).eventually_cofinite_notMem.mono fun _ h => Nat.le_of_not_le h
    have t := ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one l.pos).2 l)).comp d).const_mul ‖F.constantCoeff‖₊⁻¹
    rw [mul_zero] at t
    refine squeeze_zero_norm (fun α => ?_) (NNReal.tendsto_coe.2 t)
    simp only [MvPowerSeries.coeff_map, ← map_pow, ← map_prod, ← map_mul]
    rw [norm_algebraMap', ← coe_nnnorm, NNReal.coe_le_coe]
    refine (nnnorm_monomial_le m _ α).trans (le_of_eq_of_le ?_ (mul_le_mul_left (coeff_inv_le h α) _))
    rw [mul_assoc, comp_apply, ← mul_pow, mul_div_cancel₀ _ l.pos.ne']
  have c := (e.2 a).mul b
  rw [← map_mul, F.mul_inv_cancel n, map_one, ← map_one MvPowerSeries.C] at c
  rwa [← e, map_inv₀, inv_eq_of_mul_eq_one_right (HasSum.unique c (sums_C 1))]

variable {P : Type} [Leaf P] {𝕜 : Coef} {f g : P → Cl} {y z : P}

namespace IsFn

end IsFn
end SteinbergRankThree.Half
