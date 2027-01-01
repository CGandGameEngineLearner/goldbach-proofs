import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeClosed
import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourConclusion

noncomputable section
namespace FTOD.Lee
open Finset

variable {A : Type} [Fintype A]

def down (u : A → Bool) : ℕ := (univ.filter fun i => u i = false).card

lemma down_le (u : A → Bool) : down u ≤ Fintype.card A := by
  simpa only [down,card_univ] using card_filter_le (s := univ) (fun i => u i = false)

lemma down_full (u : A → Bool) : down u = Fintype.card A ↔ u = fun _ => false := by
  rw [down, ← card_univ, card_filter_eq_iff]
  exact ⟨fun h => funext fun i => h i (mem_univ _),fun h i _ => congrFun h i⟩

lemma spin_exact (u : A → Bool) : spinSum u = (Fintype.card A:ℝ) / 2 - (down u:ℝ) := by
  have he (i : A) : spinValue (u i) = 1/2 - (if u i = false then 1 else 0) := by
    cases u i <;> norm_num [spinValue]
  simp only [spinSum,he,sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_filter,down]
  ring

lemma tag_pow (u : A → Bool) (z : ℂ) : (∏ i, tag z (u i)) = z ^ down u := by
  rw [down, ← prod_const,prod_filter]
  exact prod_congr rfl fun i _ => by cases u i <;> simp [tag]

variable [DecidableEq A]

/-- The down-spin polynomial, indexed by configurations and allowing
repeated roots. -/
def fieldPoly (M : Mat A) : Polynomial ℂ :=
  ∑ u, Polynomial.C (M u u:ℂ) * Polynomial.X ^ down u

lemma poly_eval (M : Mat A) (z : ℂ) : (fieldPoly M).eval z = diagVal M z := by
  simp only [fieldPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, diagVal, tag_pow]

lemma coeff_full (M : Mat A) :
    (fieldPoly M).coeff (Fintype.card A) =
      (M (fun _ => false) (fun _ => false) : ℂ) := by
  rw [fieldPoly,Polynomial.finsetSum_coeff,Fintype.sum_eq_single (fun _ => false)]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left ((down_full _).mpr rfl).symm]
  intro v hv
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (Ne.symm (mt (down_full v).mp hv))]

namespace Good
variable {M : Mat A} (h : Good M)
include h

lemma coeff_ne : (fieldPoly M).coeff (Fintype.card A) ≠ 0 := by
  rw [coeff_full, Complex.ofReal_ne_zero]
  exact (zero_lt_one.trans_le (h.diag _)).ne'

lemma poly_ne : fieldPoly M ≠ 0 := by
  intro he
  exact h.coeff_ne (by rw [he,Polynomial.coeff_zero])

lemma degree : (fieldPoly M).natDegree = Fintype.card A := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero h.coeff_ne)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow _).le.trans (down_le i))

lemma reciprocal {z : ℂ} (hz : z ≠ 0) :
    z ^ Fintype.card A * diagVal M z⁻¹ = diagVal M z := by
  let e : (A → Bool) ≃ (A → Bool) :=
    Function.Involutive.toPerm invertSpin (fun u => by funext i; simp [invertSpin])
  rw [diagVal,diagVal,mul_sum]
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change _ = (M (invertSpin u) (invertSpin u) : ℂ) * ∏ i, tag z (invertSpin u i)
  rw [h.flip, mul_left_comm, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine congrArg ((M u u:ℂ) * ·) (prod_congr rfl fun i _ => ?_)
  unfold invertSpin
  cases u i <;> simp [tag,hz]

lemma diag_one_ne : diagVal M 1 ≠ 0 := by
  have he : 0 < ∑ u, M u u := sum_pos (fun i _ => zero_lt_one.trans_le (h.diag i)) univ_nonempty
  have hx : diagVal M 1 = ((∑ u, M u u : ℝ) : ℂ) := by
    simp only [diagVal,tag_pow,one_pow,mul_one,Complex.ofReal_sum]
  rw [hx]
  exact Complex.ofReal_ne_zero.mpr he.ne'

theorem root_unit {z : ℂ} (hz : z ∈ (fieldPoly M).roots) : ‖z‖ = 1 ∧ z ≠ 1 := by
  have hz0 : (fieldPoly M).eval z = 0 := (Polynomial.mem_roots h.poly_ne).mp hz
  rw [poly_eval] at hz0
  have hlo : 1 ≤ ‖z‖ := le_of_not_gt fun he => h.stable.diag_ne he hz0
  refine ⟨le_antisymm ?_ hlo,fun he => h.diag_one_ne (he ▸ hz0)⟩
  by_contra! hh
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hh)
  have hc := h.reciprocal hn
  rw [hz0] at hc
  exact h.stable.diag_ne (z := z⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hh)
    ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hn))

end Good

private lemma list_prod (l : List ℂ) (z : ℂ) :
    (l.map (fun w => z - w)).prod = ∏ j : Fin l.length, (z - l.get j) := by
  have h := congrArg (List.map fun w => z - w) (List.ofFn_get l)
  rw [List.map_ofFn] at h
  rw [← h, List.prod_ofFn]
  rfl

def roots (M : Mat A) := (fieldPoly M).roots.toList

lemma root_count {M : Mat A} (h : Good M) : (roots M).length = Fintype.card A := by
  rw [roots,Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,h.degree]

lemma root_prod (M : Mat A) (z : ℂ) :
    diagVal M z = (fieldPoly M).leadingCoeff *
      ∏ j : Fin (roots M).length, (z - (roots M).get j) := by
  rw [← poly_eval, (IsAlgClosed.splits _).eval_eq_prod_roots, ← list_prod,
    ← Multiset.prod_coe, ← Multiset.map_coe, roots, Multiset.coe_toList]

end FTOD.Lee

end

noncomputable section
namespace FTOD.Lee
open Finset NormedSpace

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Real-axis evaluation with the common positive partition factor in the
denominator. -/
def row (M : Mat A) (t Z₀ x : ℝ) : ℝ :=
  ∑ u, M u u / Z₀ * Real.exp (t*x * spinSum u)

lemma row_trace (M : Mat A) (t Z₀ x : ℝ) :
    row M t Z₀ x = Matrix.trace (M * exp ((t*x) • spinM A)) / Z₀ := by
  rw [spin_exp_diag, Matrix.trace, sum_div]
  exact sum_congr rfl fun u _ => by
    rw [Matrix.diag_apply, Matrix.mul_diagonal, div_mul_eq_mul_div]

namespace Good
variable {M : Mat A} (h : Good M)
include h

lemma row_pos (t : ℝ) {Z₀ : ℝ} (hZ : 0 < Z₀) (x : ℝ) : 0 < row M t Z₀ x :=
  sum_pos (fun u _ => mul_pos (div_pos (zero_lt_one.trans_le (h.diag u)) hZ)
    (Real.exp_pos _)) univ_nonempty

omit h in
private lemma normalize (M : Mat A) (t Z₀ x c : ℝ) :
    (∑ u, M u u / Z₀ * Real.exp (t*x * spinSum u - c)) =
      row M t Z₀ x / Real.exp c := by
  simp only [row, sum_div, Real.exp_sub, mul_div_assoc]

lemma row_convex (t : ℝ) {T Z₀ : ℝ} (hT : 0 < T) (hZ : 0 < Z₀) :
    ConvexOn ℝ Set.univ (fieldRate T (row M t Z₀)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let c := Real.log (row M t Z₀ x)
  let d := Real.log (row M t Z₀ y)
  have hl : (∑ u, M u u / Z₀ * Real.exp (t*(a*x+b*y) * spinSum u - (a*c+b*d))) ≤
      a * (∑ u, M u u / Z₀ * Real.exp (t*x * spinSum u - c)) +
      b * (∑ u, M u u / Z₀ * Real.exp (t*y * spinSum u - d)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have he := convexOn_exp.2 (Set.mem_univ (t*x * spinSum u - c))
      (Set.mem_univ (t*y * spinSum u - d)) ha hb hab
    simp only [smul_eq_mul] at he
    rw [show t*(a*x+b*y) * spinSum u - (a*c+b*d) =
        a*(t*x * spinSum u - c)+b*(t*y * spinSum u - d) by ring,
      mul_left_comm a, mul_left_comm b, ← mul_add]
    exact mul_le_mul_of_nonneg_left he (div_nonneg (h.nn u u) hZ.le)
  rw [normalize,normalize,normalize,show Real.exp c = _ from Real.exp_log (h.row_pos t hZ x),
    show Real.exp d = _ from Real.exp_log (h.row_pos t hZ y),
    div_self (h.row_pos t hZ x).ne',div_self (h.row_pos t hZ y).ne',mul_one,mul_one,hab] at hl
  have he := (Real.log_le_iff_le_exp (h.row_pos t hZ _)).mpr
    ((div_le_one (Real.exp_pos _)).mp hl)
  simp only [fieldRate, smul_eq_mul, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right he hT.le

omit h [DecidableEq A] in
private lemma scalar_exp (t x : ℝ) (u : A → Bool) :
    Real.exp (t*x * spinSum u) = Real.exp (t*(Fintype.card A:ℝ)*x/2) *
      Real.exp (-(t*x)) ^ down u := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, spin_exact]
  congr 1
  ring

omit h in
private lemma eval_row (M : Mat A) (t Z₀ x : ℝ) :
    (row M t Z₀ x : ℂ) = (Real.exp (t*(Fintype.card A:ℝ)*x/2) : ℂ) *
      ((Z₀:ℂ)⁻¹ * diagVal M (Real.exp (-(t*x)):ℂ)) := by
  unfold row diagVal
  rw [Complex.ofReal_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [scalar_exp, tag_pow, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, div_eq_mul_inv]
  ring

lemma factorization {t T Z₀ : ℝ} (hZ : 0 < Z₀) (he : T = t*(Fintype.card A:ℝ)) :
    Nonempty (RootField t T (row M t Z₀)) := by
  have hp : 0 < ‖(fieldPoly M).leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr h.poly_ne)
  have hu (j : Fin (roots M).length) : ‖(roots M).get j‖ = 1 ∧ (roots M).get j ≠ 1 :=
    h.root_unit (Multiset.mem_toList.mp (List.get_mem _ _))
  refine ⟨⟨(roots M).length, (roots M).get, Z₀⁻¹ * ‖(fieldPoly M).leadingCoeff‖,
    mul_pos (inv_pos.mpr hZ) hp, by rw [root_count h,he], fun j => (hu j).1,
    fun j => (hu j).2, ?_⟩⟩
  intro x
  have hv := congrArg norm (eval_row M t Z₀ x)
  rw [root_prod,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.row_pos t hZ x),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_mul, norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ,
    norm_mul,norm_prod, ← mul_assoc Z₀⁻¹, ← he] at hv
  exact hv

end Good
end FTOD.Lee

end
