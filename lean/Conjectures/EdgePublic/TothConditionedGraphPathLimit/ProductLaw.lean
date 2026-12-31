import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Base

noncomputable section
namespace GPathBridge.Multi

open MeasureTheory

variable {d r : ℕ}

abbrev Family (d r : ℕ) := Fin r → Q → Y d

def take (w : Fin r → W d) : Family d r := fun i => w i 0

lemma take_meas : Measurable (take (d := d) (r := r)) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i)

def joint (r : ℕ) (κ : Measure (W d)) : Measure (Family d r) :=
  (Measure.pi (fun _ : Fin r => κ)).map take

instance joint_probability (r : ℕ) (κ : Measure (W d)) [IsProbabilityMeasure κ] :
    IsProbabilityMeasure (joint r κ) :=
  ⟨by rw [joint, Measure.map_apply take_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem joint_char {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    (n : ℕ) (t : Fin n → Q) (u : Fin n → Fin r → Y d) :
    (∫ w, Complex.exp (Complex.I*((∑ j, ∑ i, ∑ a, u j i a * w i (t j) a : ℝ):ℂ)) ∂joint r κ) =
      ((Real.exp (-(∑ j, ∑ l, ∑ i, ∑ a, u j i a*u l i a*
        (min ((t j).val:ℝ) ((t l).val:ℝ)-((t j).val:ℝ)*((t l).val:ℝ))))):ℂ) := by
  let f (i : Fin r) (w : W d) := Complex.exp (Complex.I *
    ((∑ j, ∑ a, u j i a * w 0 (t j) a : ℝ) : ℂ))
  let C := fun (j l : Fin n) (i : Fin r) => ∑ a, u j i a*u l i a*
    (min ((t j).val:ℝ) ((t l).val:ℝ)-((t j).val:ℝ)*((t l).val:ℝ))
  have row (i : Fin r) : (∫ w, f i w ∂κ) = (Real.exp (-(∑ j, ∑ l, C j l i)) : ℂ) := by
    simpa only [Fin.sum_univ_one] using hκ n t (fun j _ => u j i)
  have factor (w : Fin r → W d) :
      Complex.exp (Complex.I * ((∑ j, ∑ i, ∑ a, u j i a * take w i (t j) a : ℝ) : ℂ)) =
        ∏ i, f i (w i) := by
    rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    rfl
  rw [joint, integral_map take_meas.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  simp_rw [factor]
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [row]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 3
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end GPathBridge.Multi
end
