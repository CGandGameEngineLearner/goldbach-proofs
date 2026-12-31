import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Base
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Poisson

noncomputable section
namespace HC10
open MeasureTheory ProbabilityTheory Air495
open scoped ENNReal Classical

variable {A : Type} [MeasurableSpace A] {m : ℕ}

def block (q : A → Fin m) (w : List A) (j : Fin m) : List A :=
  w.filter (fun x => decide (q x = j))

omit [MeasurableSpace A] in
lemma block_cons (q : A → Fin m) (a : A) (w : List A) (j : Fin m) :
    block q (a :: w) j = if q a = j then a :: block q w j else block q w j := by
  by_cases h : q a = j <;> simp [block, h]

lemma block_meas (q : A → Fin m) (hq : Measurable q) : Measurable (block q) := by
  apply Measurable.of_eval
  intro j
  apply (listMeas _).mpr
  intro n
  induction n with
  | zero =>
    simp only [List.ofFn_zero]
    exact measurable_const
  | succ n ih =>
    simp only [List.ofFn_succ, block_cons]
    have ht : Measurable (fun v : Fin (n+1) → A => block q (List.ofFn (fun i => v i.succ)) j) :=
      ih.comp (f := fun v : Fin (n+1) → A => fun i : Fin n => v i.succ) (Measurable.of_eval fun i => measurable_pi_apply i.succ)
    exact Measurable.ite (measurableSet_eq_fun (hq.comp (measurable_pi_apply 0)) measurable_const)
      (consMeas.comp ((measurable_pi_apply 0).prodMk ht)) ht

variable (μ : Measure A) (D : ℝ) (q : A → Fin m)

def mass (j : Fin m) : ℝ := D * μ.real {x | q x = j}

def atom (j : Fin m) : Measure A :=
  if μ {x | q x = j} = 0 then μ else ProbabilityTheory.cond μ {x | q x = j}

def cells (j : Fin m) : Measure (List A) :=
  law (atom μ q j) (mass μ D q j)

lemma mass_nonneg (hD : 0 < D) (j : Fin m) : 0 ≤ mass μ D q j :=
  mul_nonneg hD.le measureReal_nonneg

variable [IsProbabilityMeasure μ]

instance atom_prob (j : Fin m) : IsProbabilityMeasure (atom μ q j) := by
  unfold atom
  split
  · infer_instance
  · exact cond_isProbabilityMeasure (by assumption)

lemma law_prob_all (v : ℝ) : IsProbabilityMeasure (law μ v) := by
  unfold law
  apply isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
  exact ae_of_all _ fun _ => by unfold iid; infer_instance

instance cells_prob (j : Fin m) : IsProbabilityMeasure (cells μ D q j) :=
  law_prob_all _ _

lemma cell_int (j : Fin m) (F : A → ℝ) :
    mass μ D q j * (∫ x, F x ∂atom μ q j) = D * ∫ x in {x | q x = j}, F x ∂μ := by
  unfold mass atom
  split
  next h =>
    simp [measureReal_def, h, Measure.restrict_eq_zero.mpr h]
  next h =>
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, measureReal_def,
      ENNReal.toReal_inv, mul_assoc, ← mul_assoc (μ _).toReal,
      mul_inv_cancel₀ (ENNReal.toReal_pos h (measure_ne_top μ _)).ne', one_mul]

lemma cell_count (hD : 0 < D) (j : Fin m) (k : ℕ) :
    (cells μ D q j).real {w | w.length = k} =
      Real.exp (-(mass μ D q j)) * mass μ D q j ^ k / (k.factorial : ℝ) := by
  have h := congrArg (fun ν : Measure ℕ => ν.real {k}) (lawLength (atom μ q j) (mass μ D q j))
  change ((law (atom μ q j) (mass μ D q j)).map List.length).real {k} = _ at h
  rw [map_measureReal_apply lawLengthM (measurableSet_singleton k), poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mass_nonneg μ D q hD j)] at h
  exact h

end HC10
end
