import Mathlib
import Conjectures.SquarePacking.RotatedSquareContainment

open MeasureTheory

theorem Conjectures.Cuts.Taskfdc8d1698ebb7874a9b6aab4 :
  ∀ x1 ≤ (4661 / 1000 : ℝ), x1 ^ (2 : ℕ) < (17 : ℝ) → ¬∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)) := by
  intro x1 hx hx2 h
  obtain ⟨x4, x5, x6, x7, hfit, hdisj⟩ := h
  -- the Haar-measure structure on `Fin 2 → ℝ`
  haveI : MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin 2)
  -- the inside-set of square `i`
  set S : Fin 17 → Set (Fin 2 → ℝ) := fun (i : Fin 17) => {p : Fin 2 → ℝ |
    |x6 i * (p 0 - x4 i) + x7 i * (p 1 - x5 i)| < (1 / 2 : ℝ) ∧
    |(-x7 i) * (p 0 - x4 i) + x6 i * (p 1 - x5 i)| < (1 / 2 : ℝ)} with hS
  -- the open unit square
  set sq : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) with hsqdef
  -- volume of the open unit square
  have hsq : volume sq = 1 := by
    rw [hsqdef, Real.volume_pi_Ioo, Fin.prod_univ_two]
    norm_num
  -- formula for the rotation matrix acting on a vector
  have hMv : ∀ (i : Fin 17) (v : Fin 2 → ℝ),
      (Matrix.toLin' (!![x6 i, x7 i; -x7 i, x6 i] : Matrix (Fin 2) (Fin 2) ℝ)) v
        = ![x6 i * v 0 + x7 i * v 1, (-x7 i) * v 0 + x6 i * v 1] := by
    intro i v
    ext k
    rw [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
    fin_cases k <;>
      simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  -- membership in the open unit square
  have hboxmem : ∀ q : Fin 2 → ℝ, q ∈ sq ↔ |q 0| < (1 / 2 : ℝ) ∧ |q 1| < (1 / 2 : ℝ) := by
    intro q
    constructor
    · intro hq
      rw [hsqdef, Set.mem_univ_pi] at hq
      exact ⟨by have h := hq 0; simpa [Set.mem_Ioo, abs_lt] using h,
        by have h := hq 1; simpa [Set.mem_Ioo, abs_lt] using h⟩
    · rintro ⟨h0, h1⟩
      rw [hsqdef, Set.mem_univ_pi]
      intro k
      fin_cases k
      · simpa [Set.mem_Ioo, abs_lt] using h0
      · simpa [Set.mem_Ioo, abs_lt] using h1
  -- `S i` as a translate of `f i ⁻¹' sq`
  have hSform : ∀ i, S i = (fun p : Fin 2 → ℝ => p + (-(![x4 i, x5 i] : Fin 2 → ℝ)))
      ⁻¹' ((Matrix.toLin' (!![x6 i, x7 i; -x7 i, x6 i] : Matrix (Fin 2) (Fin 2) ℝ)) ⁻¹' sq) := by
    intro i
    ext p
    simp only [Set.mem_preimage, hS, Set.mem_setOf_eq, hMv, hboxmem, Pi.add_apply, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sub_eq_add_neg, neg_mul]
  -- volume of each inside-set is 1 (rotation with determinant 1)
  have hvol : ∀ i, volume (S i) = 1 := by
    intro i
    have hunit : x6 i ^ 2 + x7 i ^ 2 = 1 := (hfit i).1
    have hdet : LinearMap.det (Matrix.toLin'
        (!![x6 i, x7 i; -x7 i, x6 i] : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      rw [LinearMap.det_toLin', Matrix.det_fin_two_of]
      nlinarith [hunit]
    have hdetne : LinearMap.det (Matrix.toLin'
        (!![x6 i, x7 i; -x7 i, x6 i] : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 := by
      rw [hdet]
      norm_num
    rw [hSform i, measure_preimage_add_right,
      Measure.addHaar_preimage_linearMap (μ := volume) hdetne, hdet, hsq]
    norm_num
  -- measurability
  have hmeas : ∀ i, MeasurableSet (S i) := by
    intro i
    have h1 : MeasurableSet
        {p : Fin 2 → ℝ | |x6 i * (p 0 - x4 i) + x7 i * (p 1 - x5 i)| < (1 / 2 : ℝ)} := by
      have hc : Continuous
          (fun p : Fin 2 → ℝ => |x6 i * (p 0 - x4 i) + x7 i * (p 1 - x5 i)|) := by fun_prop
      exact measurableSet_lt hc.measurable measurable_const
    have h2 : MeasurableSet
        {p : Fin 2 → ℝ | |(-x7 i) * (p 0 - x4 i) + x6 i * (p 1 - x5 i)| < (1 / 2 : ℝ)} := by
      have hc : Continuous
          (fun p : Fin 2 → ℝ => |(-x7 i) * (p 0 - x4 i) + x6 i * (p 1 - x5 i)|) := by fun_prop
      exact measurableSet_lt hc.measurable measurable_const
    have h3 := h1.inter h2
    have hSeq : S i = {p : Fin 2 → ℝ | |x6 i * (p 0 - x4 i) + x7 i * (p 1 - x5 i)| < (1 / 2 : ℝ)} ∩
        {p : Fin 2 → ℝ | |(-x7 i) * (p 0 - x4 i) + x6 i * (p 1 - x5 i)| < (1 / 2 : ℝ)} := by
      ext p
      simp [hS]
    rw [hSeq]
    exact h3
  -- pairwise disjointness
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 17))) S := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun p hp hq =>
      hdisj i j hij (p 0) (p 1) (by simpa [hS, neg_mul] using hp) (by simpa [hS, neg_mul] using hq)
  -- each inside-set is contained in the box `[0,x1]²`
  have hcont : ∀ i, S i ⊆ Set.Icc (0 : Fin 2 → ℝ) (fun _ => x1) := by
    intro i p hp
    have hunit : x6 i ^ 2 + x7 i ^ 2 = 1 := (hfit i).1
    set u : ℝ := x6 i * (p 0 - x4 i) + x7 i * (p 1 - x5 i) with hu
    set v : ℝ := (-x7 i) * (p 0 - x4 i) + x6 i * (p 1 - x5 i) with hv
    have hp' : |u| < 1 / 2 ∧ |v| < 1 / 2 := by
      rw [hu, hv]
      simpa [hS] using hp
    have huu : u ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.1 (le_of_lt hp'.1)
    have hvv : v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.1 (le_of_lt hp'.2)
    have hR := (Conjectures.SquarePacking.RotatedSquareContainment x1 (x4 i) (x5 i)
      (x6 i) (x7 i) hunit).mpr
      ⟨(hfit i).2.1, (hfit i).2.2.1, (hfit i).2.2.2.1, (hfit i).2.2.2.2⟩
    obtain ⟨hA1, hA2, hB1, hB2⟩ := hR u huu v hvv
    have hd0 : p 0 - x4 i = x6 i * u - x7 i * v := by
      rw [hu, hv]
      linear_combination (x4 i - p 0) * hunit
    have hd1 : p 1 - x5 i = x7 i * u + x6 i * v := by
      rw [hu, hv]
      linear_combination (x5 i - p 1) * hunit
    have hp0 : p 0 = x4 i + x6 i * u - x7 i * v := by linarith
    have hp1 : p 1 = x5 i + x7 i * u + x6 i * v := by linarith
    rw [Set.mem_Icc]
    constructor
    · intro k; fin_cases k <;> simp <;> linarith
    · intro k; fin_cases k <;> simp <;> linarith
  -- `0 ≤ x1` (needed only to compute the volume of the box)
  have hx1_nonneg : 0 ≤ x1 := by
    have hunit : x6 0 ^ 2 + x7 0 ^ 2 = 1 := (hfit 0).1
    have h2 : |x6 0| + |x7 0| ≤ 2 * x4 0 := (hfit 0).2.1
    have h3 : |x6 0| + |x7 0| ≤ 2 * (x1 - x4 0) := (hfit 0).2.2.1
    have hS1 : |x6 0| + |x7 0| ≤ x1 := by linarith
    have hS2 : (1 : ℝ) ^ 2 ≤ (|x6 0| + |x7 0|) ^ 2 := by
      nlinarith [sq_abs (x6 0), sq_abs (x7 0), abs_nonneg (x6 0), abs_nonneg (x7 0),
        mul_nonneg (abs_nonneg (x6 0)) (abs_nonneg (x7 0))]
    have hS3 : (1 : ℝ) ≤ |x6 0| + |x7 0| :=
      (sq_le_sq₀ (by norm_num) (by positivity)).1 hS2
    linarith
  -- volume of the containing box
  have hboxvol : volume (Set.Icc (0 : Fin 2 → ℝ) (fun _ => x1)) = ENNReal.ofReal (x1 ^ 2) := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [Pi.zero_apply, sub_zero]
    rw [← ENNReal.ofReal_mul hx1_nonneg]
    congr 1
    ring
  -- 17 = ∑ vol (S i)
  have hsum17 : (∑ i : Fin 17, volume (S i)) = (17 : ENNReal) := by
    simp [hvol]
  have hstep : volume (⋃ i ∈ (Finset.univ : Finset (Fin 17)), S i)
      = ∑ i : Fin 17, volume (S i) := by
    rw [measure_biUnion_finset hdis (fun i _ => hmeas i)]
  have hle : volume (⋃ i ∈ (Finset.univ : Finset (Fin 17)), S i)
      ≤ volume (Set.Icc (0 : Fin 2 → ℝ) (fun _ => x1)) := by
    apply measure_mono
    intro p hp
    simp at hp
    obtain ⟨i, hi⟩ := hp
    exact hcont i hi
  have h17 : (17 : ENNReal) ≤ volume (Set.Icc (0 : Fin 2 → ℝ) (fun _ => x1)) := by
    calc (17 : ENNReal) = ∑ i : Fin 17, volume (S i) := hsum17.symm
      _ = volume (⋃ i ∈ (Finset.univ : Finset (Fin 17)), S i) := hstep.symm
      _ ≤ volume (Set.Icc (0 : Fin 2 → ℝ) (fun _ => x1)) := hle
  have hfin : (17 : ℝ) ≤ x1 ^ 2 := by
    have hb : volume (Set.Icc (0 : Fin 2 → ℝ) (fun _ => x1)) ≠ ⊤ := by
      rw [hboxvol]
      exact ENNReal.ofReal_ne_top
    have hmono := ENNReal.toReal_mono hb h17
    rw [hboxvol, ENNReal.toReal_ofReal (by positivity)] at hmono
    simpa using hmono
  linarith