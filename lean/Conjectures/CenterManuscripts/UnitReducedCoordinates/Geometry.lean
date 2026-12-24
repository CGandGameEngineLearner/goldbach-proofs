import Mathlib

open MeasureTheory Submodule
open scoped Pointwise Function

namespace UnitReducedCoordinates

section DeterminantMinor

/-- An `n × n` real matrix whose every column has entries in `{-1, 0, 1}`, at most one `+1`,
and at most one `-1`, has `|det| ≤ 1`. (Poincaré's total unimodularity lemma.) -/
lemma abs_det_le_one_of_incidence : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ j : Fin n,
      (∀ i : Fin n, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
      (Finset.univ.filter (fun i : Fin n => A i j = 1)).card ≤ 1 ∧
      (Finset.univ.filter (fun i : Fin n => A i j = -1)).card ≤ 1) →
    |A.det| ≤ 1
  | 0, _, _ => by simp
  | n + 1, A, hA => by
    by_cases hzero : ∃ j : Fin (n + 1), ∀ i : Fin (n + 1), A i j = 0
    · obtain ⟨j, hj⟩ := hzero
      rw [Matrix.det_eq_zero_of_column_eq_zero j hj, abs_zero]
      norm_num
    by_cases hsingle : ∃ j : Fin (n + 1), ∃ i : Fin (n + 1),
        A i j ≠ 0 ∧ ∀ i' : Fin (n + 1), i' ≠ i → A i' j = 0
    · obtain ⟨j, i, hij, hrest⟩ := hsingle
      rw [Matrix.det_succ_column A j]
      have hsum : (∑ x : Fin (n + 1), (-1 : ℝ) ^ (x.1 + j.1) * A x j *
          (A.submatrix x.succAbove j.succAbove).det) =
          (-1 : ℝ) ^ (i.1 + j.1) * A i j * (A.submatrix i.succAbove j.succAbove).det := by
        refine Finset.sum_eq_single i (fun x _ hx => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
        rw [hrest x hx, mul_zero, zero_mul]
      rw [hsum, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hAij : |A i j| = 1 := by
        rcases (hA j).1 i with h0 | h1 | hm1
        · exact absurd h0 hij
        · simp [h1]
        · simp [hm1]
      rw [hAij, one_mul]
      refine abs_det_le_one_of_incidence n (A.submatrix i.succAbove j.succAbove) fun j' => ?_
      have hj' := hA (j.succAbove j')
      refine ⟨fun i' => hj'.1 (i.succAbove i'), ?_, ?_⟩
      · calc (Finset.univ.filter (fun i' : Fin n => A (i.succAbove i') (j.succAbove j') = 1)).card
            = ((Finset.univ.filter (fun i' : Fin n => A (i.succAbove i') (j.succAbove j') = 1)).image
                i.succAbove).card := (Finset.card_image_of_injective _ i.succAbove_right_injective).symm
          _ ≤ (Finset.univ.filter (fun x : Fin (n + 1) => A x (j.succAbove j') = 1)).card := by
              refine Finset.card_le_card fun x hx => ?_
              rcases Finset.mem_image.mp hx with ⟨i', hi', rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
          _ ≤ 1 := hj'.2.1
      · calc (Finset.univ.filter (fun i' : Fin n => A (i.succAbove i') (j.succAbove j') = -1)).card
            = ((Finset.univ.filter (fun i' : Fin n => A (i.succAbove i') (j.succAbove j') = -1)).image
                i.succAbove).card := (Finset.card_image_of_injective _ i.succAbove_right_injective).symm
          _ ≤ (Finset.univ.filter (fun x : Fin (n + 1) => A x (j.succAbove j') = -1)).card := by
              refine Finset.card_le_card fun x hx => ?_
              rcases Finset.mem_image.mp hx with ⟨i', hi', rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
          _ ≤ 1 := hj'.2.2
    · have hcol_sum : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), A i j = 0 := by
        intro j
        have ⟨hvals, hpos_le, hneg_le⟩ := hA j
        have hnz : ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ A i₁ j ≠ 0 ∧ A i₂ j ≠ 0 := by
          push Not at hzero hsingle
          obtain ⟨i₁, hi₁⟩ := hzero j
          obtain ⟨i₂, hne, hi₂⟩ := hsingle j i₁ hi₁
          exact ⟨i₁, i₂, hne.symm, hi₁, hi₂⟩
        obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := hnz
        set P := Finset.univ.filter (fun i : Fin (n + 1) => A i j = 1)
        set Q := Finset.univ.filter (fun i : Fin (n + 1) => A i j = -1)
        have hdisj : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        have hsub : {i₁, i₂} ⊆ P ∪ Q := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          have hxn : A x j ≠ 0 := by rcases hx with rfl | rfl <;> assumption
          rcases hvals x with h0 | h1 | hm1
          · exact absurd h0 hxn
          · exact Finset.mem_union_left Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
        have hcard_ge : 2 ≤ (P ∪ Q).card := by
          calc 2 = ({i₁, i₂} : Finset (Fin (n + 1))).card := (Finset.card_pair hne).symm
            _ ≤ (P ∪ Q).card := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hcard_ge
        have hP1 : P.card = 1 := by omega
        have hQ1 : Q.card = 1 := by omega
        have hsplit : ∑ i : Fin (n + 1), A i j = ∑ i ∈ P ∪ Q, A i j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          rcases hvals i with h0 | h1 | hm1
          · exact h0
          · exact absurd (Finset.mem_union_left Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) hi
          · exact absurd (Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)) hi
        rw [hsplit, Finset.sum_union hdisj]
        have hsP : ∑ i ∈ P, A i j = 1 := by
          rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, hP1]
          norm_num
        have hsQ : ∑ i ∈ Q, A i j = -1 := by
          rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, hQ1]
          norm_num
        rw [hsP, hsQ, add_neg_cancel]
      have hdet0 : A.det = 0 := by
        refine Matrix.det_eq_zero_of_not_linearIndependent_rows ?_
        intro hli
        have := (Fintype.linearIndependent_iff.mp hli) (fun _ => (1 : ℝ)) (by
          ext j; simp [Finset.sum_apply, hcol_sum j]) 0
        norm_num at this
      rw [hdet0, abs_zero]
      norm_num

/-- Multilinear extreme-point bound: if every column `j` of an `n × n` matrix `M` is the
restriction (via injective `row`) of a vector `x j : ι → ℝ` with `∑ x j = 0` and `∑ |x j| ≤ 2`,
then `|M.det| ≤ 1`. -/
lemma abs_det_le_one_of_zero_sum_l1_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (row : Fin n → ι) (hrow : Function.Injective row)
    (x : Fin n → ι → ℝ)
    (hsum : ∀ j, ∑ a : ι, x j a = 0)
    (hl1 : ∀ j, ∑ a : ι, |x j a| ≤ 2) :
    |(Matrix.of (fun i j => x j (row i))).det| ≤ 1 := by
  have hdecomp : ∀ (v : ι → ℝ), ∑ a : ι, v a = 0 → ∑ a : ι, |v a| ≤ 2 →
      ∃ (w : ι × ι → ℝ), (∀ pq, 0 ≤ w pq) ∧ ∑ pq : ι × ι, w pq ≤ 1 ∧
        ∀ a : ι, v a = ∑ pq : ι × ι, w pq * ((if a = pq.1 then (1 : ℝ) else 0) -
          (if a = pq.2 then (1 : ℝ) else 0)) := by
    intro v hv_sum hv_l1
    let vp : ι → ℝ := fun a => max (v a) 0
    let vn : ι → ℝ := fun a => max (-v a) 0
    have hsub : ∀ a, v a = vp a - vn a := fun a => by
      dsimp only [vp, vn]
      rcases le_or_gt 0 (v a) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    have habs : ∀ a, |v a| = vp a + vn a := fun a => by
      dsimp only [vp, vn]
      rcases le_or_gt 0 (v a) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith)]; ring
    set t := ∑ a : ι, vp a with ht_def
    have ht_eq : ∑ a : ι, vn a = t := by
      have h0 : ∑ a : ι, (vp a - vn a) = 0 := by simpa only [← hsub] using hv_sum
      rw [Finset.sum_sub_distrib] at h0
      linarith
    have ht_nn : 0 ≤ t := Finset.sum_nonneg fun a _ => le_max_right _ _
    have ht_le1 : t ≤ 1 := by
      have h2t : 2 * t = ∑ a : ι, |v a| := by
        simp_rw [habs, Finset.sum_add_distrib, ht_eq]; ring
      linarith
    by_cases ht0 : t = 0
    · refine ⟨fun _ => 0, fun _ => le_rfl, by simp, fun a => ?_⟩
      have hvp0 : vp a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => le_max_right _ _)).mp ht0 a (Finset.mem_univ a)
      have hvn0 : vn a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => le_max_right _ _)).mp (ht_eq.trans ht0) a (Finset.mem_univ a)
      simp [hsub a, hvp0, hvn0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      refine ⟨fun pq => vp pq.1 * vn pq.2 / t,
        fun pq => div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) ht_pos.le, ?_, ?_⟩
      · calc ∑ pq : ι × ι, vp pq.1 * vn pq.2 / t
            = (∑ p : ι, ∑ q : ι, vp p * vn q) / t := by
                rw [Fintype.sum_prod_type, Finset.sum_div]
                congr 1 with p; rw [Finset.sum_div]
          _ = (∑ p : ι, vp p * (∑ q : ι, vn q)) / t := by
                congr 1; congr 1 with p; rw [Finset.mul_sum]
          _ = (t * t) / t := by rw [ht_eq, ← Finset.sum_mul]
          _ = t := by field_simp [ht_pos.ne']
          _ ≤ 1 := ht_le1
      · intro a
        rw [Fintype.sum_prod_type]
        have hcalc : ∀ p : ι, ∑ q : ι, vp p * vn q / t *
            ((if a = p then (1 : ℝ) else 0) - (if a = q then (1 : ℝ) else 0)) =
            (if a = p then vp p else 0) - vp p * vn a / t := by
          intro p
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ q : ι, vp p * vn q / t * (if a = p then (1 : ℝ) else 0) =
              if a = p then vp p else 0 := by
            by_cases hap : a = p
            · simp only [hap, ↓reduceIte, mul_one]
              rw [← Finset.sum_div, ← Finset.mul_sum, ht_eq]
              field_simp [ht_pos.ne']
            · simp [hap]
          have h2 : ∑ q : ι, vp p * vn q / t * (if a = q then (1 : ℝ) else 0) =
              vp p * vn a / t := by simp
          rw [h1, h2]
        simp_rw [hcalc, Finset.sum_sub_distrib]
        have h1 : ∑ p : ι, (if a = p then vp p else 0) = vp a := by simp
        have h2 : ∑ p : ι, vp p * vn a / t = vn a := by
          rw [← Finset.sum_div, ← Finset.sum_mul, ← ht_def]
          field_simp [ht_pos.ne']
        rw [h1, h2, hsub a]
  have isIncCol : ∀ (p q : ι),
      let c : Fin n → ℝ := fun i => (if row i = p then (1 : ℝ) else 0) - (if row i = q then (1 : ℝ) else 0)
      (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧
      (Finset.univ.filter (fun i => c i = 1)).card ≤ 1 ∧
      (Finset.univ.filter (fun i => c i = -1)).card ≤ 1 := by
    intro p q
    refine ⟨fun i => by by_cases h1 : row i = p <;> by_cases h2 : row i = q <;> by_cases h3 : p = q <;> simp_all, ?_, ?_⟩
    · refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      dsimp only at h1 h2
      have hp1 : row i₁ = p := by
        by_contra h
        by_cases hq : row i₁ = q
        · rw [if_neg h, if_pos hq] at h1; norm_num at h1
        · rw [if_neg h, if_neg hq] at h1; norm_num at h1
      have hp2 : row i₂ = p := by
        by_contra h
        by_cases hq : row i₂ = q
        · rw [if_neg h, if_pos hq] at h2; norm_num at h2
        · rw [if_neg h, if_neg hq] at h2; norm_num at h2
      exact hrow (hp1.trans hp2.symm)
    · refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      dsimp only at h1 h2
      have hq1 : row i₁ = q := by
        by_contra h
        by_cases hp : row i₁ = p
        · rw [if_pos hp, if_neg h] at h1; norm_num at h1
        · rw [if_neg hp, if_neg h] at h1; norm_num at h1
      have hq2 : row i₂ = q := by
        by_contra h
        by_cases hp : row i₂ = p
        · rw [if_pos hp, if_neg h] at h2; norm_num at h2
        · rw [if_neg hp, if_neg h] at h2; norm_num at h2
      exact hrow (hq1.trans hq2.symm)
  have hstep : ∀ (k : ℕ) (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ j : Fin n, j.1 < k →
        (∀ i, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) ∧
        (Finset.univ.filter (fun i => M i j = 1)).card ≤ 1 ∧
        (Finset.univ.filter (fun i => M i j = -1)).card ≤ 1) →
      (∀ j : Fin n, k ≤ j.1 → ∀ i, M i j = x j (row i)) →
      |M.det| ≤ 1 := by
    intro k
    induction hrem : n - k generalizing k with
    | zero =>
      intro hk M hgood _
      exact abs_det_le_one_of_incidence n M fun j => hgood j (by omega)
    | succ m ih =>
      intro hk M hgood hrest
      let j₀ : Fin n := ⟨k, by omega⟩
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hdecomp (x j₀) (hsum j₀) (hl1 j₀)
      let colVec (pq : ι × ι) : Fin n → ℝ :=
        fun i => (if row i = pq.1 then (1 : ℝ) else 0) - (if row i = pq.2 then (1 : ℝ) else 0)
      have hdet_lin : M.det = ∑ pq : ι × ι, w pq * (M.updateCol j₀ (colVec pq)).det := by
        have hcol_eq : (fun i => M i j₀) = ∑ pq : ι × ι, w pq • colVec pq := by
          ext i
          rw [hrest j₀ le_rfl i, hw_eq (row i)]
          simp [colVec, smul_eq_mul]
        have hdet_upd : ∀ (g : Fin n → ℝ), (M.updateCol j₀ g).det =
            Matrix.detRowAlternating (Function.update (fun i j => M j i) j₀ g) := by
          intro g
          rw [← Matrix.det_transpose]
          congr 1; ext i j
          by_cases h : i = j₀
          · subst h; simp [Matrix.transpose_apply]
          · simp [Matrix.transpose_apply, h]
        have hM_det : M.det = Matrix.detRowAlternating (Function.update (fun i j => M j i) j₀ (fun i => M i j₀)) := by
          have := hdet_upd (fun i => M i j₀)
          have heq : M.updateCol j₀ (fun i => M i j₀) = M := by
            ext i j; by_cases h : j = j₀ <;> simp [h]
          rwa [heq] at this
        rw [hM_det, hcol_eq]
        change Matrix.detRowAlternating.toMultilinearMap
          (Function.update (fun i j => M j i) j₀ (∑ pq : ι × ι, w pq • colVec pq)) = _
        rw [Matrix.detRowAlternating.toMultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [Matrix.detRowAlternating.toMultilinearMap.map_update_smul, smul_eq_mul]
        congr 1
        exact (hdet_upd (colVec pq)).symm
      rw [hdet_lin]
      calc |∑ pq : ι × ι, w pq * (M.updateCol j₀ (colVec pq)).det|
          ≤ ∑ pq : ι × ι, |w pq * (M.updateCol j₀ (colVec pq)).det| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ pq : ι × ι, w pq * |(M.updateCol j₀ (colVec pq)).det| := by
            refine Finset.sum_congr rfl fun pq _ => by rw [abs_mul, abs_of_nonneg (hw_nn pq)]
        _ ≤ ∑ pq : ι × ι, w pq * 1 := by
            refine Finset.sum_le_sum fun pq _ => mul_le_mul_of_nonneg_left ?_ (hw_nn pq)
            refine ih (k + 1) (by omega) (by omega) (M.updateCol j₀ (colVec pq)) ?_ ?_
            · intro j hj
              by_cases hjj : j = j₀
              · subst hjj
                simpa [Matrix.updateCol_self] using isIncCol pq.1 pq.2
              · have hlt : j.1 < k := by
                  have hne : j.1 ≠ k := fun h => hjj (Fin.ext h)
                  omega
                simpa [Matrix.updateCol_ne hjj] using hgood j hlt
            · intro j hj i
              have hjj : j ≠ j₀ := fun h => by
                have := congrArg Fin.val h; dsimp [j₀] at this; omega
              simpa [Matrix.updateCol_ne hjj] using hrest j (by omega) i
        _ = ∑ pq : ι × ι, w pq := by simp
        _ ≤ 1 := hw_sum
  exact hstep 0 (Nat.zero_le n) _ (fun j hj => by omega) (fun j _ i => rfl)

end DeterminantMinor

section VolumeAndMinkowski

lemma measure_image_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (s : Set α) :
    ν (e '' s) = μ s := by
  have heq : e '' s = e.symm ⁻¹' s := e.image_eq_preimage_symm s
  rw [heq]
  exact he.symm.measure_preimage_equiv s

/-- Exact volume of the simplex `{x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}` is `1 / k!`. -/
lemma volume_stdSimplex : ∀ k : ℕ,
    volume {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = ENNReal.ofReal (1 / (k.factorial : ℝ))
  | 0 => by
    have : {x : Fin 0 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = Set.univ := by
      ext x; simp
    rw [this]
    simp [volume_pi]
  | k + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_piFinSuccAbove _ 0
    let S := {x : Fin (k + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
    have hvol_eq : volume S = volume (e '' S) := (measure_image_of_measurePreserving hmp S).symm
    have hslice : ∀ t : ℝ,
        {y : Fin k → ℝ | (t, y) ∈ e '' S} =
          if 0 ≤ t ∧ t ≤ 1 then (1 - t) • {y : Fin k → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} else ∅ := by
      intro t
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨x, ⟨hx_nn, hx_sum⟩, hx_eq⟩
        have ht : x 0 = t := by simpa [e] using congrArg Prod.fst hx_eq
        have hy : ∀ i : Fin k, x i.succ = y i := fun i => by
          have := congrArg (fun p : ℝ × (Fin k → ℝ) => p.2 i) hx_eq
          simpa [e, Fin.tail] using this
        have ht0 : 0 ≤ t := ht ▸ hx_nn 0
        have hys : ∑ i : Fin k, y i ≤ 1 - t := by
          rw [Fin.sum_univ_succ, ht] at hx_sum
          have : ∑ i : Fin k, x i.succ = ∑ i : Fin k, y i := Finset.sum_congr rfl fun i _ => hy i
          linarith
        have hy_nn : ∀ i : Fin k, 0 ≤ y i := fun i => by rw [← hy i]; exact hx_nn i.succ
        have ht1 : t ≤ 1 := by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hy_nn i)]
        rw [ite_eq_left ⟨ht0, ht1⟩]
        by_cases h1t : 1 - t = 0
        · have hy0 : y = 0 := funext fun i => by
            have hle : y i ≤ ∑ j : Fin k, y j :=
              Finset.single_le_sum (fun j _ => hy_nn j) (Finset.mem_univ i)
            exact le_antisymm (by linarith) (hy_nn i) |> fun he => by simpa using he
          exact ⟨0, ⟨fun _ => le_rfl, by simp⟩, by simp [h1t, hy0]⟩
        · have hpos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm h1t)
          refine ⟨(1 - t)⁻¹ • y, ⟨fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hy_nn i), ?_⟩,
            by simp [smul_smul, hpos.ne']⟩
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          exact (inv_mul_le_iff₀ hpos).mpr (by linarith)
      · intro h
        split_ifs at h with ht
        · rcases h with ⟨z, ⟨hz_nn, hz_sum⟩, rfl⟩
          refine ⟨e.symm (t, (1 - t) • z), ⟨?_, ?_⟩, e.apply_symm_apply _⟩
          · intro i
            refine Fin.cases (by simpa [e] using ht.1) (fun j => ?_) i
            simpa [e] using mul_nonneg (by linarith) (hz_nn j)
          · rw [Fin.sum_univ_succ]
            have h0 : e.symm (t, (1 - t) • z) 0 = t := by simp [e]
            have hs : ∀ j : Fin k, e.symm (t, (1 - t) • z) j.succ = (1 - t) * z j := fun j => by simp [e]
            simp_rw [h0, hs, ← Finset.mul_sum]
            nlinarith
        · exact h.elim
    have hmeas_S : MeasurableSet (e '' S) := by
      refine e.measurableEmbedding.measurableSet_image.mpr ?_
      refine IsClosed.measurableSet ?_
      have hS_eq : S = (⋂ i : Fin (k + 1), {x : Fin (k + 1) → ℝ | 0 ≤ x i}) ∩
          {x : Fin (k + 1) → ℝ | ∑ i : Fin (k + 1), x i ≤ 1} := by
        ext x; simp [S]
      rw [hS_eq]
      exact IsClosed.inter
        (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
        (isClosed_le (by fun_prop : Continuous fun x : Fin (k + 1) → ℝ => ∑ i, x i) continuous_const)
    rw [hvol_eq, Measure.volume_eq_prod, Measure.prod_apply hmeas_S]
    simp_rw [show ∀ t : ℝ, Prod.mk t ⁻¹' (e '' S) = {y : Fin k → ℝ | (t, y) ∈ e '' S} from fun _ => rfl, hslice]
    have hsimp : ∀ t : ℝ,
        volume (if 0 ≤ t ∧ t ≤ 1 then (1 - t) • {y : Fin k → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} else ∅) =
        Set.indicator (Set.Icc (0 : ℝ) 1)
          (fun t => ENNReal.ofReal ((1 - t) ^ k * (1 / (k.factorial : ℝ)))) t := by
      intro t
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · have htm : t ∈ Set.Icc (0 : ℝ) 1 := ht
        rw [ite_eq_left ht, Set.indicator_of_mem htm, Measure.addHaar_smul, Module.finrank_fin_fun,
          abs_of_nonneg (pow_nonneg (by linarith [ht.2]) k), volume_stdSimplex k,
          ← ENNReal.ofReal_mul (pow_nonneg (by linarith [ht.2]) k)]
      · have htm : t ∉ Set.Icc (0 : ℝ) 1 := ht
        rw [ite_eq_right ht, Set.indicator_of_notMem htm, measure_empty]
    simp_rw [hsimp]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal ((1 - t) ^ k * (1 / (k.factorial : ℝ))) =
        ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, (1 - t) ^ k * (1 / (k.factorial : ℝ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · exact Continuous.integrableOn_Icc (by fun_prop)
      · exact (ae_restrict_iff' measurableSet_Icc).mpr <| Filter.Eventually.of_forall fun t ht =>
          mul_nonneg (pow_nonneg (by linarith [ht.2]) k) (by positivity)
    rw [hint, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcomp : ∫ t in (0 : ℝ)..1, (1 - t) ^ k * (1 / (k.factorial : ℝ)) =
        (∫ u in (0 : ℝ)..1, u ^ k) * (1 / (k.factorial : ℝ)) := by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      simpa using intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ k) 1 (a := 0) (b := 1)
    rw [hcomp, integral_pow]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The height unit ball in `ℝ^r`: `{x : Fin r → ℝ | ∑ i, |x i| + |∑ i, x i| ≤ 2}`. -/
def heightBall (r : ℕ) : Set (Fin r → ℝ) :=
  {x : Fin r → ℝ | ∑ i, |x i| + |∑ i, x i| ≤ 2}

/-- Exact volume of `heightBall r` is `choose (2*r) r / r!`. -/
lemma volume_heightBall (r : ℕ) :
    volume (heightBall r) = ENNReal.ofReal ((Nat.choose (2 * r) r : ℝ) / (r.factorial : ℝ)) := by
  let orthant (A : Finset (Fin r)) : Set (Fin r → ℝ) :=
    {x : Fin r → ℝ | (∀ i ∈ A, 0 ≤ x i) ∧ (∀ i ∉ A, x i ≤ 0) ∧
      (∑ i ∈ A, x i) ≤ 1 ∧ (∑ i ∈ Aᶜ, -x i) ≤ 1}
  have hmem_iff : ∀ x : Fin r → ℝ,
      x ∈ heightBall r ↔ (∑ i with 0 ≤ x i, x i) ≤ 1 ∧ (∑ i with ¬ 0 ≤ x i, -x i) ≤ 1 := by
    intro x
    have hpos_neg : ∀ i : Fin r, |x i| = (if 0 ≤ x i then x i else 0) + (if ¬ 0 ≤ x i then -x i else 0) := by
      intro i; by_cases h : 0 ≤ x i <;> simp [h, abs_of_nonneg, abs_of_neg, not_le.mp]
    have hsum_eq : ∑ i : Fin r, x i = (∑ i with 0 ≤ x i, x i) - (∑ i with ¬ 0 ≤ x i, -x i) := by
      simp_rw [Finset.sum_filter, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by by_cases h : 0 ≤ x i <;> simp [h]
    have hl1_eq : ∑ i : Fin r, |x i| = (∑ i with 0 ≤ x i, x i) + (∑ i with ¬ 0 ≤ x i, -x i) := by
      simp_rw [hpos_neg, Finset.sum_add_distrib, Finset.sum_filter]
    change ∑ i : Fin r, |x i| + |∑ i : Fin r, x i| ≤ 2 ↔ _
    rw [hl1_eq, hsum_eq]
    set P := ∑ i with 0 ≤ x i, x i
    set Q := ∑ i with ¬ 0 ≤ x i, -x i
    constructor
    · intro h
      rcases le_or_gt Q P with hle | hlt
      · rw [abs_of_nonneg (by linarith)] at h; constructor <;> linarith
      · rw [abs_of_neg (by linarith)] at h; constructor <;> linarith
    · rintro ⟨hP, hQ⟩
      rcases le_or_gt Q P with hle | hlt
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have hunion : heightBall r = ⋃ A : Finset (Fin r), orthant A := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      rw [hmem_iff] at hx
      refine ⟨Finset.univ.filter (fun i => 0 ≤ x i), ?_, ?_, hx.1, ?_⟩
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i hi; exact le_of_not_ge fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · have hcompl : (Finset.univ.filter (fun i : Fin r => 0 ≤ x i))ᶜ =
            Finset.univ.filter (fun i : Fin r => ¬ 0 ≤ x i) := by ext i; simp
        rw [hcompl]; exact hx.2
    · rintro ⟨A, hA1, hA2, hA3, hA4⟩
      rw [hmem_iff]
      constructor
      · have hsub : Finset.univ.filter (fun i => 0 ≤ x i) ⊆ A ∪ (Finset.univ.filter (fun i => x i = 0)) := by
          intro i hi
          have hge := (Finset.mem_filter.mp hi).2
          by_cases hA : i ∈ A
          · exact Finset.mem_union_left _ hA
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hA2 i hA) hge⟩)
        calc ∑ i with 0 ≤ x i, x i
            ≤ ∑ i ∈ A ∪ (Finset.univ.filter (fun i => x i = 0)), x i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => by
                  rcases Finset.mem_union.mp hi with h | h
                  · exact hA1 i h
                  · exact le_of_eq (Finset.mem_filter.mp h).2.symm
          _ = ∑ i ∈ A, x i :=
                (Finset.sum_subset Finset.subset_union_left fun i hi hnot =>
                  (Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_left hnot)).2).symm
          _ ≤ 1 := hA3
      · calc ∑ i with ¬ 0 ≤ x i, -x i
            ≤ ∑ i ∈ Aᶜ, -x i :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun i hi => Finset.mem_compl.mpr fun hm =>
                    by linarith [hA1 i hm, not_le.mp (Finset.mem_filter.mp hi).2])
                  (fun i hi _ => by linarith [hA2 i (Finset.mem_compl.mp hi)])
          _ ≤ 1 := hA4
  have hmeas : ∀ A : Finset (Fin r), MeasurableSet (orthant A) := fun A => by
    have h1 : MeasurableSet {x : Fin r → ℝ | ∀ i ∈ A, 0 ≤ x i} := by
      have : {x : Fin r → ℝ | ∀ i ∈ A, 0 ≤ x i} = ⋂ i ∈ A, {x : Fin r → ℝ | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.biInter A.countable_toSet fun i _ => measurableSet_le measurable_const (measurable_pi_apply i)
    have h2 : MeasurableSet {x : Fin r → ℝ | ∀ i ∉ A, x i ≤ 0} := by
      have : {x : Fin r → ℝ | ∀ i ∉ A, x i ≤ 0} = ⋂ i, ⋂ (_ : i ∉ A), {x : Fin r → ℝ | x i ≤ 0} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) measurable_const
    have h3 : MeasurableSet {x : Fin r → ℝ | ∑ i ∈ A, x i ≤ 1} :=
      measurableSet_le (Finset.measurable_sum A fun i _ => measurable_pi_apply i) measurable_const
    have h4 : MeasurableSet {x : Fin r → ℝ | ∑ i ∈ Aᶜ, -x i ≤ 1} :=
      measurableSet_le (Finset.measurable_sum Aᶜ fun i _ => (measurable_pi_apply i).neg) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have horth_vol : ∀ A : Finset (Fin r),
      volume (orthant A) = ENNReal.ofReal (1 / ((A.card.factorial : ℝ) * ((r - A.card).factorial : ℝ))) := by
    intro A
    let mA := A.card
    let mB := r - A.card
    let μA : Measure ({i : Fin r // i ∈ A} → ℝ) := Measure.pi fun _ => volume
    let μB : Measure ({i : Fin r // i ∉ A} → ℝ) := Measure.pi fun _ => volume
    let eqvSum : {i : Fin r // i ∈ A} ⊕ {i : Fin r // i ∉ A} ≃ Fin r := Equiv.sumCompl (· ∈ A)
    let e0 := (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) eqvSum).symm
    let e1 := MeasurableEquiv.sumPiEquivProdPi (fun _ : {i : Fin r // i ∈ A} ⊕ {i : Fin r // i ∉ A} => ℝ)
    let e2 := (MeasurableEquiv.refl ({i : Fin r // i ∈ A} → ℝ)).prodCongr
      (MeasurableEquiv.neg ({i : Fin r // i ∉ A} → ℝ))
    have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin r => (volume : Measure ℝ))
        (Measure.pi fun _ : {i : Fin r // i ∈ A} ⊕ {i : Fin r // i ∉ A} => (volume : Measure ℝ)) :=
      (measurePreserving_piCongrLeft (fun _ : Fin r => (volume : Measure ℝ)) eqvSum).symm
    have hmp1 : MeasurePreserving e1
        (Measure.pi fun _ : {i : Fin r // i ∈ A} ⊕ {i : Fin r // i ∉ A} => (volume : Measure ℝ))
        (μA.prod μB) :=
      measurePreserving_sumPiEquivProdPi (fun _ : {i : Fin r // i ∈ A} ⊕ {i : Fin r // i ∉ A} => (volume : Measure ℝ))
    have hmp2 : MeasurePreserving e2 (μA.prod μB) (μA.prod μB) :=
      (MeasurePreserving.id μA).prod (Measure.measurePreserving_neg μB)
    let eAll := (e0.trans e1).trans e2
    have hmpAll : MeasurePreserving eAll (Measure.pi fun _ : Fin r => (volume : Measure ℝ)) (μA.prod μB) :=
      hmp2.comp (hmp1.comp hmp0)
    let T₁ : Set ({i : Fin r // i ∈ A} → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}
    let T₂ : Set ({i : Fin r // i ∉ A} → ℝ) := {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ 1}
    have heAll_fst : ∀ x (i : {i : Fin r // i ∈ A}), (eAll x).1 i = x i.1 := fun x i => by
      change (Equiv.piCongrLeft (fun _ : Fin r => ℝ) eqvSum).symm x (Sum.inl i) = x i.1
      change x (eqvSum (Sum.inl i)) = x i.1
      rfl
    have heAll_snd : ∀ x (j : {j : Fin r // j ∉ A}), (eAll x).2 j = -x j.1 := fun x j => by
      change -((Equiv.piCongrLeft (fun _ : Fin r => ℝ) eqvSum).symm x (Sum.inr j)) = -x j.1
      change -x (eqvSum (Sum.inr j)) = -x j.1
      rfl
    have hpre_full : orthant A = eAll ⁻¹' (T₁ ×ˢ T₂) := by
      ext x; simp only [Set.mem_preimage, Set.mem_prod, T₁, T₂, orthant, Set.mem_ofPred_eq, heAll_fst, heAll_snd]
      constructor
      · rintro ⟨hx1, hx2, hx3, hx4⟩
        refine ⟨⟨fun i => hx1 i.1 i.2, ?_⟩, ⟨fun j => neg_nonneg.mpr (hx2 j.1 j.2), ?_⟩⟩
        · rw [Finset.sum_coe_sort]; exact hx3
        · rw [← Finset.sum_subtype Aᶜ (p := fun i => i ∉ A) (fun i => by simp) (fun i => -x i)]
          exact hx4
      · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
        refine ⟨fun i hi => hu1 ⟨i, hi⟩,
          fun i hi => by linarith [hv1 ⟨i, hi⟩],
          by rw [← Finset.sum_coe_sort A]; exact hu2,
          by rw [Finset.sum_subtype Aᶜ (p := fun i => i ∉ A) (fun i => by simp)]; exact hv2⟩
    have hvol_simp : ∀ (ι : Type) [Fintype ι],
        Measure.pi (fun _ : ι => (volume : Measure ℝ)) {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
          ENNReal.ofReal (1 / ((Fintype.card ι).factorial : ℝ)) := by
      intro ι _; classical
      let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let eqvF := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f
      have hmpF : MeasurePreserving eqvF (Measure.pi fun _ : Fin (Fintype.card ι) => (volume : Measure ℝ))
          (Measure.pi fun _ : ι => (volume : Measure ℝ)) :=
        measurePreserving_piCongrLeft (fun _ : ι => (volume : Measure ℝ)) f
      have heqF : eqvF ⁻¹' {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
          {y : Fin (Fintype.card ι) → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hcomp : ∀ i : ι, eqvF y i = y (f.symm i) := fun i => by
          change (Equiv.piCongrLeft (fun _ : ι => ℝ) f y) i = y (f.symm i)
          have hi : i = f (f.symm i) := (f.apply_symm_apply i).symm
          conv_lhs => rw [hi]
          exact Equiv.piCongrLeft_apply_apply _ _ _ _
        have hsum : ∑ i : ι, eqvF y i = ∑ j : Fin (Fintype.card ι), y j := by
          rw [← Equiv.sum_comp f]
          exact Finset.sum_congr rfl fun j _ => by
            change (Equiv.piCongrLeft (fun _ : ι => ℝ) f y) (f j) = y j
            exact Equiv.piCongrLeft_apply_apply _ _ _ _
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j => ?_, by rwa [← hsum]⟩
          have := h1 (f j); rwa [hcomp (f j), f.symm_apply_apply] at this
        · rintro ⟨h1, h2⟩
          exact ⟨fun i => by rw [hcomp i]; exact h1 _, by rwa [hsum]⟩
      have hT_m : MeasurableSet {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
        have h1 : {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
            (⋂ i, {x : ι → ℝ | 0 ≤ x i}) ∩ {x : ι → ℝ | ∑ i, x i ≤ 1} := by ext x; simp
        rw [h1]
        exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const)
      rw [← hmpF.measure_preimage hT_m.nullMeasurableSet, heqF]
      exact volume_stdSimplex (Fintype.card ι)
    have hT1_m : MeasurableSet T₁ := by
      have h1 : T₁ = (⋂ i, {a : {i : Fin r // i ∈ A} → ℝ | 0 ≤ a i}) ∩ {a | ∑ i, a i ≤ 1} := by ext a; simp [T₁]
      rw [h1]
      exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const)
    have hT2_m : MeasurableSet T₂ := by
      have h1 : T₂ = (⋂ i, {a : {i : Fin r // i ∉ A} → ℝ | 0 ≤ a i}) ∩ {a | ∑ i, a i ≤ 1} := by ext a; simp [T₂]
      rw [h1]
      exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const)
    have hvol_orth_eq : (Measure.pi fun _ : Fin r => (volume : Measure ℝ)) (orthant A) =
        (μA.prod μB) (T₁ ×ˢ T₂) := by
      rw [hpre_full]
      exact hmpAll.measure_preimage (hT1_m.prod hT2_m).nullMeasurableSet
    change (Measure.pi fun _ : Fin r => (volume : Measure ℝ)) (orthant A) = _
    rw [hvol_orth_eq, Measure.prod_prod, hvol_simp, hvol_simp,
      Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hae_disj : Pairwise (AEDisjoint volume on orthant) := by
    intro A B hne
    have hex : ∃ i : Fin r, (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B) := by
      by_contra hall; push Not at hall
      exact hne (Finset.ext fun i => ⟨fun h => (hall i).1 h, fun h => by_contra fun hna => (hall i).2 hna h⟩)
    obtain ⟨i, hmem⟩ := hex
    have hsub : orthant A ∩ orthant B ⊆ {x : Fin r → ℝ | x i = 0} := by
      rintro x ⟨hA, hB⟩
      rcases hmem with ⟨hiA, hiB⟩ | ⟨hiA, hiB⟩
      · exact le_antisymm (hB.2.1 i hiB) (hA.1 i hiA)
      · exact le_antisymm (hA.2.1 i hiA) (hB.1 i hiB)
    have hnull : volume {x : Fin r → ℝ | x i = 0} = 0 := by
      cases r with
      | zero => exact i.elim0
      | succ r' =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r' + 1) => ℝ) i
        have hmp : MeasurePreserving e volume volume :=
          MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (r' + 1) => (volume : Measure ℝ)) i
        rw [← measure_image_of_measurePreserving hmp {x : Fin (r' + 1) → ℝ | x i = 0}]
        have heq : e '' {x : Fin (r' + 1) → ℝ | x i = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
          ext ⟨t, y⟩
          constructor
          · rintro ⟨x, hx, hxe⟩
            refine ⟨?_, Set.mem_univ _⟩
            have := congrArg Prod.fst hxe
            change x i = t at this
            change t = 0
            rw [← this, hx]
          · rintro ⟨rfl, _⟩
            exact ⟨e.symm (0, y), by simp [e], e.apply_symm_apply _⟩
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact measure_mono_null hsub hnull
  rw [hunion, measure_iUnion₀ hae_disj (fun A => (hmeas A).nullMeasurableSet), tsum_fintype]
  simp_rw [horth_vol]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => by positivity)]
  congr 1
  have hgroup : ∑ A : Finset (Fin r), (1 / ((A.card.factorial : ℝ) * ((r - A.card).factorial : ℝ))) =
      ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * (1 / ((k.factorial : ℝ) * ((r - k).factorial : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))
      (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun A : Finset (Fin r) => A.card = k)).card = Nat.choose r k := by
      rw [show (Finset.univ.filter (fun A : Finset (Fin r) => A.card = k)) = Finset.powersetCard k (Finset.univ : Finset (Fin r)) by
        ext A; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  rw [hgroup]
  have hvand : ∑ k ∈ Finset.range (r + 1), (Nat.choose r k) ^ 2 = Nat.choose (2 * r) r := by
    have h := Nat.add_choose_eq r r r
    rw [two_mul, h]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose r i * Nat.choose r j) r]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sq, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (Nat.choose r k : ℝ) * (1 / ((k.factorial : ℝ) * ((r - k).factorial : ℝ))) =
      ((Nat.choose r k : ℝ) ^ 2) / (r.factorial : ℝ) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (Nat.choose r k : ℝ) * (k.factorial : ℝ) * ((r - k).factorial : ℝ) = (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrk_ne : ((r - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
    have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp [hk_ne, hrk_ne, hr_ne]
    nlinarith [hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  exact_mod_cast hvand

end VolumeAndMinkowski

end UnitReducedCoordinates
