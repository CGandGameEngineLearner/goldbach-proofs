import Mathlib

private lemma moveDensity {L x y W m : ℝ} {e : ℝ → ℝ}
    (he : ConvexOn ℝ (Set.Icc 0 L) e) (hx : x ∈ Set.Icc 0 L) (hy : y ∈ Set.Icc 0 L)
    (hW : 0 < W) (hm : 0 ≤ m) (hmW : m ≤ W) :
    x + m * (y - x) / W ≤ L ∧
    W * e (x + m * (y - x) / W) ≤ W * e x + m * (e y - e x) := by
  have h₁ : 0 ≤ 1 - m / W := sub_nonneg.mpr ((div_le_one hW).mpr hmW)
  have h₂ := div_nonneg hm hW.le
  have h₃ : 1 - m / W + m / W = 1 := by ring
  have hc := he.1 hx hy h₁ h₂ h₃
  have hb := he.2 hx hy h₁ h₂ h₃
  have heq : x + m * (y - x) / W = (1 - m / W) * x + m / W * y := by ring
  simp only [smul_eq_mul] at hc hb
  rw [heq]
  refine ⟨hc.2, (mul_le_mul_of_nonneg_left hb hW.le).trans_eq ?_⟩
  field_simp
  ring

theorem Conjectures.EdgePublic.TypeiiTransportStepDensityCap : (by
  classical
  exact (∀ (n : ℕ) (w : Fin n → ℝ) (c P : Fin n → Fin n → ℝ) (e : ℝ → ℝ) (M L : ℝ),
  0 ≤ M → M ≤ L → (∀ i, 0 < w i) →
  (∀ i, c i i = 0) → (∀ i j, i ≠ j → 0 < c i j) →
  ConvexOn ℝ (Set.Icc 0 L) e →
  let r := fun (Q : Fin n → Fin n → ℝ) (j : Fin n) => (∑ i, Q i j) / w j
  let J := fun Q : Fin n → Fin n → ℝ =>
    (∑ j, w j * e (r Q j)) + ∑ i, ∑ j, c i j * Q i j
  (∀ i j, 0 ≤ P i j) → (∀ i, (∑ j, P i j) ≤ M * w i) →
  (∀ j, r P j ≤ L) →
  (∀ Q : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ Q i j) →
    (∀ i, (∑ j, Q i j) = ∑ j, P i j) → (∀ j, r Q j ≤ L) → J P ≤ J Q) →
  ∀ j, r P j ≤ M)) := by
  classical
  intro n w c P e M L _hM _hML hw hd hc he r J hP hrow hcap hoptimal
  by_contra! hfail
  obtain ⟨j₀, hj₀⟩ := hfail
  let A := Finset.univ.filter fun j => M < r P j
  have hA (j : Fin n) : j ∈ A ↔ M < r P j := by simp [A]
  have hlarge (j : Fin n) (hj : j ∈ A) : M * w j < ∑ i, P i j :=
    (lt_div_iff₀ (hw j)).mp ((hA j).mp hj)
  have hcross : ∃ i j, i ∉ A ∧ j ∈ A ∧ 0 < P i j := by
    by_contra! h
    have hsmall (j : Fin n) (hj : j ∈ A) : ∑ i, P i j = ∑ i ∈ A, P i j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi =>
        le_antisymm (h i j hi hj) (hP i j)
    have hin : (∑ j ∈ A, M * w j) < ∑ j ∈ A, ∑ i, P i j :=
      Finset.sum_lt_sum (fun j hj => (hlarge j hj).le)
        ⟨j₀, (hA j₀).mpr hj₀, hlarge j₀ ((hA j₀).mpr hj₀)⟩
    apply (not_le.mpr hin)
    calc
      _ = ∑ j ∈ A, ∑ i ∈ A, P i j := Finset.sum_congr rfl hsmall
      _ = ∑ i ∈ A, ∑ j ∈ A, P i j := Finset.sum_comm
      _ ≤ ∑ i ∈ A, M * w i := Finset.sum_le_sum fun i _ =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun j _ _ => hP i j)).trans (hrow i)
  obtain ⟨i, j, hi, hj, hp⟩ := hcross
  have hij : i ≠ j := by rintro rfl; exact hi hj
  have hgap : 0 < r P j - r P i :=
    sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt (mt (hA i).mpr hi)) ((hA j).mp hj))
  let m := min (P i j / (r P j - r P i)) (min (w i) (w j))
  have hm : 0 < m := lt_min (div_pos hp hgap) (lt_min (hw i) (hw j))
  have hmw : m ≤ min (w i) (w j) := min_le_right _ _
  let δ := m * (r P j - r P i)
  have hδ : 0 < δ := mul_pos hm hgap
  have hδp : δ ≤ P i j := (le_div_iff₀ hgap).mp (min_le_left _ _)
  let v := fun x : Fin n => if x = i then δ else 0
  let Q := fun x y : Fin n => P x y + (if y = i then v x else 0) - (if y = j then v x else 0)
  have hQ (x y : Fin n) : 0 ≤ Q x y := by
    by_cases hx : x = i
    · subst x
      by_cases hy : y = j
      · subst y
        simpa [Q, v, hij.symm] using sub_nonneg.mpr hδp
      · simp only [Q, ite_eq_right hy, sub_zero]
        exact add_nonneg (hP i y) (by split <;> simp [v, hδ.le])
    · simpa [Q, v, hx] using hP x y
  have hrows (x : Fin n) : (∑ y, Q x y) = ∑ y, P x y := by
    simp [Q, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hri : r Q i = r P i + m * (r P j - r P i) / w i := by
    simp [r, Q, hij, Finset.sum_add_distrib, v, δ, add_div]
  have hrj : r Q j = r P j + m * (r P i - r P j) / w j := by
    have hneg : m * (r P i - r P j) = -δ := by dsimp [δ]; ring
    rw [hneg, neg_div, ← sub_eq_add_neg]
    simp [r, Q, hij.symm, Finset.sum_sub_distrib, v, sub_div]
  have hro (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : r Q k = r P k := by
    simp [r, Q, hki, hkj]
  have hr (k : Fin n) : r P k ∈ Set.Icc 0 L :=
    ⟨div_nonneg (Finset.sum_nonneg fun x _ => hP x k) (hw k).le, hcap k⟩
  have hi' := moveDensity he (hr i) (hr j) (hw i) hm.le (hmw.trans (min_le_left _ _))
  have hj' := moveDensity he (hr j) (hr i) (hw j) hm.le (hmw.trans (min_le_right _ _))
  rw [← hri] at hi'
  rw [← hrj] at hj'
  have hcQ (k : Fin n) : r Q k ≤ L := by
    by_cases hki : k = i
    · exact hki ▸ hi'.1
    by_cases hkj : k = j
    · exact hkj ▸ hj'.1
    rw [hro k hki hkj]
    exact hcap k
  let z := m * (e (r P j) - e (r P i))
  have henergy : ∑ k, w k * e (r Q k) ≤ ∑ k, w k * e (r P k) := by
    calc
      _ ≤ ∑ k, (w k * e (r P k) + (if k = i then z else 0) - (if k = j then z else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hki : k = i
        · subst k
          simpa [hij, z] using hi'.2
        by_cases hkj : k = j
        · subst k
          simp [hij.symm, z]
          linarith only [hj'.2]
        simp [hki, hkj, hro k hki hkj]
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcost : (∑ x, ∑ y, c x y * Q x y) =
      (∑ x, ∑ y, c x y * P x y) - c i j * δ := by
    simp [Q, v, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib, Finset.sum_add_distrib, hd]
  have hbest := hoptimal Q hQ hrows hcQ
  dsimp only [J] at hbest
  linarith only [hbest, henergy, hcost, mul_pos (hc i j hij) hδ]
