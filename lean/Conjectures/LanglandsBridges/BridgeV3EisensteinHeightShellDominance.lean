import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV3EisensteinHeightShellDominance : (by
  classical
  exact
    ∀ (I X : Type) (h : I → ℕ) (C q : ℕ) (A B : ℝ)
      (r : X → ℝ) (F : X → I → ℂ),
    1 ≤ q → 0 ≤ A → 0 ≤ B →
    (∀ n, Set.Finite {i | h i = n} ∧ Set.ncard {i | h i = n} ≤ C * q ^ n) →
    (∀ x, 0 ≤ r x ∧ (q : ℝ) * B * r x < 1) →
    (∀ x i, ‖F x i‖ ≤ A * (B * r x) ^ h i) →
    (∀ x, Summable (fun i => ‖F x i‖) ∧ Summable (F x) ∧
      ∀ m : ℕ, ∑' i, (if m ≤ h i then ‖F x i‖ else 0) ≤
        C * A * ((q : ℝ) * B * r x) ^ m / (1 - (q : ℝ) * B * r x)) ∧
    ∀ a : ℝ, 0 < a →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x, r x < ε →
        a ≤ ‖∑' i, (if h i = 0 then F x i else 0)‖ →
        a / 2 ≤ ‖∑' i, F x i‖) := by
  classical
  intro I X h C q A B r F hq hA hB hs hr hF
  have hsum : ∀ x, Summable (fun i => ‖F x i‖) ∧ Summable (F x) ∧
      ∀ m : ℕ, ∑' i, (if m ≤ h i then ‖F x i‖ else 0) ≤
        C * A * ((q : ℝ) * B * r x) ^ m / (1 - (q : ℝ) * B * r x) := by
    intro x
    let R := (q : ℝ) * B * r x
    have rx := (hr x).1
    have hR : 0 ≤ R := by unfold R; positivity
    have h1 : R < 1 := (hr x).2
    have bd (m : ℕ) (s : Finset I) :
        (∑ i ∈ s, if m ≤ h i then ‖F x i‖ else 0) ≤ C * A * R ^ m / (1-R) := by
      let u := s.filter (fun i => m ≤ h i)
      let g := fun i => h i - m
      have ht := (hasSum_geometric_of_lt_one hR h1).mul_left ((C : ℝ) * A * R ^ m)
      rw [div_eq_mul_inv, ← ht.tsum_eq, ← Finset.sum_filter]
      have hu : ∀ i ∈ u, g i ∈ u.image g := fun i hi => Finset.mem_image_of_mem g hi
      rw [← Finset.sum_fiberwise_of_maps_to hu (fun i => ‖F x i‖)]
      apply le_trans _ (ht.summable.sum_le_tsum (u.image g) (by intro n _; positivity))
      refine Finset.sum_le_sum fun n _ => ?_
      let V := u.filter (fun i => g i = n)
      have hv (i) (hi : i ∈ V) : h i = m + n := by
        obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
        have hm := (Finset.mem_filter.mp hi).2
        unfold g at he
        omega
      have inc : (V : Set I) ⊆ {i | h i = m + n} := fun i hi => hv i hi
      have hc := (Set.ncard_le_ncard inc (hs (m+n)).1).trans (hs (m+n)).2
      rw [Set.ncard_coe_finset] at hc
      calc
        _ ≤ ∑ _i ∈ V, A * (B * r x)^(m+n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (hF x i).trans_eq (by rw [hv i hi])
        _ = V.card * (A * (B * r x)^(m+n)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((C : ℝ) * (q : ℝ)^(m+n)) * (A * (B * r x)^(m+n)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by unfold R; simp only [mul_pow, pow_add]; ring
    have hn : Summable (fun i => ‖F x i‖) := by
      refine summable_of_sum_le (fun i => norm_nonneg _) (c := C*A*R^0/(1-R)) ?_
      intro s
      simpa using bd 0 s
    refine ⟨hn, hn.of_norm, fun m => Real.tsum_le_of_sum_le ?_ (bd m)⟩
    intro i
    change 0 ≤ if m ≤ h i then ‖F x i‖ else 0
    split <;> simp
  refine ⟨hsum, ?_⟩
  intro a ha
  let g : ℝ → ℝ := fun t => C * A * ((q : ℝ) * B * t) / (1 - (q : ℝ) * B * t)
  have hg : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := norm_num)
  obtain ⟨ε, hε, hsmall⟩ := Metric.continuousAt_iff.mp hg (a / 2) (half_pos ha)
  refine ⟨ε, hε, ?_⟩
  intro x hx hlead
  have htail : g (r x) < a / 2 := by
    have hdist : dist (r x) 0 < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hr x).1] using hx
    have hbound := hsmall hdist
    rw [Real.dist_eq, show g 0 = 0 by simp [g], sub_zero] at hbound
    exact lt_of_le_of_lt (le_abs_self _) hbound
  let G : I → ℂ := fun i => if 1 ≤ h i then F x i else 0
  have hGn : Summable (fun i => ‖G i‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hsum x).1
    intro i
    unfold G
    split <;> simp
  have hG : Summable G := hGn.of_norm
  have hrem : ‖∑' i, G i‖ < a / 2 := by
    refine lt_of_le_of_lt (norm_tsum_le_tsum_norm hGn) ?_
    have hb := (hsum x).2.2 1
    simp only [pow_one] at hb
    have heq : (fun i => ‖G i‖) = (fun i => if 1 ≤ h i then ‖F x i‖ else 0) := by
      funext i
      unfold G
      split <;> simp
    rw [heq]
    exact lt_of_le_of_lt hb htail
  have hdecomp : (∑' i, if h i = 0 then F x i else 0) =
      (∑' i, F x i) - ∑' i, G i := by
    rw [← (hsum x).2.1.tsum_sub hG]
    apply tsum_congr
    intro i
    by_cases hi : h i = 0
    · simp [G, hi]
    · simp [G, hi, Nat.one_le_iff_ne_zero.mpr hi]
  rw [hdecomp] at hlead
  have hle := hlead.trans (norm_sub_le _ _)
  linarith

