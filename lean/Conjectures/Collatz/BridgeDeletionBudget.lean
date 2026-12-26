import Mathlib

private lemma sum_sq_div_ge {α : Type*} (S : Finset α) (f w : α → ℝ)
    (hw : ∀ x ∈ S, 0 < w x) :
    (∑ x ∈ S, f x) ^ 2 ≤ (∑ x ∈ S, w x) * (∑ x ∈ S, f x ^ 2 / w x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => √(w x)) (fun x => f x / √(w x))
  have h1 : ∑ x ∈ S, √(w x) * (f x / √(w x)) = ∑ x ∈ S, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hpos : √(w x) ≠ 0 := (Real.sqrt_pos.mpr (hw x hx)).ne'
    field_simp
  have h2 : ∑ x ∈ S, √(w x) ^ 2 = ∑ x ∈ S, w x :=
    Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hw x hx).le
  have h3 : ∑ x ∈ S, (f x / √(w x)) ^ 2 = ∑ x ∈ S, f x ^ 2 / w x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [div_pow, Real.sq_sqrt (hw x hx).le]
  simpa only [h1, h2, h3] using h

private lemma two_term_cs {x₁ x₂ w₁ w₂ v₁ v₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (h₁ : x₁ ^ 2 ≤ w₁ * v₁) (h₂ : x₂ ^ 2 ≤ w₂ * v₂) :
    (x₁ + x₂) ^ 2 ≤ (w₁ + w₂) * (v₁ + v₂) := by
  have hcs : x₁ * x₂ ≤ √(w₁ * v₂) * √(w₂ * v₁) := by
    rw [← Real.sqrt_mul (mul_nonneg hw₁ hv₂)]
    have hprod : (x₁ * x₂) ^ 2 ≤ (w₁ * v₂) * (w₂ * v₁) := by
      have : (w₁ * v₂) * (w₂ * v₁) = (w₁ * v₁) * (w₂ * v₂) := by ring
      rw [this, mul_pow]
      exact mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg hw₁ hv₁)
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hprod)
  have ham : 2 * (√(w₁ * v₂) * √(w₂ * v₁)) ≤ w₁ * v₂ + w₂ * v₁ := by
    nlinarith [sq_nonneg (√(w₁ * v₂) - √(w₂ * v₁)),
      Real.sq_sqrt (mul_nonneg hw₁ hv₂), Real.sq_sqrt (mul_nonneg hw₂ hv₁)]
  nlinarith

private lemma holder3 {α : Type*} (T : Finset α) (b z v : α → ℝ)
    (hb : ∀ t ∈ T, 0 ≤ b t) (hz : ∀ t ∈ T, 0 ≤ z t) (hv : ∀ t ∈ T, 0 ≤ v t)
    (hle : ∀ t ∈ T, b t ^ 3 ≤ z t * v t) :
    (∑ t ∈ T, b t) ^ 3 ≤ (T.card : ℝ) * (∑ t ∈ T, z t) * (∑ t ∈ T, v t) := by
  set L : ℝ := (T.card : ℝ)
  set Z : ℝ := ∑ t ∈ T, z t
  set V : ℝ := ∑ t ∈ T, v t
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg hz
  have hV_nn : 0 ≤ V := Finset.sum_nonneg hv
  by_cases hL : L = 0
  · have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hL)
    simp [hT, hL]
  by_cases hZ : Z = 0
  · have hzt : ∀ t ∈ T, z t = 0 := fun t ht =>
      (Finset.sum_eq_zero_iff_of_nonneg hz).mp hZ t ht
    have hbt : ∀ t ∈ T, b t = 0 := fun t ht => by
      have h1 : b t ^ 3 ≤ 0 := by simpa [hzt t ht] using hle t ht
      exact le_antisymm (by by_contra hpos; exact not_lt_of_ge h1 (pow_pos (lt_of_not_ge hpos) 3)) (hb t ht)
    simp [Finset.sum_eq_zero hbt, hZ]
  by_cases hV : V = 0
  · have hvt : ∀ t ∈ T, v t = 0 := fun t ht =>
      (Finset.sum_eq_zero_iff_of_nonneg hv).mp hV t ht
    have hbt : ∀ t ∈ T, b t = 0 := fun t ht => by
      have h1 : b t ^ 3 ≤ 0 := by simpa [hvt t ht] using hle t ht
      exact le_antisymm (by by_contra hpos; exact not_lt_of_ge h1 (pow_pos (lt_of_not_ge hpos) 3)) (hb t ht)
    simp [Finset.sum_eq_zero hbt, hV]
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL)
  have hZ_pos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ)
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV)
  set C : ℝ := (L * Z * V) ^ ((1 : ℝ) / 3)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hC3 : C ^ 3 = L * Z * V := by
    dsimp [C]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hterm : ∀ t ∈ T, 3 * (b t / C) ≤ 1 / L + z t / Z + v t / V := by
    intro t ht
    set x : ℝ := (1 / L) ^ ((1 : ℝ) / 3)
    set y : ℝ := (z t / Z) ^ ((1 : ℝ) / 3)
    set w : ℝ := (v t / V) ^ ((1 : ℝ) / 3)
    have hx_nn : 0 ≤ x := Real.rpow_nonneg (by positivity) _
    have hy_nn : 0 ≤ y := Real.rpow_nonneg (div_nonneg (hz t ht) hZ_pos.le) _
    have hw_nn : 0 ≤ w := Real.rpow_nonneg (div_nonneg (hv t ht) hV_pos.le) _
    have hx3 : x ^ 3 = 1 / L := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hy3 : y ^ 3 = z t / Z := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hz t ht) hZ_pos.le)]; norm_num
    have hw3 : w ^ 3 = v t / V := by
      dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hv t ht) hV_pos.le)]; norm_num
    have hbc : b t / C ≤ x * y * w := by
      have h3 : (b t / C) ^ 3 ≤ (x * y * w) ^ 3 := by
        rw [div_pow, hC3, mul_pow, mul_pow, hx3, hy3, hw3]
        have : 1 / L * (z t / Z) * (v t / V) = z t * v t / (L * Z * V) := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_right (hle t ht) (by positivity)
      by_contra hlt
      replace hlt : x * y * w < b t / C := lt_of_not_ge hlt
      have hbc_nn : 0 ≤ b t / C := div_nonneg (hb t ht) hC_pos.le
      have hxyw_nn : 0 ≤ x * y * w := by positivity
      exact not_lt_of_ge h3 (pow_lt_pow_left₀ hlt hxyw_nn (by norm_num))
    have hamgm : 3 * x * y * w ≤ x ^ 3 + y ^ 3 + w ^ 3 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (w - x)]
    linarith [hx3, hy3, hw3]
  have hsum : 3 * ((∑ t ∈ T, b t) / C) ≤ 3 := by
    calc 3 * ((∑ t ∈ T, b t) / C)
        = ∑ t ∈ T, 3 * (b t / C) := by rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ ∑ t ∈ T, (1 / L + z t / Z + v t / V) := Finset.sum_le_sum hterm
      _ = (∑ _t ∈ T, 1 / L) + (∑ t ∈ T, z t / Z) + (∑ t ∈ T, v t / V) := by
          simp only [Finset.sum_add_distrib]
      _ = L * (1 / L) + Z / Z + V / V := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_div]
      _ = 3 := by field_simp; ring
  have hbC : (∑ t ∈ T, b t) / C ≤ 1 := by linarith
  have hb_le : ∑ t ∈ T, b t ≤ C := (div_le_one hC_pos).mp hbC
  have hb_nn : 0 ≤ ∑ t ∈ T, b t := Finset.sum_nonneg hb
  calc (∑ t ∈ T, b t) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hb_nn hb_le 3
    _ = L * Z * V := hC3

theorem Conjectures.Collatz.BridgeDeletionBudget : (by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ) (E : ℕ → ℕ → Prop), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let B : ℕ → ℕ → ℝ := fun i j => if E i j then P i j else 0; let m := ∑ i ∈ I, ∑ j ∈ J, B i j; let V := (∑ i ∈ I, (∑ j ∈ J, B i j) ^ 2 / p i) + (∑ j ∈ J, (∑ i ∈ I, B i j) ^ 2 / q j); ∀ U W : Finset ℕ, U ⊆ I → W ⊆ J → let a := (∑ i ∈ I \ U, p i) + (∑ j ∈ J \ W, q j); let b := ∑ i ∈ U, ∑ j ∈ W, B i j; let z := ∑ i ∈ U, ∑ j ∈ W, if E i j ∧ r i = s j then p i * q j else 0; let L := (I.image r).card; 2 * b ^ 3 ≤ (L : ℝ) * z * (V - (m - b) ^ 2 / a))) := by
  classical
  intro I J p q r s E hp hq hp1 hq1 g hg P B m V U W hU hW a b z L
  have hg_nn : ∀ t, 0 ≤ g t := fun t =>
    Finset.sum_nonneg fun i hi => by split_ifs <;> linarith [hp i hi]
  have hg_pos : ∀ t ∈ I.image r, 0 < g t := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    exact lt_of_lt_of_le (hp i hi) (Finset.single_le_sum (fun x hx => by
      split_ifs <;> linarith [hp x hx]) hi |>.trans_eq' (by simp))
  have hB_nn : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ B i j := by
    intro i hi j hj
    dsimp [B, P]
    split_ifs
    · exact div_nonneg (mul_nonneg (hp i hi).le (hq j hj).le) (hg_nn _)
    · exact le_rfl
    · exact le_rfl
  -- Split V into deleted and kept parts
  set Vdel : ℝ := (∑ i ∈ I \ U, (∑ j ∈ J, B i j) ^ 2 / p i) +
                  (∑ j ∈ J \ W, (∑ i ∈ I, B i j) ^ 2 / q j)
  set Vkept : ℝ := (∑ i ∈ U, (∑ j ∈ J, B i j) ^ 2 / p i) +
                   (∑ j ∈ W, (∑ i ∈ I, B i j) ^ 2 / q j)
  have hV_split : V = Vdel + Vkept := by
    dsimp [V, Vdel, Vkept]
    have h1 := (Finset.sum_sdiff hU (f := fun i => (∑ j ∈ J, B i j) ^ 2 / p i)).symm
    have h2 := (Finset.sum_sdiff hW (f := fun j => (∑ i ∈ I, B i j) ^ 2 / q j)).symm
    linarith
  -- Step 1: (m - b)^2 / a ≤ Vdel
  have hdel : (m - b) ^ 2 / a ≤ Vdel := by
    set w₁ : ℝ := ∑ i ∈ I \ U, p i
    set w₂ : ℝ := ∑ j ∈ J \ W, q j
    set x₁ : ℝ := ∑ i ∈ I \ U, ∑ j ∈ J, B i j
    set x₂ : ℝ := ∑ j ∈ J \ W, ∑ i ∈ I, B i j
    set v₁ : ℝ := ∑ i ∈ I \ U, (∑ j ∈ J, B i j) ^ 2 / p i
    set v₂ : ℝ := ∑ j ∈ J \ W, (∑ i ∈ I, B i j) ^ 2 / q j
    have hw₁ : 0 ≤ w₁ := Finset.sum_nonneg fun i hi => (hp i (Finset.sdiff_subset hi)).le
    have hw₂ : 0 ≤ w₂ := Finset.sum_nonneg fun j hj => (hq j (Finset.sdiff_subset hj)).le
    have hv₁ : 0 ≤ v₁ := Finset.sum_nonneg fun i hi =>
      div_nonneg (sq_nonneg _) (hp i (Finset.sdiff_subset hi)).le
    have hv₂ : 0 ≤ v₂ := Finset.sum_nonneg fun j hj =>
      div_nonneg (sq_nonneg _) (hq j (Finset.sdiff_subset hj)).le
    have ha_eq : a = w₁ + w₂ := rfl
    by_cases ha0 : a = 0
    · rw [ha0, div_zero]; exact by linarith
    have ha_pos : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha0)
    have hmb_nn : 0 ≤ m - b := by
      dsimp [m, b]
      have : ∑ i ∈ U, ∑ j ∈ W, B i j ≤ ∑ i ∈ I, ∑ j ∈ J, B i j := by
        calc ∑ i ∈ U, ∑ j ∈ W, B i j
            ≤ ∑ i ∈ U, ∑ j ∈ J, B i j := Finset.sum_le_sum fun i hi =>
              Finset.sum_le_sum_of_subset_of_nonneg hW fun j hj _ => hB_nn i (hU hi) j hj
          _ ≤ ∑ i ∈ I, ∑ j ∈ J, B i j := Finset.sum_le_sum_of_subset_of_nonneg hU fun i hi _ =>
              Finset.sum_nonneg fun j hj => hB_nn i hi j hj
      linarith
    have hmb_le : m - b ≤ x₁ + x₂ := by
      dsimp [m, b, x₁, x₂]
      have hs1 := (Finset.sum_sdiff hU (f := fun i => ∑ j ∈ J, B i j)).symm
      have hs2 : ∑ i ∈ U, ∑ j ∈ J, B i j =
          (∑ i ∈ U, ∑ j ∈ J \ W, B i j) + ∑ i ∈ U, ∑ j ∈ W, B i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_sdiff hW (f := fun j => B i j)).symm
      have hs3 : ∑ i ∈ U, ∑ j ∈ J \ W, B i j ≤ ∑ j ∈ J \ W, ∑ i ∈ I, B i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j hj => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hU fun i hi _ =>
          hB_nn i hi j (Finset.sdiff_subset hj)
      linarith
    have hcs₁ : x₁ ^ 2 ≤ w₁ * v₁ := sum_sq_div_ge _ _ _ fun i hi => hp i (Finset.sdiff_subset hi)
    have hcs₂ : x₂ ^ 2 ≤ w₂ * v₂ := sum_sq_div_ge _ _ _ fun j hj => hq j (Finset.sdiff_subset hj)
    have hcomb : (x₁ + x₂) ^ 2 ≤ (w₁ + w₂) * (v₁ + v₂) :=
      two_term_cs hw₁ hw₂ hv₁ hv₂ hcs₁ hcs₂
    have hsq : (m - b) ^ 2 ≤ a * Vdel :=
      (pow_le_pow_left₀ hmb_nn hmb_le 2).trans hcomb
    exact (div_le_iff₀ ha_pos).mpr (by linarith)
  -- Step 2: 2 * b^3 ≤ L * z * Vkept
  set T : Finset ℕ := I.image r
  set bt : ℕ → ℝ := fun t => ∑ i ∈ U.filter (fun i => r i = t),
    ∑ j ∈ W.filter (fun j => s j = t), B i j
  set zt : ℕ → ℝ := fun t => ∑ i ∈ U.filter (fun i => r i = t),
    ∑ j ∈ W.filter (fun j => s j = t), if E i j then p i * q j else 0
  set vt : ℕ → ℝ := fun t =>
    (∑ i ∈ U.filter (fun i => r i = t), (∑ j ∈ W.filter (fun j => s j = t), B i j) ^ 2 / p i) +
    (∑ j ∈ W.filter (fun j => s j = t), (∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2 / q j)
  have hb_sum : b = ∑ t ∈ T, bt t := by
    dsimp [b, bt]
    have hpart : U = T.biUnion (fun t => U.filter (fun i => r i = t)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
      constructor
      · intro hi; exact ⟨r i, ⟨i, hU hi, rfl⟩, hi, rfl⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i hi => ?_
      have hri : r i = t := (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_filter_add_sum_filter_not W (fun j => s j = t)]
      have hzero : ∑ j ∈ W.filter (fun j => ¬s j = t), B i j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hsj : s j ≠ t := (Finset.mem_filter.mp hj).2
          simp [B, P, hri, Ne.symm hsj]
      simp [hzero]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hz_sum : z = ∑ t ∈ T, zt t := by
    dsimp [z, zt]
    have hpart : U = T.biUnion (fun t => U.filter (fun i => r i = t)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
      constructor
      · intro hi; exact ⟨r i, ⟨i, hU hi, rfl⟩, hi, rfl⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i hi => ?_
      have hri : r i = t := (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_filter_add_sum_filter_not W (fun j => s j = t)]
      have hzero : ∑ j ∈ W.filter (fun j => ¬s j = t),
          (if E i j ∧ r i = s j then p i * q j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hsj : s j ≠ t := (Finset.mem_filter.mp hj).2
          simp [hri, Ne.symm hsj]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsj : s j = t := (Finset.mem_filter.mp hj).2
      simp [hri, hsj]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hvt_le : ∑ t ∈ T, vt t ≤ Vkept := by
    dsimp [vt, Vkept]
    rw [Finset.sum_add_distrib]
    have hdisjU : (T : Set ℕ).PairwiseDisjoint (fun t => U.filter (fun i => r i = t)) :=
      fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hdisjW : (T : Set ℕ).PairwiseDisjoint (fun t => W.filter (fun j => s j = t)) :=
      fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun j h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hU_le : ∑ t ∈ T, ∑ i ∈ U.filter (fun i => r i = t),
        (∑ j ∈ W.filter (fun j => s j = t), B i j) ^ 2 / p i ≤
        ∑ i ∈ U, (∑ j ∈ J, B i j) ^ 2 / p i := by
      calc ∑ t ∈ T, ∑ i ∈ U.filter (fun i => r i = t),
              (∑ j ∈ W.filter (fun j => s j = t), B i j) ^ 2 / p i
          ≤ ∑ t ∈ T, ∑ i ∈ U.filter (fun i => r i = t),
              (∑ j ∈ J, B i j) ^ 2 / p i := by
            refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i hi => ?_
            have hiU : i ∈ U := (Finset.mem_filter.mp hi).1
            have hle_j : ∑ j ∈ W.filter (fun j => s j = t), B i j ≤ ∑ j ∈ J, B i j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ |>.trans hW)
                fun j hj _ => hB_nn i (hU hiU) j hj
            have hnn_j : 0 ≤ ∑ j ∈ W.filter (fun j => s j = t), B i j :=
              Finset.sum_nonneg fun j hj => hB_nn i (hU hiU) j (hW (Finset.mem_filter.mp hj).1)
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn_j hle_j 2) (hp i (hU hiU)).le
        _ = ∑ i ∈ T.biUnion (fun t => U.filter (fun i => r i = t)),
              (∑ j ∈ J, B i j) ^ 2 / p i := (Finset.sum_biUnion hdisjU).symm
        _ ≤ ∑ i ∈ U, (∑ j ∈ J, B i j) ^ 2 / p i :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.biUnion_subset.mpr fun t _ => Finset.filter_subset _ _)
              fun i hi _ => div_nonneg (sq_nonneg _) (hp i (hU hi)).le
    have hW_le : ∑ t ∈ T, ∑ j ∈ W.filter (fun j => s j = t),
        (∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2 / q j ≤
        ∑ j ∈ W, (∑ i ∈ I, B i j) ^ 2 / q j := by
      calc ∑ t ∈ T, ∑ j ∈ W.filter (fun j => s j = t),
              (∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2 / q j
          ≤ ∑ t ∈ T, ∑ j ∈ W.filter (fun j => s j = t),
              (∑ i ∈ I, B i j) ^ 2 / q j := by
            refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j hj => ?_
            have hjW : j ∈ W := (Finset.mem_filter.mp hj).1
            have hle_i : ∑ i ∈ U.filter (fun i => r i = t), B i j ≤ ∑ i ∈ I, B i j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ |>.trans hU)
                fun i hi _ => hB_nn i hi j (hW hjW)
            have hnn_i : 0 ≤ ∑ i ∈ U.filter (fun i => r i = t), B i j :=
              Finset.sum_nonneg fun i hi => hB_nn i (hU (Finset.mem_filter.mp hi).1) j (hW hjW)
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn_i hle_i 2) (hq j (hW hjW)).le
        _ = ∑ j ∈ T.biUnion (fun t => W.filter (fun j => s j = t)),
              (∑ i ∈ I, B i j) ^ 2 / q j := (Finset.sum_biUnion hdisjW).symm
        _ ≤ ∑ j ∈ W, (∑ i ∈ I, B i j) ^ 2 / q j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.biUnion_subset.mpr fun t _ => Finset.filter_subset _ _)
              fun j hj _ => div_nonneg (sq_nonneg _) (hq j (hW hj)).le
    linarith
  -- Per-t inequality: 2 * bt t ^ 3 ≤ zt t * vt t
  have hbt_nn : ∀ t ∈ T, 0 ≤ bt t := fun t _ =>
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      hB_nn i (hU (Finset.mem_filter.mp hi).1) j (hW (Finset.mem_filter.mp hj).1)
  have hzt_nn : ∀ t ∈ T, 0 ≤ zt t := fun t _ =>
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
      split_ifs
      · exact mul_nonneg (hp i (hU (Finset.mem_filter.mp hi).1)).le
          (hq j (hW (Finset.mem_filter.mp hj).1)).le
      · exact le_rfl
  have hvt_nn : ∀ t ∈ T, 0 ≤ vt t := fun t _ => by
    dsimp [vt]
    have h1 : 0 ≤ ∑ i ∈ U.filter (fun i => r i = t),
        (∑ j ∈ W.filter (fun j => s j = t), B i j) ^ 2 / p i :=
      Finset.sum_nonneg fun i hi =>
        div_nonneg (sq_nonneg _) (hp i (hU (Finset.mem_filter.mp hi).1)).le
    have h2 : 0 ≤ ∑ j ∈ W.filter (fun j => s j = t),
        (∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2 / q j :=
      Finset.sum_nonneg fun j hj =>
        div_nonneg (sq_nonneg _) (hq j (hW (Finset.mem_filter.mp hj).1)).le
    linarith
  have hper_t : ∀ t ∈ T, 2 * bt t ^ 3 ≤ zt t * vt t := by
    intro t ht
    have hgt_pos : 0 < g t := hg_pos t ht
    have hzb : zt t = g t * bt t := by
      dsimp [zt, bt]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hri : r i = t := (Finset.mem_filter.mp hi).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsj : s j = t := (Finset.mem_filter.mp hj).2
      simp only [B, P, hri, hsj, ↓reduceIte]
      split_ifs
      · field_simp [hgt_pos.ne']
      · ring
    have hsum_p : ∑ i ∈ U.filter (fun i => r i = t), p i ≤ g t := by
      dsimp [g]
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hU)
        fun i hi _ => (hp i (Finset.mem_filter.mp hi).1).le
    have hsum_q : ∑ j ∈ W.filter (fun j => s j = t), q j ≤ g t := by
      rw [hg t, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hW)
        fun j hj _ => (hq j (Finset.mem_filter.mp hj).1).le
    have hcsU : bt t ^ 2 ≤ g t * ∑ i ∈ U.filter (fun i => r i = t),
        (∑ j ∈ W.filter (fun j => s j = t), B i j) ^ 2 / p i := by
      calc bt t ^ 2
          ≤ (∑ i ∈ U.filter (fun i => r i = t), p i) *
              ∑ i ∈ U.filter (fun i => r i = t),
                (∑ j ∈ W.filter (fun j => s j = t), B i j) ^ 2 / p i :=
            sum_sq_div_ge _ _ _ fun i hi => hp i (hU (Finset.mem_filter.mp hi).1)
        _ ≤ g t * _ := mul_le_mul_of_nonneg_right hsum_p
            (Finset.sum_nonneg fun i hi =>
              div_nonneg (sq_nonneg _) (hp i (hU (Finset.mem_filter.mp hi).1)).le)
    have hcsW : bt t ^ 2 ≤ g t * ∑ j ∈ W.filter (fun j => s j = t),
        (∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2 / q j := by
      have hbt_comm : bt t = ∑ j ∈ W.filter (fun j => s j = t),
          ∑ i ∈ U.filter (fun i => r i = t), B i j := Finset.sum_comm
      rw [hbt_comm]
      calc (∑ j ∈ W.filter (fun j => s j = t),
              ∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2
          ≤ (∑ j ∈ W.filter (fun j => s j = t), q j) *
              ∑ j ∈ W.filter (fun j => s j = t),
                (∑ i ∈ U.filter (fun i => r i = t), B i j) ^ 2 / q j :=
            sum_sq_div_ge _ _ _ fun j hj => hq j (hW (Finset.mem_filter.mp hj).1)
        _ ≤ g t * _ := mul_le_mul_of_nonneg_right hsum_q
            (Finset.sum_nonneg fun j hj =>
              div_nonneg (sq_nonneg _) (hq j (hW (Finset.mem_filter.mp hj).1)).le)
    have hadd : 2 * bt t ^ 2 ≤ g t * vt t := by dsimp [vt]; linarith
    have hmul := mul_le_mul_of_nonneg_left hadd (hbt_nn t ht)
    rw [hzb]
    nlinarith
  have hholder : (∑ t ∈ T, (2 : ℝ) ^ ((1 : ℝ) / 3) * bt t) ^ 3 ≤
      (T.card : ℝ) * (∑ t ∈ T, zt t) * (∑ t ∈ T, vt t) := by
    refine holder3 T (fun t => (2 : ℝ) ^ ((1 : ℝ) / 3) * bt t) zt vt
      (fun t ht => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hbt_nn t ht))
      hzt_nn hvt_nn (fun t ht => ?_)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    exact hper_t t ht
  have hlhs : (∑ t ∈ T, (2 : ℝ) ^ ((1 : ℝ) / 3) * bt t) ^ 3 = 2 * b ^ 3 := by
    rw [← Finset.mul_sum, ← hb_sum, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hz_nn : 0 ≤ z := by rw [hz_sum]; exact Finset.sum_nonneg hzt_nn
  have hkept_goal : 2 * b ^ 3 ≤ (L : ℝ) * z * Vkept := by
    calc 2 * b ^ 3
        = (∑ t ∈ T, (2 : ℝ) ^ ((1 : ℝ) / 3) * bt t) ^ 3 := hlhs.symm
      _ ≤ (T.card : ℝ) * (∑ t ∈ T, zt t) * (∑ t ∈ T, vt t) := hholder
      _ = (L : ℝ) * z * (∑ t ∈ T, vt t) := by rw [hz_sum]
      _ ≤ (L : ℝ) * z * Vkept :=
          mul_le_mul_of_nonneg_left hvt_le (mul_nonneg (Nat.cast_nonneg _) hz_nn)
  exact hkept_goal.trans (mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (Nat.cast_nonneg _) hz_nn))
