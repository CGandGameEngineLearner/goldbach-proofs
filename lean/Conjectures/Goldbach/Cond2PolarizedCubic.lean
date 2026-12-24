import Mathlib

theorem Conjectures.Goldbach.Cond2PolarizedCubic : (∀ (A B : ℕ → ℕ → ℝ) (s : Finset ℕ),
  let U := Matrix.of fun i j : s => A i j
  let V := Matrix.of fun i j : s => B i j
  2 * (∑ t ∈ s.powersetCard 3, ∑ m ∈ t,
    Matrix.det (Matrix.of fun i j : t =>
      if (i : ℕ) = m then B i j else A i j)) =
    (Matrix.trace U ^ 2 - Matrix.trace (U * U)) * Matrix.trace V -
      2 * Matrix.trace U * Matrix.trace (U * V) +
      2 * Matrix.trace (U * U * V)) := by
  intro A B s
  dsimp only
  let U : Matrix s s ℝ := Matrix.of fun i j : s => A i j
  let V : Matrix s s ℝ := Matrix.of fun i j : s => B i j
  let F : ℕ → ℕ → ℕ → ℝ := fun i j m =>
    A i i * A j j * B m m - A i j * A j i * B m m -
      2 * A i i * A j m * B m j + 2 * A i j * A j m * B m i
  have hU : Matrix.trace U = ∑ i ∈ s, A i i := by
    change ∑ i : s, A i i = ∑ i ∈ s, A i i
    exact Finset.sum_coe_sort s (fun i => A i i)
  have hV : Matrix.trace V = ∑ m ∈ s, B m m := by
    change ∑ m : s, B m m = ∑ m ∈ s, B m m
    exact Finset.sum_coe_sort s (fun m => B m m)
  have hUU : Matrix.trace (U * U) = ∑ i ∈ s, ∑ j ∈ s, A i j * A j i := by
    simp only [U, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    trans ∑ i : s, ∑ j ∈ s, A i j * A j i
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort s (fun j => A i j * A j i)
    · exact Finset.sum_coe_sort s (fun i => ∑ j ∈ s, A i j * A j i)
  have hUV : Matrix.trace (U * V) = ∑ j ∈ s, ∑ m ∈ s, A j m * B m j := by
    simp only [U, V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    trans ∑ j : s, ∑ m ∈ s, A j m * B m j
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort s (fun m => A j m * B m j)
    · exact Finset.sum_coe_sort s (fun j => ∑ m ∈ s, A j m * B m j)
  have hUUV : Matrix.trace (U * U * V) = ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, A i j * A j m * B m i := by
    simp only [U, V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    have h1 :
        ∑ i : s, ∑ m : s, ∑ j : s, A i j * A j m * B m i =
          ∑ i ∈ s, ∑ m ∈ s, ∑ j ∈ s, A i j * A j m * B m i := by
      trans ∑ i : s, ∑ m : s, ∑ j ∈ s, A i j * A j m * B m i
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_coe_sort s (fun j => A i j * A j m * B m i)
      trans ∑ i : s, ∑ m ∈ s, ∑ j ∈ s, A i j * A j m * B m i
      · exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_coe_sort s (fun m => ∑ j ∈ s, A i j * A j m * B m i)
      · exact Finset.sum_coe_sort s (fun i => ∑ m ∈ s, ∑ j ∈ s, A i j * A j m * B m i)
    rw [h1]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h_rhs :
      (Matrix.trace U ^ 2 - Matrix.trace (U * U)) * Matrix.trace V -
        2 * Matrix.trace U * Matrix.trace (U * V) +
        2 * Matrix.trace (U * U * V) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, F i j m := by
    rw [hU, hV, hUU, hUV, hUUV]
    have h1 : (∑ i ∈ s, A i i) ^ 2 * ∑ m ∈ s, B m m =
        ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, A i i * A j j * B m m := by
      have h1a : (∑ i ∈ s, A i i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, A i i * A j j := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [h1a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have h2 : (∑ i ∈ s, ∑ j ∈ s, A i j * A j i) * ∑ m ∈ s, B m m =
        ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, A i j * A j i * B m m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have h3 : 2 * (∑ i ∈ s, A i i) * ∑ j ∈ s, ∑ m ∈ s, A j m * B m j =
        ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, 2 * A i i * A j m * B m j := by
      have h3a : 2 * ∑ i ∈ s, A i i = ∑ i ∈ s, 2 * A i i := Finset.mul_sum s _ _
      rw [h3a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have h4 : 2 * ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, A i j * A j m * B m i =
        ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, 2 * A i j * A j m * B m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [sub_mul, h1, h2, h3, h4]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => by dsimp only [F]
  have h_split :
      ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, F i j m =
        ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ m ∈ (s.erase i).erase j, F i j m := by
    have h_step1 :
        ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, F i j m =
          ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ m ∈ s, F i j m := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase s _ hi]
      have h_diag : ∑ m ∈ s, F i i m = 0 :=
        Finset.sum_eq_zero fun m _ => by dsimp only [F]; ring
      rw [h_diag, zero_add]
    rw [h_step1]
    have h_step2 :
        ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ m ∈ s, F i j m =
          ∑ i ∈ s, ∑ j ∈ s.erase i, (F i j i + F i j j + ∑ m ∈ (s.erase i).erase j, F i j m) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.add_sum_erase s (F i j) hi,
          ← Finset.add_sum_erase (s.erase i) (F i j) hj]
      ring
    rw [h_step2]
    simp_rw [Finset.sum_add_distrib]
    have h_cancel :
        (∑ i ∈ s, ∑ j ∈ s.erase i, F i j i) + (∑ i ∈ s, ∑ j ∈ s.erase i, F i j j) = 0 := by
      have h_swap :
          ∑ i ∈ s, ∑ j ∈ s.erase i, F i j j = ∑ i ∈ s, ∑ j ∈ s.erase i, F j i i := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
          exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          cases h.1; cases h.2; rfl
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_erase] at hp
          exact ⟨⟨j, i⟩, by simp [hp.1, hp.2.1.symm, hp.2.2], rfl⟩
      rw [h_swap]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by dsimp only [F]; ring
    linarith
  have h_det : ∀ t ∈ s.powersetCard 3, ∀ m ∈ t,
      2 * Matrix.det (Matrix.of fun i j : t => if (i : ℕ) = m then B i j else A i j) =
        ∑ i ∈ t.erase m, ∑ j ∈ (t.erase m).erase i, F i j m := by
    intro t ht m hm
    have hcard : t.card = 3 := (Finset.mem_powersetCard.mp ht).2
    have hcard2 : (t.erase m).card = 2 := by
      rw [Finset.card_erase_of_mem hm, hcard]
    rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, htab⟩
    have ha_er : a ∈ t.erase m := by rw [htab]; simp
    have hb_er : b ∈ t.erase m := by rw [htab]; simp
    have ham : a ≠ m := Finset.ne_of_mem_erase ha_er
    have hbm : b ≠ m := Finset.ne_of_mem_erase hb_er
    have ha : a ∈ t := Finset.mem_of_mem_erase ha_er
    have hb : b ∈ t := Finset.mem_of_mem_erase hb_er
    have hteq : t = {m, a, b} := by
      rw [← Finset.insert_erase hm, htab]
    let e : Fin 3 ≃ t :=
      { toFun := fun
          | 0 => ⟨m, hm⟩
          | 1 => ⟨a, ha⟩
          | 2 => ⟨b, hb⟩
        invFun := fun x =>
          if (x : ℕ) = m then 0 else if (x : ℕ) = a then 1 else 2
        left_inv := fun i => by fin_cases i <;> simp [ham, hbm, hab, ham.symm, hbm.symm, hab.symm]
        right_inv := fun ⟨x, hx⟩ => by
          have : x = m ∨ x = a ∨ x = b := by simpa [hteq] using hx
          rcases this with rfl | rfl | rfl <;> simp [ham, hbm, hab.symm] }
    have h_reindex :
        Matrix.det (Matrix.of fun i j : t => if (i : ℕ) = m then B i j else A i j) =
          Matrix.det (Matrix.of fun i j : Fin 3 =>
            if ((e i : t) : ℕ) = m then B (e i) (e j) else A (e i) (e j)) := by
      rw [← Matrix.det_reindex_self e.symm]
      rfl
    rw [h_reindex, Matrix.det_fin_three, htab, Finset.sum_pair hab]
    have her_a : ({a, b} : Finset ℕ).erase a = {b} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, rfl | rfl⟩
        · exact (hxa rfl).elim
        · rfl
      · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
    have her_b : ({a, b} : Finset ℕ).erase b = {a} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxb, rfl | rfl⟩
        · rfl
        · exact (hxb rfl).elim
      · rintro rfl; exact ⟨hab, Or.inl rfl⟩
    rw [her_a, her_b, Finset.sum_singleton, Finset.sum_singleton]
    simp only [e, Equiv.coe_fn_mk, Matrix.of_apply, ham, hbm, ↓reduceIte, F]
    ring
  have h_bij :
      ∑ t ∈ s.powersetCard 3, ∑ m ∈ t, ∑ i ∈ t.erase m, ∑ j ∈ (t.erase m).erase i, F i j m =
        ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ m ∈ (s.erase i).erase j, F i j m := by
    have hL :
        ∑ p ∈ (s.powersetCard 3).sigma (fun t => t.sigma fun m => (t.erase m).sigma fun i => (t.erase m).erase i),
          F p.2.2.1 p.2.2.2 p.2.1 =
        ∑ t ∈ s.powersetCard 3, ∑ m ∈ t, ∑ i ∈ t.erase m, ∑ j ∈ (t.erase m).erase i, F i j m := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_sigma]
    have hR :
        ∑ q ∈ s.sigma (fun i => (s.erase i).sigma fun j => (s.erase i).erase j),
          F q.1 q.2.1 q.2.2 =
        ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ m ∈ (s.erase i).erase j, F i j m := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sigma]
    rw [← hL, ← hR]
    refine Finset.sum_bij (fun p _ => ⟨p.2.2.1, p.2.2.2, p.2.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨t, m, i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase] at hp ⊢
      rcases hp with ⟨⟨ht_sub, _⟩, hm_t, ⟨hi_m, hi_t⟩, ⟨hj_i, hj_m, hj_t⟩⟩
      exact ⟨ht_sub hi_t, ⟨hj_i, ht_sub hj_t⟩, ⟨hj_m.symm, hi_m.symm, ht_sub hm_t⟩⟩
    · rintro ⟨t₁, m₁, i₁, j₁⟩ hp₁ ⟨t₂, m₂, i₂, j₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase] at hp₁ hp₂
      rcases hp₁ with ⟨⟨_, hcard₁⟩, hm₁, ⟨hi_m, hi₁⟩, ⟨hj_i, hj_m, hj₁⟩⟩
      rcases hp₂ with ⟨⟨_, hcard₂⟩, hm₂, ⟨_, hi₂⟩, ⟨_, _, hj₂⟩⟩
      have hcard3 : ({i₁, j₁, m₁} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hj_m
        · simp [hj_i.symm, hi_m]
      have hsub₁ : {i₁, j₁, m₁} ⊆ t₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hsub₂ : {i₁, j₁, m₁} ⊆ t₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have ht_eq₁ : t₁ = {i₁, j₁, m₁} :=
        (Finset.eq_of_subset_of_card_le hsub₁ (by omega)).symm
      have ht_eq₂ : t₂ = {i₁, j₁, m₁} :=
        (Finset.eq_of_subset_of_card_le hsub₂ (by omega)).symm
      subst ht_eq₁; subst ht_eq₂; rfl
    · rintro ⟨i, j, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp
      rcases hp with ⟨hi_s, ⟨hj_i, hj_s⟩, ⟨hm_j, hm_i, hm_s⟩⟩
      have hcard3 : ({i, j, m} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hm_j.symm
        · simp [hj_i.symm, hm_i.symm]
      refine ⟨⟨{i, j, m}, m, i, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase]
      refine ⟨⟨?_, hcard3⟩, by simp, ⟨hm_i.symm, by simp⟩,
        ⟨hj_i, hm_j.symm, by simp⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  calc
    2 * ∑ t ∈ s.powersetCard 3, ∑ m ∈ t,
        Matrix.det (Matrix.of fun i j : t => if (i : ℕ) = m then B i j else A i j)
      = ∑ t ∈ s.powersetCard 3, ∑ m ∈ t,
          2 * Matrix.det (Matrix.of fun i j : t => if (i : ℕ) = m then B i j else A i j) := by
          simp_rw [Finset.mul_sum]
    _ = ∑ t ∈ s.powersetCard 3, ∑ m ∈ t, ∑ i ∈ t.erase m, ∑ j ∈ (t.erase m).erase i, F i j m :=
          Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun m hm => h_det t ht m hm
    _ = ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ m ∈ (s.erase i).erase j, F i j m := h_bij
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, F i j m := h_split.symm
    _ = (Matrix.trace U ^ 2 - Matrix.trace (U * U)) * Matrix.trace V -
          2 * Matrix.trace U * Matrix.trace (U * V) +
          2 * Matrix.trace (U * U * V) := h_rhs.symm
