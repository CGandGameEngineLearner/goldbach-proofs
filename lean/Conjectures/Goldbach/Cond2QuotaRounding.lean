import Mathlib

private lemma sum_update_two {I E : Type*} [DecidableEq I] [AddCommGroup E]
    (S : Finset I) {a b : I} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (p : I → ℝ) (t : ℝ) (g : I → ℝ → E) :
    (∑ i ∈ S, g i (Function.update (Function.update p a (p a + t)) b (p b - t) i)) =
      (∑ i ∈ S, g i (p i)) + (g a (p a + t) - g a (p a)) + (g b (p b - t) - g b (p b)) := by
  let p' := Function.update (Function.update p a (p a + t)) b (p b - t)
  have hb_mem : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h1 : ∑ i ∈ S, g i (p' i) =
      g a (p' a) + g b (p' b) + ∑ i ∈ (S.erase a).erase b, g i (p' i) := by
    rw [← Finset.sum_erase_add S _ ha, ← Finset.sum_erase_add (S.erase a) _ hb_mem]
    abel
  have h2 : ∑ i ∈ S, g i (p i) =
      g a (p a) + g b (p b) + ∑ i ∈ (S.erase a).erase b, g i (p i) := by
    rw [← Finset.sum_erase_add S _ ha, ← Finset.sum_erase_add (S.erase a) _ hb_mem]
    abel
  have hrest : ∑ i ∈ (S.erase a).erase b, g i (p' i) =
      ∑ i ∈ (S.erase a).erase b, g i (p i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp only [p', Function.update_of_ne hib, Function.update_of_ne hia]
  have hpa : p' a = p a + t := by
    simp only [p', Function.update_of_ne hab, Function.update_self]
  have hpb : p' b = p b - t := by
    simp only [p', Function.update_self]
  rw [h1, h2, hrest, hpa, hpb]
  abel

private lemma exists_other_frac {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (q : I → J) (k : J → ℕ) (p : I → ℝ) (a : I)
    (hbounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hquota : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => q i = j), p i) = (k j : ℝ))
    (ha : 0 < p a ∧ p a < 1) :
    ∃ b : I, b ≠ a ∧ q b = q a ∧ 0 < p b ∧ p b < 1 := by
  by_contra hno
  push Not at hno
  let F := Finset.univ.filter (fun i => q i = q a)
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
  let S := (F.erase a).filter (fun i => p i = 1)
  have hrest : ∑ i ∈ F.erase a, p i = (S.card : ℝ) := by
    have hsum : ∑ i ∈ F.erase a, p i =
        ∑ i ∈ F.erase a, (if p i = 1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      have hqi : q i = q a := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hge : 0 ≤ p i := (hbounds i).1
      have hle : p i ≤ 1 := (hbounds i).2
      by_cases h0 : p i = 0
      · simp only [h0, zero_ne_one, ite_false]
      · have hpos : 0 < p i := lt_of_le_of_ne hge (Ne.symm h0)
        have h1 : 1 ≤ p i := hno i hia hqi hpos
        have heq1 : p i = 1 := le_antisymm hle h1
        simp only [heq1, ite_true]
    rw [hsum, Finset.sum_boole]
  have htot : p a + (S.card : ℝ) = (k (q a) : ℝ) := by
    rw [← hrest, add_comm, Finset.sum_erase_add F p haF]
    exact hquota (q a)
  by_cases hkm : k (q a) ≤ S.card
  · have : (k (q a) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hkm
    linarith [ha.1]
  · have hsucc : S.card + 1 ≤ k (q a) := Nat.succ_le_of_lt (Nat.lt_of_not_ge hkm)
    have : (S.card : ℝ) + 1 ≤ (k (q a) : ℝ) := by exact_mod_cast hsucc
    linarith [ha.2]

private lemma norm_sq_perturbation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v xa xb : H) (pa pb t : ℝ) :
    (‖v + t • (xa - xb)‖^2 +
        2 * ((pa + t) * (1 - (pa + t)) * ‖xa‖^2 + (pb - t) * (1 - (pb - t)) * ‖xb‖^2)) -
      (‖v‖^2 + 2 * (pa * (1 - pa) * ‖xa‖^2 + pb * (1 - pb) * ‖xb‖^2)) =
    t * (2 * inner ℝ v (xa - xb) + 2 * (1 - 2 * pa) * ‖xa‖^2 - 2 * (1 - 2 * pb) * ‖xb‖^2) -
      t^2 * ‖xa + xb‖^2 := by
  have hv : ‖v + t • (xa - xb)‖^2 =
      ‖v‖^2 + 2 * t * inner ℝ v (xa - xb) + t^2 * ‖xa - xb‖^2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  have hpara : ‖xa - xb‖^2 + ‖xa + xb‖^2 = 2 * (‖xa‖^2 + ‖xb‖^2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  rw [hv]
  linear_combination t^2 * hpara

theorem Conjectures.Goldbach.Cond2QuotaRounding : (∀ (I J H : Type) [Fintype I] [DecidableEq J] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (q : I → J) (k : J → ℕ) (p : I → ℝ) (x : I → H) (z : H),
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
  (∀ j, (∑ i ∈ Finset.univ.filter (fun i => q i = j), p i) = (k j : ℝ)) →
  ∃ s : Finset I, (∀ j, (s.filter (fun i => q i = j)).card = k j) ∧
    (∀ i, (p i = 0 → i ∉ s) ∧ (p i = 1 → i ∈ s)) ∧
    ‖z + ∑ i ∈ s, x i‖^2 ≤ ‖z + ∑ i, p i • x i‖^2 +
      2 * ∑ i, p i * (1 - p i) * ‖x i‖^2) := by
  intro I J H _ _ _ _ q k p x z hp hq
  classical
  have hmain : ∀ m : ℕ, ∀ p : I → ℝ,
      (Finset.univ.filter (fun i => 0 < p i ∧ p i < 1)).card = m →
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      (∀ j, (∑ i ∈ Finset.univ.filter (fun i => q i = j), p i) = (k j : ℝ)) →
      ∃ s : Finset I, (∀ j, (s.filter (fun i => q i = j)).card = k j) ∧
        (∀ i, (p i = 0 → i ∉ s) ∧ (p i = 1 → i ∈ s)) ∧
        ‖z + ∑ i ∈ s, x i‖^2 ≤ ‖z + ∑ i, p i • x i‖^2 +
          2 * ∑ i, p i * (1 - p i) * ‖x i‖^2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro p hm hbounds hquota
      by_cases hfrac : (Finset.univ.filter (fun i => 0 < p i ∧ p i < 1)).Nonempty
      · rcases hfrac with ⟨a, ha_mem⟩
        have ha : 0 < p a ∧ p a < 1 := (Finset.mem_filter.mp ha_mem).2
        rcases exists_other_frac q k p a hbounds hquota ha with ⟨b, hba, hqb, hb⟩
        have hab : a ≠ b := hba.symm
        let v : H := z + ∑ i, p i • x i
        let L : ℝ := 2 * inner ℝ v (x a - x b) + 2 * (1 - 2 * p a) * ‖x a‖^2 -
          2 * (1 - 2 * p b) * ‖x b‖^2
        let t : ℝ := if L ≤ 0 then min (1 - p a) (p b) else -min (p a) (1 - p b)
        have hpa_lo : 0 ≤ p a + t := by
          dsimp only [t]
          split_ifs
          · have hmin : 0 ≤ min (1 - p a) (p b) := le_min (by linarith [ha.2]) (by linarith [hb.1])
            linarith [ha.1]
          · have hmin : min (p a) (1 - p b) ≤ p a := min_le_left _ _
            linarith
        have hpa_hi : p a + t ≤ 1 := by
          dsimp only [t]
          split_ifs
          · have hmin : min (1 - p a) (p b) ≤ 1 - p a := min_le_left _ _
            linarith
          · have hmin : 0 ≤ min (p a) (1 - p b) := le_min (by linarith [ha.1]) (by linarith [hb.2])
            linarith [ha.2]
        have hpb_lo : 0 ≤ p b - t := by
          dsimp only [t]
          split_ifs
          · have hmin : min (1 - p a) (p b) ≤ p b := min_le_right _ _
            linarith
          · have hmin : 0 ≤ min (p a) (1 - p b) := le_min (by linarith [ha.1]) (by linarith [hb.2])
            linarith [hb.1]
        have hpb_hi : p b - t ≤ 1 := by
          dsimp only [t]
          split_ifs
          · have hmin : 0 ≤ min (1 - p a) (p b) := le_min (by linarith [ha.2]) (by linarith [hb.1])
            linarith [hb.2]
          · have hmin : min (p a) (1 - p b) ≤ 1 - p b := min_le_right _ _
            linarith
        have hkill : p a + t = 0 ∨ p a + t = 1 ∨ p b - t = 0 ∨ p b - t = 1 := by
          dsimp only [t]
          split_ifs
          · rcases min_cases (1 - p a) (p b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · right; left; linarith
            · right; right; left; linarith
          · rcases min_cases (p a) (1 - p b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · left; linarith
            · right; right; right; linarith
        have htL : t * L ≤ 0 := by
          dsimp only [t]
          split_ifs with hL
          · exact mul_nonpos_of_nonneg_of_nonpos
              (le_min (by linarith [ha.2]) (by linarith [hb.1])) hL
          · have hpos : 0 < L := lt_of_not_ge hL
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (le_min (by linarith [ha.1]) (by linarith [hb.2]))) (le_of_lt hpos)
        let p' : I → ℝ := Function.update (Function.update p a (p a + t)) b (p b - t)
        have hbounds' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := by
          intro i
          by_cases hib : i = b
          · subst hib; simp only [p', Function.update_self]; exact ⟨hpb_lo, hpb_hi⟩
          · by_cases hia : i = a
            · subst hia; simp only [p', Function.update_of_ne hab, Function.update_self]
              exact ⟨hpa_lo, hpa_hi⟩
            · simp only [p', Function.update_of_ne hib, Function.update_of_ne hia]
              exact hbounds i
        have hquota' : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => q i = j), p' i) = (k j : ℝ) := by
          intro j
          by_cases hj : q a = j
          · have haF : a ∈ Finset.univ.filter (fun i => q i = j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, hj⟩
            have hbF : b ∈ Finset.univ.filter (fun i => q i = j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hqb.trans hj⟩
            have hsum := sum_update_two (Finset.univ.filter (fun i => q i = j)) hab haF hbF p t
              (fun _ r => r)
            have : ∑ i ∈ Finset.univ.filter (fun i => q i = j), p' i =
                ∑ i ∈ Finset.univ.filter (fun i => q i = j), p i := by
              change (∑ i ∈ Finset.univ.filter (fun i => q i = j),
                (fun _ r => r) i (p' i)) = _
              rw [show p' = Function.update (Function.update p a (p a + t)) b (p b - t) from rfl,
                hsum]
              ring
            rw [this, hquota j]
          · have hsum : ∑ i ∈ Finset.univ.filter (fun i => q i = j), p' i =
                ∑ i ∈ Finset.univ.filter (fun i => q i = j), p i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hqi : q i = j := (Finset.mem_filter.mp hi).2
              have hia : i ≠ a := fun h => hj (by rw [← h, hqi])
              have hib : i ≠ b := fun h => hj (by rw [← hqb, ← h, hqi])
              simp only [p', Function.update_of_ne hib, Function.update_of_ne hia]
            rw [hsum, hquota j]
        have hsub : Finset.univ.filter (fun i => 0 < p' i ∧ p' i < 1) ⊂
            Finset.univ.filter (fun i => 0 < p i ∧ p i < 1) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            have hp'i : 0 < p' i ∧ p' i < 1 := (Finset.mem_filter.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            by_cases hib : i = b
            · subst hib; exact hb
            · by_cases hia : i = a
              · subst hia; exact ha
              · simp only [p', Function.update_of_ne hib, Function.update_of_ne hia] at hp'i
                exact hp'i
          · intro heq
            have hpa' : p' a = p a + t := by
              simp only [p', Function.update_of_ne hab, Function.update_self]
            have hpb' : p' b = p b - t := by
              simp only [p', Function.update_self]
            have ha_in : a ∈ Finset.univ.filter (fun i => 0 < p' i ∧ p' i < 1) := by
              rw [heq]; exact ha_mem
            have hb_in : b ∈ Finset.univ.filter (fun i => 0 < p' i ∧ p' i < 1) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
            have hpa_f : 0 < p a + t ∧ p a + t < 1 := by
              rw [← hpa']; exact (Finset.mem_filter.mp ha_in).2
            have hpb_f : 0 < p b - t ∧ p b - t < 1 := by
              rw [← hpb']; exact (Finset.mem_filter.mp hb_in).2
            rcases hkill with h | h | h | h <;> linarith
        have hlt : (Finset.univ.filter (fun i => 0 < p' i ∧ p' i < 1)).card < m := by
          rw [← hm]; exact Finset.card_lt_card hsub
        have hvec : z + ∑ i, p' i • x i = v + t • (x a - x b) := by
          have hsum := sum_update_two Finset.univ hab (Finset.mem_univ a) (Finset.mem_univ b) p t
            (fun i r => r • x i)
          dsimp only [v, p']
          rw [hsum]
          have h1 : (p a + t) • x a - p a • x a = t • x a := by
            rw [add_smul, add_sub_cancel_left]
          have h2 : (p b - t) • x b - p b • x b = -(t • x b) := by
            rw [sub_smul, sub_sub_cancel_left]
          rw [h1, h2, smul_sub]
          abel
        have hvar : ∑ i, p' i * (1 - p' i) * ‖x i‖^2 =
            (∑ i, p i * (1 - p i) * ‖x i‖^2) +
              (((p a + t) * (1 - (p a + t)) * ‖x a‖^2 + (p b - t) * (1 - (p b - t)) * ‖x b‖^2) -
                (p a * (1 - p a) * ‖x a‖^2 + p b * (1 - p b) * ‖x b‖^2)) := by
          have hsum := sum_update_two Finset.univ hab (Finset.mem_univ a) (Finset.mem_univ b) p t
            (fun i r => r * (1 - r) * ‖x i‖^2)
          dsimp only [p']
          rw [hsum]
          ring
        have hphi : ‖z + ∑ i, p' i • x i‖^2 + 2 * ∑ i, p' i * (1 - p' i) * ‖x i‖^2 ≤
            ‖z + ∑ i, p i • x i‖^2 + 2 * ∑ i, p i * (1 - p i) * ‖x i‖^2 := by
          have hpert := norm_sq_perturbation v (x a) (x b) (p a) (p b) t
          have hsq : 0 ≤ t^2 * ‖x a + x b‖^2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
          rw [hvec, hvar]
          dsimp only [v, L] at hpert htL ⊢
          linarith
        rcases ih _ hlt p' rfl hbounds' hquota' with ⟨s, hs_card, hs_end, hs_bound⟩
        refine ⟨s, hs_card, ?_, hs_bound.trans hphi⟩
        intro i
        have hia : i ≠ a ∨ p i ≠ 0 ∧ p i ≠ 1 := by
          by_cases h : i = a
          · subst h; right; exact ⟨ne_of_gt ha.1, ne_of_lt ha.2⟩
          · left; exact h
        have hib : i ≠ b ∨ p i ≠ 0 ∧ p i ≠ 1 := by
          by_cases h : i = b
          · subst h; right; exact ⟨ne_of_gt hb.1, ne_of_lt hb.2⟩
          · left; exact h
        constructor
        · intro h0
          have hne_a : i ≠ a := hia.resolve_right (fun h => h.1 h0)
          have hne_b : i ≠ b := hib.resolve_right (fun h => h.1 h0)
          refine (hs_end i).1 ?_
          simp only [p', Function.update_of_ne hne_b, Function.update_of_ne hne_a, h0]
        · intro h1
          have hne_a : i ≠ a := hia.resolve_right (fun h => h.2 h1)
          have hne_b : i ≠ b := hib.resolve_right (fun h => h.2 h1)
          refine (hs_end i).2 ?_
          simp only [p', Function.update_of_ne hne_b, Function.update_of_ne hne_a, h1]
      · rw [Finset.not_nonempty_iff_eq_empty] at hfrac
        have hbin : ∀ i, p i = 0 ∨ p i = 1 := by
          intro i
          by_contra h
          push Not at h
          have hpos : 0 < p i := lt_of_le_of_ne (hbounds i).1 (Ne.symm h.1)
          have hlt1 : p i < 1 := lt_of_le_of_ne (hbounds i).2 h.2
          have : i ∈ Finset.univ.filter (fun i => 0 < p i ∧ p i < 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hlt1⟩
          rw [hfrac] at this
          simp only [Finset.notMem_empty] at this
        let s : Finset I := Finset.univ.filter (fun i => p i = 1)
        refine ⟨s, ?_, ?_, ?_⟩
        · intro j
          have hsum : ∑ i ∈ Finset.univ.filter (fun i => q i = j), p i =
              ((s.filter (fun i => q i = j)).card : ℝ) := by
            have h1 : ∑ i ∈ Finset.univ.filter (fun i => q i = j), p i =
                ∑ i ∈ Finset.univ.filter (fun i => q i = j),
                  (if p i = 1 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rcases hbin i with h0 | h1
              · simp only [h0, zero_ne_one, ite_false]
              · simp only [h1, ite_true]
            rw [h1, Finset.sum_boole]
            congr 1
            congr 1
            ext i
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          have hcast : ((s.filter (fun i => q i = j)).card : ℝ) = (k j : ℝ) := by
            rw [← hsum, hquota j]
          exact_mod_cast hcast
        · intro i
          constructor
          · intro h0 hi
            have h1 : p i = 1 := (Finset.mem_filter.mp hi).2
            linarith
          · intro h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        · have hvec : ∑ i, p i • x i = ∑ i ∈ s, x i := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i = 1)]
            have h1 : ∑ i ∈ Finset.univ.filter (fun i => p i = 1), p i • x i =
                ∑ i ∈ s, x i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [(Finset.mem_filter.mp hi).2, one_smul]
            have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ p i = 1), p i • x i = 0 := by
              refine Finset.sum_eq_zero ?_
              intro i hi
              have hne : p i ≠ 1 := (Finset.mem_filter.mp hi).2
              have h0 : p i = 0 := (hbin i).resolve_right hne
              rw [h0, zero_smul]
            rw [h1, h2, add_zero]
          have hvar : ∑ i, p i * (1 - p i) * ‖x i‖^2 = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i _
            rcases hbin i with h0 | h1
            · rw [h0]; ring
            · rw [h1]; ring
          rw [hvec, hvar]
          linarith
  exact hmain _ p rfl hp hq
