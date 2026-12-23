import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic


private lemma gibbs_pt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * Real.log a - a * Real.log b := by
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have ha' : a = 0 := ha0.symm
    rw [ha']
    nlinarith [hb]
  · by_cases hb0 : b = 0
    · have ha0' : a = 0 := hab hb0
      subst ha0'
      subst hb0
      simp
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
      have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hapos)
      have heq1 : a * Real.log (b / a) = a * Real.log b - a * Real.log a := by
        rw [Real.log_div (ne_of_gt hbpos) (ne_of_gt hapos), mul_sub]
      have heq2 : a * (b / a - 1) = b - a := by
        field_simp [ne_of_gt hapos]
      rw [heq1, heq2] at h1
      linarith

private lemma entropy_le_log_card {β : Type*} [Fintype β] (M : β → ℝ)
    (hM : ∀ i, 0 ≤ M i) (hsum : ∑ i, M i = 1) :
    -(∑ i, M i * Real.log (M i)) ≤ Real.log (Fintype.card β) := by
  classical
  by_cases hcard : Fintype.card β = 0
  · haveI : IsEmpty β := Fintype.card_eq_zero_iff.mp hcard
    simp at hsum
  · have hN : (0 : ℝ) < (Fintype.card β : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hinvpos : (0 : ℝ) < (Fintype.card β : ℝ)⁻¹ := inv_pos.mpr hN
    have hpt : ∀ i ∈ (Finset.univ : Finset β),
        M i - ((Fintype.card β : ℝ)⁻¹) ≤
          M i * Real.log (M i) - M i * Real.log ((Fintype.card β : ℝ)⁻¹) := by
      intro i _
      exact gibbs_pt (hM i) (le_of_lt hinvpos) (fun h => absurd h (ne_of_gt hinvpos))
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_sub_distrib] at hsum_le
    have hfac : ∑ i : β, M i * Real.log ((Fintype.card β : ℝ)⁻¹)
        = Real.log ((Fintype.card β : ℝ)⁻¹) := by
      rw [← Finset.sum_mul, hsum, one_mul]
    rw [hfac, Real.log_inv] at hsum_le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    have hinv : (Fintype.card β : ℝ) * (Fintype.card β : ℝ)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hN)
    rw [hinv] at hsum_le
    linarith
theorem Conjectures.InfoInequalities.MaxEntropy : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    ∀ (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)), Dist n k p → H n k p S ≤ S.card * Real.log k) := by
  classical
  dsimp only
  intro n k p S hDist
  obtain ⟨hp0, hpsum⟩ := hDist
  let gS : (Fin n → Fin k) → (↥S → Fin k) := fun x i => x i.1
  have hfib : ∀ (x y : Fin n → Fin k),
      y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i)
        ↔ gS y = gS x := by
    intro x y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      funext i
      exact h i.1 i.2
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
  let M : (↥S → Fin k) → ℝ := fun c =>
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => gS y = c), p y
  have hM0 : ∀ c, 0 ≤ M c := by
    intro c
    apply Finset.sum_nonneg
    intro y _
    exact hp0 y
  have hMsum : ∑ c : ↥S → Fin k, M c = 1 := by
    calc ∑ c : ↥S → Fin k, M c
        = ∑ c : ↥S → Fin k, ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => gS y = c), p y := rfl
      _ = ∑ y : Fin n → Fin k, p y :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := gS) (fun i _ => Finset.mem_univ _) p
      _ = 1 := hpsum
  have hHeq : (∑ x : Fin n → Fin k,
      -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k =>
        ∀ i ∈ S, y i = x i), p y))) = ∑ c : ↥S → Fin k, -(M c * Real.log (M c)) := by
    calc (∑ x : Fin n → Fin k,
          -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k =>
            ∀ i ∈ S, y i = x i), p y)))
        = ∑ c : ↥S → Fin k, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin k => gS x = c),
            -(p x * Real.log (∑ y ∈ Finset.univ.filter
              (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y)) := by
          exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := gS) (fun i _ => Finset.mem_univ _) _).symm
      _ = ∑ c : ↥S → Fin k, -(M c * Real.log (M c)) := by
          apply Finset.sum_congr rfl
          intro c _
          have hinner : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Fin k => gS x = c),
              (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y)
                = M c := by
            intro x hx
            have hxc : gS x = c := (Finset.mem_filter.mp hx).2
            have hset : Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i)
                = Finset.univ.filter (fun y : Fin n → Fin k => gS y = c) := by
              apply Finset.ext
              intro y
              have hy1 : (y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i))
                  ↔ gS y = gS x := hfib x y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 ⊢
              rw [hy1, hxc]
            rw [hset]
          calc (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin k => gS x = c),
                -(p x * Real.log (∑ y ∈ Finset.univ.filter
                  (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y)))
              = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin k => gS x = c),
                  -(p x * Real.log (M c)) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [hinner x hx]
            _ = -(M c * Real.log (M c)) := by
                have hterm : ∀ x : Fin n → Fin k, -(p x * Real.log (M c))
                    = (-Real.log (M c)) * p x := by intro x; ring
                simp_rw [hterm]
                rw [← Finset.mul_sum]
                have hMdef : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => gS y = c), p y)
                    = M c := rfl
                rw [hMdef]
                ring
  show (∑ x : Fin n → Fin k,
      -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k =>
        ∀ i ∈ S, y i = x i), p y))) ≤ S.card * Real.log k
  rw [hHeq, Finset.sum_neg_distrib]
  have hbound := entropy_le_log_card M hM0 hMsum
  refine hbound.trans ?_
  have hcard : Fintype.card (↥S → Fin k) = k ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Real.log_pow]
