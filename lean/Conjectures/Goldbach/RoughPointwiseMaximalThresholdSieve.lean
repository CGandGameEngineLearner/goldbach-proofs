import Mathlib

private lemma euler_term_nonpos (d : ℕ) :
    (-1 : ℤ) + (d : ℤ) - (Nat.choose d 2 : ℤ) ≤ 0 := by
  have h : 2 * Nat.choose d 2 = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  cases d with
  | zero => decide
  | succ n =>
    have h2 : 2 * (Nat.choose (n + 1) 2 : ℤ) = ((n : ℤ) + 1) * (n : ℤ) := by
      have h' : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by simpa using h
      exact_mod_cast h'
    have hsq : (0 : ℤ) ≤ ((n : ℤ) - 1) * (n : ℤ) := by
      cases n with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have h1 : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; linarith
        have h2' : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by push_cast; linarith
        exact mul_nonneg h1 h2'
    push_cast
    linarith

private lemma card_pairs_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    ((s ×ˢ s).filter (fun p : α × α => p.1 < p.2)).card = Nat.choose s.card 2 := by
  classical
  have hbij : ((s ×ˢ s).filter (fun p : α × α => p.1 < p.2)).card = (s.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset α)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.2)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2
    · intro p hp q hq heq
      simp only [Finset.mem_filter, Finset.mem_product] at hp hq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset α) := by
        rw [← heq]
        simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset α) := by
        rw [← heq]
        simp
      have h3 : q.1 ∈ ({p.1, p.2} : Finset α) := by
        rw [heq]
        simp
      have h4 : q.2 ∈ ({p.1, p.2} : Finset α) := by
        rw [heq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      ext
      · rcases h1 with h1 | h1
        · exact h1
        · rcases h3 with h3 | h3
          · exact h3.symm
          · have hlt : q.1 < p.1 := hq.2.trans_eq h1.symm
            rw [h3] at hlt
            exact absurd (lt_trans hp.2 hlt) (lt_irrefl _)
      · rcases h2 with h2 | h2
        · rcases h4 with h4 | h4
          · have hlt : p.1 < q.1 := hp.2.trans_eq h2
            rw [← h4] at hlt
            exact absurd (lt_trans hq.2 hlt) (lt_irrefl _)
          · exact h4.symm
        · exact h2
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      rcases Finset.card_eq_two.mp hA.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hA.1 (by simp), hA.1 (by simp)⟩, hlt⟩
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hA.1 (by simp), hA.1 (by simp)⟩, hgt⟩
  rw [hbij, Finset.card_powersetCard]

private lemma part1_euler : (by
  classical
  exact
    ∀ (k : ℕ) (t : Fin k → ℝ) (P : ℝ → ℝ → Prop),
      1 ≤ k → Monotone t →
      (∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ → P x₂ y₂ → P x₁ y₁) →
      let E : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p => p.1 < p.2 ∧ P (t p.1) (t p.2))
      let T : Finset (Fin k × Fin k × Fin k) :=
        Finset.univ.filter (fun tr =>
          tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
          P (t tr.1) (t tr.2.1) ∧ P (t tr.1) (t tr.2.2) ∧ P (t tr.2.1) (t tr.2.2))
      let dB : Fin k → ℕ := fun j =>
        (Finset.univ.filter (fun i : Fin k => i < j ∧ P (t i) (t j))).card
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => (0 : ℕ) < j.val),
          ((-1 : ℤ) + (dB j : ℤ) - (Nat.choose (dB j) 2 : ℤ))) ∧
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) ≤ 0)) := by
  classical
  intro k t P hk hmono hanti E T dB
  set J : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (0 : ℕ) < j.val)
  set N : Fin k → Finset (Fin k) := fun j =>
    Finset.univ.filter (fun i : Fin k => i < j ∧ P (t i) (t j))
  have hdB : ∀ j : Fin k, dB j = (N j).card := fun j => rfl
  have hN0 : ∀ j : Fin k, j.val = 0 → N j = ∅ := by
    intro j hj
    ext i
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    have : i.val < j.val := hi.1
    omega
  have hJcard : (J.card : ℤ) = (k : ℤ) - 1 := by
    have hJeq : J = Finset.univ.erase (⟨0, hk⟩ : Fin k) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        ne_eq, Fin.ext_iff, Fin.val_mk]
      exact Nat.pos_iff_ne_zero
    have hJnat : J.card = k - 1 := by
      rw [hJeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hJnat, Nat.cast_sub hk]
    simp
  have hE : E.card = ∑ j ∈ J, (N j).card := by
    have h1 : E.card = (J.sigma (fun j => N j)).card := by
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, J, N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le p.1.val) hp.1, hp.1, hp.2⟩
      · intro p _ q _ h
        cases p; cases q
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro s hs
        simp only [Finset.mem_sigma, J, N, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨(s.2, s.1), ?_, rfl⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs.2
    rw [h1, Finset.card_sigma]
  have hT : T.card = ∑ j ∈ J, Nat.choose (N j).card 2 := by
    have h1 : T.card = (J.sigma (fun j => ((N j) ×ˢ (N j)).filter (fun p => p.1 < p.2))).card := by
      refine Finset.card_bij (fun tr _ => ⟨tr.2.2, (tr.1, tr.2.1)⟩) ?_ ?_ ?_
      · intro tr htr
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htr
        rcases htr with ⟨h12, h23, hP12, hP13, hP23⟩
        simp only [Finset.mem_sigma, J, N, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le tr.1.val) (lt_trans h12 h23),
          ⟨⟨lt_trans h12 h23, hP13⟩, ⟨h23, hP23⟩⟩, h12⟩
      · intro tr₁ _ tr₂ _ h
        rcases tr₁ with ⟨a1, b1, c1⟩
        rcases tr₂ with ⟨a2, b2, c2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl
      · intro s hs
        simp only [Finset.mem_sigma, J, N, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hs
        rcases hs with ⟨_, ⟨⟨h13, hP13⟩, ⟨h23, hP23⟩⟩, h12⟩
        refine ⟨(s.2.1, s.2.2, s.1), ?_, rfl⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hP12 : P (t s.2.1) (t s.2.2) :=
          hanti (t s.2.1) (t s.2.1) (t s.2.2) (t s.1) le_rfl (hmono (le_of_lt h23)) hP13
        exact ⟨h12, h23, hP12, hP13, hP23⟩
    rw [h1, Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact card_pairs_lt (N j)
  have heq : (1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) =
      ∑ j ∈ J, ((-1 : ℤ) + (dB j : ℤ) - (Nat.choose (dB j) 2 : ℤ)) := by
    rw [hE, hT]
    simp only [hdB, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one, Nat.cast_sum]
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Finset.sum_nonpos (fun j _ => euler_term_nonpos (dB j))

private lemma part2_hollow :
    ∀ a x y z : ℝ, (2 / 3 : ℝ) < a → a < 1 → x ≤ y → y ≤ z →
      2 * y + z < 2 - a → x + y + z < 2 - a := by
  intro a x y z _ _ hxy _ h
  linarith

private lemma fin4_sum (f : Fin 4 → ℝ) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_four]

private lemma fin4_subset_sum_cases (f : Fin 4 → ℝ) (S : Finset (Fin 4))
    (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    (∑ i ∈ S, f i) = f 0 ∨ (∑ i ∈ S, f i) = f 1 ∨ (∑ i ∈ S, f i) = f 2 ∨ (∑ i ∈ S, f i) = f 3 ∨
    (∑ i ∈ S, f i) = f 0 + f 1 ∨ (∑ i ∈ S, f i) = f 0 + f 2 ∨ (∑ i ∈ S, f i) = f 0 + f 3 ∨
    (∑ i ∈ S, f i) = f 1 + f 2 ∨ (∑ i ∈ S, f i) = f 1 + f 3 ∨ (∑ i ∈ S, f i) = f 2 + f 3 ∨
    (∑ i ∈ S, f i) = f 0 + f 1 + f 2 ∨ (∑ i ∈ S, f i) = f 0 + f 1 + f 3 ∨
    (∑ i ∈ S, f i) = f 0 + f 2 + f 3 ∨ (∑ i ∈ S, f i) = f 1 + f 2 + f 3 := by
  have hsum : (∑ i ∈ S, f i) =
      (if (0 : Fin 4) ∈ S then f 0 else 0) + (if (1 : Fin 4) ∈ S then f 1 else 0) +
      (if (2 : Fin 4) ∈ S then f 2 else 0) + (if (3 : Fin 4) ∈ S then f 3 else 0) := by
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem Finset.univ S f, Fin.sum_univ_four]
    simp only [Finset.univ_inter, add_assoc]
  rw [hsum]
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
  · exfalso
    apply hnu
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · exfalso
    rcases hne with ⟨i, hi⟩
    fin_cases i
    · exact h0 hi
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi

private lemma part3_maximality :
    ∀ a x y : ℝ, (2 / 3 : ℝ) < a → a < 1 →
      2 - 2 * a < x → x ≤ y → x + y < a → 2 - a < 2 * x + y →
      ∃ t : Fin 4 → ℝ,
        (∀ i : Fin 4, 2 - 2 * a < t i ∧ t i < a) ∧
        (∑ i : Fin 4, t i) = 2 ∧
        (∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
          (∑ i ∈ S, t i) < a ∨ 2 - a < (∑ i ∈ S, t i)) ∧
        t 0 < t 1 ∧ t 1 = x ∧ t 2 = y ∧ 2 - a < t 0 + t 1 + t 2 := by
  intro a x y ha1 ha2 hx hxy hxy_a h2xy
  set d : ℝ := (1 / 2 : ℝ) * min (x - (2 - 2 * a)) (2 * x + y - (2 - a))
  have hd_pos : 0 < d := by
    dsimp only [d]
    have h1 : 0 < x - (2 - 2 * a) := by linarith
    have h2 : 0 < 2 * x + y - (2 - a) := by linarith
    have hmin : 0 < min (x - (2 - 2 * a)) (2 * x + y - (2 - a)) := lt_min h1 h2
    linarith
  have hd1 : d < x - (2 - 2 * a) := by
    dsimp only [d]
    have hm : min (x - (2 - 2 * a)) (2 * x + y - (2 - a)) ≤ x - (2 - 2 * a) := min_le_left _ _
    have h1 : 0 < x - (2 - 2 * a) := by linarith
    linarith
  have hd2 : d < 2 * x + y - (2 - a) := by
    dsimp only [d]
    have hm : min (x - (2 - 2 * a)) (2 * x + y - (2 - a)) ≤ 2 * x + y - (2 - a) := min_le_right _ _
    have h2 : 0 < 2 * x + y - (2 - a) := by linarith
    linarith
  refine ⟨![x - d, x, y, 2 - 2 * x - y + d], ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i
    · change 2 - 2 * a < x - d ∧ x - d < a; constructor <;> linarith
    · change 2 - 2 * a < x ∧ x < a; constructor <;> linarith
    · change 2 - 2 * a < y ∧ y < a; constructor <;> linarith
    · change 2 - 2 * a < 2 - 2 * x - y + d ∧ 2 - 2 * x - y + d < a; constructor <;> linarith
  · rw [fin4_sum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro S hne hnu
    have hcases := fin4_subset_sum_cases ![x - d, x, y, 2 - 2 * x - y + d] S hne hnu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcases
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
    · right; linarith
    · right; linarith
    · right; linarith
    · right; linarith
    · right; linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith

private lemma mul_cancel_moebius_sum {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    {P : ℕ → Prop} [DecidablePred P]
    (hinv : ∀ d : ℕ, d ∈ m.divisors → Squarefree d → ¬ p ∣ d → (P d ↔ P (p * d))) :
    (∑ d ∈ m.divisors.filter P, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
  classical
  set S := m.divisors.filter (fun d => P d ∧ Squarefree d)
  have hS : (∑ d ∈ m.divisors.filter P, (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      simp only [S, Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.1⟩
    · intro d hd hnot
      simp only [Finset.mem_filter] at hd
      simp only [S, Finset.mem_filter, not_and] at hnot
      have hns : ¬ Squarefree d := hnot hd.1 hd.2
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
      simp
  rw [hS]
  set S0 := S.filter (fun d => ¬ p ∣ d)
  set S1 := S.filter (fun d => p ∣ d)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro d h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1
    exact h0.2 h1.2
  have hunion : S0 ∪ S1 = S := by
    ext d
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← hunion, Finset.sum_union hdisj]
  have hpair : (∑ d ∈ S1, (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ S0, -(ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / p) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S1, S, Finset.mem_filter] at hd
      rcases hd with ⟨⟨hd_div, hdP, hd_sq⟩, hpd⟩
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hdiv0 : d / p ∈ m.divisors := by
        rw [Nat.mem_divisors] at hd_div ⊢
        refine ⟨dvd_trans ⟨p, by rw [mul_comm]; exact hd_eq.symm⟩ hd_div.1, hd_div.2⟩
      have hsq0 : Squarefree (d / p) := by
        rw [← hd_eq] at hd_sq
        exact hd_sq.of_mul_right
      have hnd0 : ¬ p ∣ d / p := by
        intro h
        have hp2 : p * p ∣ d := by
          rw [← hd_eq]
          exact mul_dvd_mul_left p h
        have hu := Nat.isUnit_iff.mp (hd_sq p hp2)
        have h2 := hp.two_le
        omega
      have hP0 : P (d / p) := (hinv (d / p) hdiv0 hsq0 hnd0).mpr (by rw [hd_eq]; exact hdP)
      simp only [S0, S, Finset.mem_filter]
      exact ⟨⟨hdiv0, hP0, hsq0⟩, hnd0⟩
    · intro d₁ hd₁ d₂ hd₂ hdiv
      simp only [S1, Finset.mem_filter] at hd₁ hd₂
      have h1 : p * (d₁ / p) = d₁ := Nat.mul_div_cancel' hd₁.2
      have h2 : p * (d₂ / p) = d₂ := Nat.mul_div_cancel' hd₂.2
      rw [← h1, ← h2, hdiv]
    · intro d hd
      simp only [S0, S, Finset.mem_filter] at hd
      rcases hd with ⟨⟨hd_div, hdP, hd_sq⟩, hnd⟩
      have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
      have hdiv_pd : p * d ∈ m.divisors := by
        rw [Nat.mem_divisors] at hd_div ⊢
        exact ⟨hcop.mul_dvd_of_dvd_of_dvd hpm hd_div.1, hd_div.2⟩
      have hsq_pd : Squarefree (p * d) :=
        (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hd_sq⟩
      have hP_pd : P (p * d) := (hinv d hd_div hd_sq hnd).mp hdP
      refine ⟨p * d, ?_, Nat.mul_div_right d hp.pos⟩
      simp only [S1, S, Finset.mem_filter]
      exact ⟨⟨hdiv_pd, hP_pd, hsq_pd⟩, dvd_mul_right p d⟩
    · intro d hd
      simp only [S1, S, Finset.mem_filter] at hd
      rcases hd with ⟨⟨_, _, hd_sq⟩, hpd⟩
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hnd : ¬ p ∣ d / p := by
        intro h
        have hp2 : p * p ∣ d := by
          rw [← hd_eq]
          exact mul_dvd_mul_left p h
        have hu := Nat.isUnit_iff.mp (hd_sq p hp2)
        have h2 := hp.two_le
        omega
      have hcop : Nat.Coprime p (d / p) := hp.coprime_iff_not_dvd.mpr hnd
      conv_lhs => rw [← hd_eq]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp]
      simp
  rw [hpair, Finset.sum_neg_distrib]
  ring

private lemma squarefree_eq_prod_primeFactors {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have h1 := Nat.prod_primeFactors_pow_factorization hd0
  have h2 : ∀ p ∈ d.primeFactors, p ^ d.factorization p = p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < d.factorization p := hprime.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
    have hle : d.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2le : 2 ≤ d.factorization p := hgt
      have hp2 : p ^ 2 ∣ d := dvd_trans (pow_dvd_pow p h2le) (Nat.ordProj_dvd d p)
      have hpp : p * p ∣ d := by simpa [sq] using hp2
      have hu := Nat.isUnit_iff.mp (hd p hpp)
      have h2 := hprime.two_le
      omega
    have heq1 : d.factorization p = 1 := by omega
    rw [heq1, pow_one]
  rw [← Finset.prod_congr rfl h2]
  exact h1.symm

private lemma primeFactors_prod_distinct_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).primeFactors = {p, q} := by
  ext x
  rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxdvd, _⟩
    rcases hx.dvd_mul.mp hxdvd with hxp | hxq
    · left; exact (Nat.prime_dvd_prime_iff_eq hx hp).mp hxp
    · right; exact (Nat.prime_dvd_prime_iff_eq hx hq).mp hxq
  · rintro (hx | hx)
    · rw [hx]; exact ⟨hp, dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · rw [hx]; exact ⟨hq, dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩

private lemma primeFactors_prod_distinct_three {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    (p * q * r).primeFactors = {p, q, r} := by
  ext x
  rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxdvd, _⟩
    rcases hx.dvd_mul.mp hxdvd with hxpq | hxr
    · rcases hx.dvd_mul.mp hxpq with hxp | hxq
      · left; exact (Nat.prime_dvd_prime_iff_eq hx hp).mp hxp
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hx hq).mp hxq
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hx hr).mp hxr
  · rintro (hx | hx | hx)
    · rw [hx]; exact ⟨hp, dvd_mul_of_dvd_left (dvd_mul_right p q) r,
        mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
    · rw [hx]; exact ⟨hq, dvd_mul_of_dvd_left (dvd_mul_left q p) r,
        mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
    · rw [hx]; exact ⟨hr, dvd_mul_left r (p * q),
        mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩

private lemma part4_rough_sum_eval {m : ℕ} {A B Z : ℝ}
    (hm0 : m ≠ 0) (hA1 : 1 < A) (hBpos : 0 < B)
    (hrough : ∀ p ∈ m.primeFactors, Z ≤ (p : ℝ))
    (hsmall_tri : ∀ p q r : ℕ, p ∈ m.primeFactors → q ∈ m.primeFactors → r ∈ m.primeFactors →
      p < q → q < r → ((q : ℝ) ^ 2 * (r : ℝ)) < B → ((p * q * r : ℕ) : ℝ) < A)
    (hsmall_pair : ∀ p q : ℕ, p ∈ m.primeFactors → q ∈ m.primeFactors →
      p < q → ((p : ℝ) ^ 2 * (q : ℝ)) < B → ((p * q : ℕ) : ℝ) < A)
    (hpos_k : 1 ≤ (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < A)).card) :
    let roughP : ℕ → Finset ℕ := fun d => d.primeFactors.filter (fun p => Z ≤ (p : ℝ))
    let jD : ℕ → ℕ := fun d => (roughP d).card
    (∑ d ∈ m.divisors.filter (fun d : ℕ =>
        (d : ℝ) < A ∧
        (jD d ≤ 1 ∨
          (jD d = 2 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, p < q ∧ ((p : ℝ) ^ 2 * (q : ℝ)) < B) ∨
          (jD d = 3 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, ∃ r ∈ roughP d,
            p < q ∧ q < r ∧ ((q : ℝ) ^ 2 * (r : ℝ)) < B))),
        (ArithmeticFunction.moebius d : ℝ)) ≤ 0 := by
  classical
  intro roughP jD
  set Ppred : ℕ → Prop := fun d =>
    (d : ℝ) < A ∧
    (jD d ≤ 1 ∨
      (jD d = 2 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, p < q ∧ ((p : ℝ) ^ 2 * (q : ℝ)) < B) ∨
      (jD d = 3 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, ∃ r ∈ roughP d,
        p < q ∧ q < r ∧ ((q : ℝ) ^ 2 * (r : ℝ)) < B))
  set Pset : Finset ℕ := m.primeFactors.filter (fun p => (p : ℝ) < A)
  set k := Pset.card
  set e : Fin k ≃o Pset := Pset.orderIsoOfFin rfl
  set t : Fin k → ℝ := fun i => Real.log ((e i : ℕ) : ℝ)
  set Q : ℝ → ℝ → Prop := fun x y => 2 * x + y < Real.log B
  have he_mem_Pset : ∀ i : Fin k, (e i : ℕ) ∈ Pset := fun i => (e i).2
  have he_mem : ∀ i : Fin k, (e i : ℕ) ∈ m.primeFactors := fun i => (Finset.mem_filter.mp (he_mem_Pset i)).1
  have he_ltA : ∀ i : Fin k, ((e i : ℕ) : ℝ) < A := fun i => (Finset.mem_filter.mp (he_mem_Pset i)).2
  have he_prime : ∀ i : Fin k, ((e i : ℕ)).Prime := fun i => Nat.prime_of_mem_primeFactors (he_mem i)
  have he_pos : ∀ i : Fin k, (0 : ℝ) < ((e i : ℕ) : ℝ) := fun i => by exact_mod_cast (he_prime i).pos
  have ht_mono : Monotone t := by
    intro i j hij
    dsimp only [t]
    exact Real.log_le_log (he_pos i) (by exact_mod_cast (e.monotone hij : (e i : ℕ) ≤ (e j : ℕ)))
  have hQ_anti : ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ → Q x₂ y₂ → Q x₁ y₁ := by
    intro x₁ x₂ y₁ y₂ hx hy h2
    dsimp only [Q] at h2 ⊢
    linarith
  have hQ_iff : ∀ i j : Fin k, Q (t i) (t j) ↔ (((e i : ℕ) : ℝ) ^ 2 * ((e j : ℕ) : ℝ)) < B := by
    intro i j
    dsimp only [Q, t]
    have h1 : 2 * Real.log ((e i : ℕ) : ℝ) + Real.log ((e j : ℕ) : ℝ) =
        Real.log ((((e i : ℕ) : ℝ) ^ 2) * ((e j : ℕ) : ℝ)) := by
      rw [Real.log_mul (pow_ne_zero 2 (ne_of_gt (he_pos i))) (ne_of_gt (he_pos j)),
        Real.log_pow]
      ring
    rw [h1, Real.log_lt_log_iff (mul_pos (pow_pos (he_pos i) 2) (he_pos j)) hBpos]
  have hrough_eq : ∀ d ∈ m.divisors, roughP d = d.primeFactors := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    ext p
    simp only [roughP, Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    exact hrough p (Nat.primeFactors_mono hd.1 hd.2 hp)
  have hS_sq : (∑ d ∈ m.divisors.filter Ppred, (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ m.divisors.filter (fun d => Ppred d ∧ Squarefree d),
        (ArithmeticFunction.moebius d : ℝ) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.1⟩
    · intro d hd hnot
      simp only [Finset.mem_filter] at hd
      simp only [Finset.mem_filter, not_and] at hnot
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hnot hd.1 hd.2)]
      simp
  rw [hS_sq]
  set S := m.divisors.filter (fun d => Ppred d ∧ Squarefree d)
  set S0 := S.filter (fun d => d.primeFactors.card = 0)
  set S1 := S.filter (fun d => d.primeFactors.card = 1)
  set S2 := S.filter (fun d => d.primeFactors.card = 2)
  set S3 := S.filter (fun d => d.primeFactors.card = 3)
  have hS_part : S = S0 ∪ S1 ∪ S2 ∪ S3 := by
    ext d
    simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      have hdiv : d ∈ m.divisors := (Finset.mem_filter.mp hd).1
      have hP : Ppred d := (Finset.mem_filter.mp hd).2.1
      have hjeq : jD d = d.primeFactors.card := by
        dsimp only [jD]
        rw [hrough_eq d hdiv]
      rcases hP.2 with h01 | ⟨h2, _⟩ | ⟨h3, _⟩
      · rw [hjeq] at h01
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with h0 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨hd, h0⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hd, h1⟩))
      · rw [hjeq] at h2
        exact Or.inl (Or.inr ⟨hd, h2⟩)
      · rw [hjeq] at h3
        exact Or.inr ⟨hd, h3⟩
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hS_sum : (∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)) =
      (S0.card : ℝ) - (S1.card : ℝ) + (S2.card : ℝ) - (S3.card : ℝ) := by
    have hsum_card : ∀ (c : ℕ) (U : Finset ℕ),
        (∀ d ∈ U, Squarefree d ∧ d.primeFactors.card = c) →
        (∑ d ∈ U, (ArithmeticFunction.moebius d : ℝ)) = ((-1 : ℝ) ^ c) * (U.card : ℝ) := by
      intro c U hU
      have hterm : ∀ d ∈ U, (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ c := by
        intro d hd
        rcases hU d hd with ⟨hsq, hcard⟩
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        have hcf : d.primeFactors.card = ArithmeticFunction.cardFactors d := by
          rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
          exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq
        rw [← hcf, hcard]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro d h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro d h01 h2
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
    have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro d h012 h3
      simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h012 h3; omega
    rw [hS_part, Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
    rw [hsum_card 0 S0 (fun d hd => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2, (Finset.mem_filter.mp hd).2⟩)]
    rw [hsum_card 1 S1 (fun d hd => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2, (Finset.mem_filter.mp hd).2⟩)]
    rw [hsum_card 2 S2 (fun d hd => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2, (Finset.mem_filter.mp hd).2⟩)]
    rw [hsum_card 3 S3 (fun d hd => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2, (Finset.mem_filter.mp hd).2⟩)]
    ring
  rw [hS_sum]
  set E : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 < p.2 ∧ Q (t p.1) (t p.2))
  set T : Finset (Fin k × Fin k × Fin k) :=
    Finset.univ.filter (fun tr =>
      tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
      Q (t tr.1) (t tr.2.1) ∧ Q (t tr.1) (t tr.2.2) ∧ Q (t tr.2.1) (t tr.2.2))
  have hS0 : S0.card = 1 := by
    have hS0_eq : S0 = {1} := by
      ext d
      simp only [S0, S, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, _, hsq⟩, hcard⟩
        have hprod := squarefree_eq_prod_primeFactors hsq
        rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty] at hprod
        exact hprod.symm
      · rintro rfl
        refine ⟨⟨Nat.one_mem_divisors.mpr hm0, ⟨by simpa using hA1, Or.inl ?_⟩, squarefree_one⟩, by simp⟩
        dsimp only [jD, roughP]
        simp
    rw [hS0_eq, Finset.card_singleton]
  have hS1 : S1.card = k := by
    have hS1_eq : S1 = Pset := by
      ext d
      simp only [S1, S, Pset, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hdiv, hP, hsq⟩, hcard⟩
        rcases Finset.card_eq_one.mp hcard with ⟨p, hp⟩
        have hprod := squarefree_eq_prod_primeFactors hsq
        rw [hp, Finset.prod_singleton] at hprod
        subst hprod
        have hp_mem : p ∈ p.primeFactors := by rw [hp]; simp
        exact ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hdiv).1 hm0 hp_mem, hP.1⟩
      · rintro ⟨hd, hdA⟩
        have hp : d.Prime := Nat.prime_of_mem_primeFactors hd
        have hdiv : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hd, hm0⟩
        have hpf : d.primeFactors = {d} := hp.primeFactors
        refine ⟨⟨hdiv, ⟨hdA, Or.inl ?_⟩, hp.squarefree⟩, by rw [hpf, Finset.card_singleton]⟩
        dsimp only [jD]
        rw [hrough_eq d hdiv, hpf, Finset.card_singleton]
    rw [hS1_eq]
  have hS2 : E.card = S2.card := by
    refine Finset.card_bij (fun p _ => (e p.1 : ℕ) * (e p.2 : ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : (e p.1 : ℕ).Prime := he_prime p.1
      have hp2 : (e p.2 : ℕ).Prime := he_prime p.2
      have hlt : (e p.1 : ℕ) < (e p.2 : ℕ) := e.strictMono hp.1
      have hQ : ((e p.1 : ℕ) : ℝ) ^ 2 * ((e p.2 : ℕ) : ℝ) < B := (hQ_iff p.1 p.2).mp hp.2
      have hcop : Nat.Coprime (e p.1 : ℕ) (e p.2 : ℕ) :=
        (Nat.coprime_primes hp1 hp2).mpr (ne_of_lt hlt)
      have hdiv : (e p.1 : ℕ) * (e p.2 : ℕ) ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors (he_mem p.1))
          (Nat.dvd_of_mem_primeFactors (he_mem p.2)), hm0⟩
      have hpf : ((e p.1 : ℕ) * (e p.2 : ℕ)).primeFactors = {(e p.1 : ℕ), (e p.2 : ℕ)} :=
        primeFactors_prod_distinct_two hp1 hp2 hlt
      have hcard2 : ((e p.1 : ℕ) * (e p.2 : ℕ)).primeFactors.card = 2 := by
        rw [hpf, Finset.card_pair (ne_of_lt hlt)]
      have hsq : Squarefree ((e p.1 : ℕ) * (e p.2 : ℕ)) :=
        (Nat.squarefree_mul hcop).mpr ⟨hp1.squarefree, hp2.squarefree⟩
      have hj2 : jD ((e p.1 : ℕ) * (e p.2 : ℕ)) = 2 := by
        dsimp only [jD]
        rw [hrough_eq _ hdiv, hcard2]
      simp only [S2, S, Finset.mem_filter]
      refine ⟨⟨hdiv, ⟨hsmall_pair _ _ (he_mem p.1) (he_mem p.2) hlt hQ, Or.inr (Or.inl ?_)⟩, hsq⟩, hcard2⟩
      refine ⟨hj2, (e p.1 : ℕ), ?_, (e p.2 : ℕ), ?_, hlt, hQ⟩
      · rw [hrough_eq _ hdiv, hpf]; simp
      · rw [hrough_eq _ hdiv, hpf]; simp
    · intro p hp q hq heq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hpf_p := primeFactors_prod_distinct_two (he_prime p.1) (he_prime p.2) (e.strictMono hp.1)
      have hpf_q := primeFactors_prod_distinct_two (he_prime q.1) (he_prime q.2) (e.strictMono hq.1)
      have hset : ({(e p.1 : ℕ), (e p.2 : ℕ)} : Finset ℕ) = {(e q.1 : ℕ), (e q.2 : ℕ)} := by
        rw [← hpf_p, ← hpf_q, heq]
      have h1 : (e p.1 : ℕ) ∈ ({(e q.1 : ℕ), (e q.2 : ℕ)} : Finset ℕ) := by rw [← hset]; simp
      have h2 : (e p.2 : ℕ) ∈ ({(e q.1 : ℕ), (e q.2 : ℕ)} : Finset ℕ) := by rw [← hset]; simp
      have h3 : (e q.1 : ℕ) ∈ ({(e p.1 : ℕ), (e p.2 : ℕ)} : Finset ℕ) := by rw [hset]; simp
      have h4 : (e q.2 : ℕ) ∈ ({(e p.1 : ℕ), (e p.2 : ℕ)} : Finset ℕ) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      have hp12 : (e p.1 : ℕ) < (e p.2 : ℕ) := e.strictMono hp.1
      have hq12 : (e q.1 : ℕ) < (e q.2 : ℕ) := e.strictMono hq.1
      have he1 : (e p.1 : ℕ) = (e q.1 : ℕ) := by omega
      have he2 : (e p.2 : ℕ) = (e q.2 : ℕ) := by omega
      exact Prod.ext (e.injective (Subtype.ext he1)) (e.injective (Subtype.ext he2))
    · intro d hd
      simp only [S2, S, Finset.mem_filter] at hd
      rcases hd with ⟨⟨hdiv, ⟨hdA, hcond⟩, hsq⟩, hcard2⟩
      have hjeq : jD d = 2 := by
        dsimp only [jD]
        rw [hrough_eq d hdiv, hcard2]
      rcases hcond with h01 | ⟨_, p, hp, q, hq, hpq, hB⟩ | ⟨h3, _⟩
      · omega
      · rw [hrough_eq d hdiv] at hp hq
        have hsub : ({p, q} : Finset ℕ) ⊆ d.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpf_eq : d.primeFactors = {p, q} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair (ne_of_lt hpq)])).symm
        have hd_eq : p * q = d := by
          have hprod := squarefree_eq_prod_primeFactors hsq
          rw [hpf_eq, Finset.prod_pair (ne_of_lt hpq)] at hprod
          exact hprod
        have hp_le_d : (p : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
        have hq_le_d : (q : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hq)
        have hpm : p ∈ Pset := Finset.mem_filter.mpr
          ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hdiv).1 hm0 hp, lt_of_le_of_lt hp_le_d hdA⟩
        have hqm : q ∈ Pset := Finset.mem_filter.mpr
          ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hdiv).1 hm0 hq, lt_of_le_of_lt hq_le_d hdA⟩
        set i := e.symm ⟨p, hpm⟩
        set j := e.symm ⟨q, hqm⟩
        have hei : (e i : ℕ) = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hpm⟩)
        have hej : (e j : ℕ) = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hqm⟩)
        have hij : i < j := by
          rw [← e.lt_iff_lt]
          exact show (e i : ℕ) < (e j : ℕ) by rw [hei, hej]; exact hpq
        refine ⟨(i, j), ?_, by rw [hei, hej, hd_eq]⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hij, (hQ_iff i j).mpr (by rw [hei, hej]; exact hB)⟩
      · omega
  have hS3 : T.card = S3.card := by
    refine Finset.card_bij (fun tr _ => (e tr.1 : ℕ) * (e tr.2.1 : ℕ) * (e tr.2.2 : ℕ)) ?_ ?_ ?_
    · intro tr htr
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htr
      rcases htr with ⟨h12, h23, _, _, hQ23⟩
      have hp1 : (e tr.1 : ℕ).Prime := he_prime tr.1
      have hp2 : (e tr.2.1 : ℕ).Prime := he_prime tr.2.1
      have hp3 : (e tr.2.2 : ℕ).Prime := he_prime tr.2.2
      have hlt12 : (e tr.1 : ℕ) < (e tr.2.1 : ℕ) := e.strictMono h12
      have hlt23 : (e tr.2.1 : ℕ) < (e tr.2.2 : ℕ) := e.strictMono h23
      have hlt13 : (e tr.1 : ℕ) < (e tr.2.2 : ℕ) := lt_trans hlt12 hlt23
      have hB23 : ((e tr.2.1 : ℕ) : ℝ) ^ 2 * ((e tr.2.2 : ℕ) : ℝ) < B := (hQ_iff tr.2.1 tr.2.2).mp hQ23
      have hcop12 : Nat.Coprime (e tr.1 : ℕ) (e tr.2.1 : ℕ) :=
        (Nat.coprime_primes hp1 hp2).mpr (ne_of_lt hlt12)
      have hcop13 : Nat.Coprime (e tr.1 : ℕ) (e tr.2.2 : ℕ) :=
        (Nat.coprime_primes hp1 hp3).mpr (ne_of_lt hlt13)
      have hcop23 : Nat.Coprime (e tr.2.1 : ℕ) (e tr.2.2 : ℕ) :=
        (Nat.coprime_primes hp2 hp3).mpr (ne_of_lt hlt23)
      have hcop12_3 : Nat.Coprime ((e tr.1 : ℕ) * (e tr.2.1 : ℕ)) (e tr.2.2 : ℕ) :=
        hcop13.mul_left hcop23
      have hdvd12 : (e tr.1 : ℕ) * (e tr.2.1 : ℕ) ∣ m :=
        hcop12.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors (he_mem tr.1))
          (Nat.dvd_of_mem_primeFactors (he_mem tr.2.1))
      have hdiv : (e tr.1 : ℕ) * (e tr.2.1 : ℕ) * (e tr.2.2 : ℕ) ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨hcop12_3.mul_dvd_of_dvd_of_dvd hdvd12
          (Nat.dvd_of_mem_primeFactors (he_mem tr.2.2)), hm0⟩
      have hpf : ((e tr.1 : ℕ) * (e tr.2.1 : ℕ) * (e tr.2.2 : ℕ)).primeFactors =
          {(e tr.1 : ℕ), (e tr.2.1 : ℕ), (e tr.2.2 : ℕ)} :=
        primeFactors_prod_distinct_three hp1 hp2 hp3 hlt12 hlt23
      have hcard3 : ((e tr.1 : ℕ) * (e tr.2.1 : ℕ) * (e tr.2.2 : ℕ)).primeFactors.card = 3 := by
        rw [hpf, Finset.card_insert_of_notMem (by simp [ne_of_lt hlt12, ne_of_lt hlt13]),
          Finset.card_pair (ne_of_lt hlt23)]
      have hsq : Squarefree ((e tr.1 : ℕ) * (e tr.2.1 : ℕ) * (e tr.2.2 : ℕ)) :=
        (Nat.squarefree_mul hcop12_3).mpr ⟨(Nat.squarefree_mul hcop12).mpr ⟨hp1.squarefree, hp2.squarefree⟩, hp3.squarefree⟩
      have hj3 : jD ((e tr.1 : ℕ) * (e tr.2.1 : ℕ) * (e tr.2.2 : ℕ)) = 3 := by
        dsimp only [jD]
        rw [hrough_eq _ hdiv, hcard3]
      simp only [S3, S, Finset.mem_filter]
      refine ⟨⟨hdiv, ⟨hsmall_tri _ _ _ (he_mem tr.1) (he_mem tr.2.1) (he_mem tr.2.2) hlt12 hlt23 hB23,
        Or.inr (Or.inr ?_)⟩, hsq⟩, hcard3⟩
      refine ⟨hj3, (e tr.1 : ℕ), ?_, (e tr.2.1 : ℕ), ?_, (e tr.2.2 : ℕ), ?_, hlt12, hlt23, hB23⟩
      · rw [hrough_eq _ hdiv, hpf]; simp
      · rw [hrough_eq _ hdiv, hpf]; simp
      · rw [hrough_eq _ hdiv, hpf]; simp
    · intro t1 ht1 t2 ht2 heq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      have hlt1a : (e t1.1 : ℕ) < (e t1.2.1 : ℕ) := e.strictMono ht1.1
      have hlt1b : (e t1.2.1 : ℕ) < (e t1.2.2 : ℕ) := e.strictMono ht1.2.1
      have hlt2a : (e t2.1 : ℕ) < (e t2.2.1 : ℕ) := e.strictMono ht2.1
      have hlt2b : (e t2.2.1 : ℕ) < (e t2.2.2 : ℕ) := e.strictMono ht2.2.1
      have hpf1 := primeFactors_prod_distinct_three (he_prime t1.1) (he_prime t1.2.1) (he_prime t1.2.2) hlt1a hlt1b
      have hpf2 := primeFactors_prod_distinct_three (he_prime t2.1) (he_prime t2.2.1) (he_prime t2.2.2) hlt2a hlt2b
      have hset : ({(e t1.1 : ℕ), (e t1.2.1 : ℕ), (e t1.2.2 : ℕ)} : Finset ℕ) =
          {(e t2.1 : ℕ), (e t2.2.1 : ℕ), (e t2.2.2 : ℕ)} := by
        rw [← hpf1, ← hpf2, heq]
      have ha1 : (e t1.1 : ℕ) ∈ ({(e t2.1 : ℕ), (e t2.2.1 : ℕ), (e t2.2.2 : ℕ)} : Finset ℕ) := by rw [← hset]; simp
      have ha2 : (e t1.2.1 : ℕ) ∈ ({(e t2.1 : ℕ), (e t2.2.1 : ℕ), (e t2.2.2 : ℕ)} : Finset ℕ) := by rw [← hset]; simp
      have ha3 : (e t1.2.2 : ℕ) ∈ ({(e t2.1 : ℕ), (e t2.2.1 : ℕ), (e t2.2.2 : ℕ)} : Finset ℕ) := by rw [← hset]; simp
      have hb1 : (e t2.1 : ℕ) ∈ ({(e t1.1 : ℕ), (e t1.2.1 : ℕ), (e t1.2.2 : ℕ)} : Finset ℕ) := by rw [hset]; simp
      have hb2 : (e t2.2.1 : ℕ) ∈ ({(e t1.1 : ℕ), (e t1.2.1 : ℕ), (e t1.2.2 : ℕ)} : Finset ℕ) := by rw [hset]; simp
      have hb3 : (e t2.2.2 : ℕ) ∈ ({(e t1.1 : ℕ), (e t1.2.1 : ℕ), (e t1.2.2 : ℕ)} : Finset ℕ) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 ha3 hb1 hb2 hb3
      have he1 : (e t1.1 : ℕ) = (e t2.1 : ℕ) := by omega
      have he2 : (e t1.2.1 : ℕ) = (e t2.2.1 : ℕ) := by omega
      have he3 : (e t1.2.2 : ℕ) = (e t2.2.2 : ℕ) := by omega
      exact Prod.ext (e.injective (Subtype.ext he1))
        (Prod.ext (e.injective (Subtype.ext he2)) (e.injective (Subtype.ext he3)))
    · intro d hd
      simp only [S3, S, Finset.mem_filter] at hd
      rcases hd with ⟨⟨hdiv, ⟨hdA, hcond⟩, hsq⟩, hcard3⟩
      have hjeq : jD d = 3 := by
        dsimp only [jD]
        rw [hrough_eq d hdiv, hcard3]
      rcases hcond with h01 | ⟨h2, _⟩ | ⟨_, p, hp, q, hq, r, hr, hpq, hqr, hB⟩
      · omega
      · omega
      · rw [hrough_eq d hdiv] at hp hq hr
        have hsub : ({p, q, r} : Finset ℕ) ⊆ d.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard_pqr : ({p, q, r} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hpq, ne_of_lt (lt_trans hpq hqr)]),
            Finset.card_pair (ne_of_lt hqr)]
        have hpf_eq : d.primeFactors = {p, q, r} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hcard_pqr])).symm
        have hd_eq : p * q * r = d := by
          have hprod := squarefree_eq_prod_primeFactors hsq
          rw [hpf_eq, Finset.prod_insert (by simp [ne_of_lt hpq, ne_of_lt (lt_trans hpq hqr)]),
            Finset.prod_pair (ne_of_lt hqr), ← mul_assoc] at hprod
          exact hprod
        have hp_le_d : (p : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
        have hq_le_d : (q : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hq)
        have hr_le_d : (r : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hr)
        have hpm : p ∈ Pset := Finset.mem_filter.mpr
          ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hdiv).1 hm0 hp, lt_of_le_of_lt hp_le_d hdA⟩
        have hqm : q ∈ Pset := Finset.mem_filter.mpr
          ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hdiv).1 hm0 hq, lt_of_le_of_lt hq_le_d hdA⟩
        have hrm : r ∈ Pset := Finset.mem_filter.mpr
          ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hdiv).1 hm0 hr, lt_of_le_of_lt hr_le_d hdA⟩
        set i := e.symm ⟨p, hpm⟩
        set j := e.symm ⟨q, hqm⟩
        set l := e.symm ⟨r, hrm⟩
        have hei : (e i : ℕ) = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hpm⟩)
        have hej : (e j : ℕ) = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hqm⟩)
        have hel : (e l : ℕ) = r := congrArg Subtype.val (e.apply_symm_apply ⟨r, hrm⟩)
        have hij : i < j := by
          rw [← e.lt_iff_lt]
          exact show (e i : ℕ) < (e j : ℕ) by rw [hei, hej]; exact hpq
        have hjl : j < l := by
          rw [← e.lt_iff_lt]
          exact show (e j : ℕ) < (e l : ℕ) by rw [hej, hel]; exact hqr
        have hQjl : Q (t j) (t l) := (hQ_iff j l).mpr (by rw [hej, hel]; exact hB)
        have hQil : Q (t i) (t l) := hQ_anti (t i) (t j) (t l) (t l) (ht_mono (le_of_lt hij)) le_rfl hQjl
        have hQij : Q (t i) (t j) := hQ_anti (t i) (t j) (t j) (t l) (ht_mono (le_of_lt hij)) (ht_mono (le_of_lt hjl)) hQjl
        refine ⟨(i, j, l), ?_, by rw [hei, hej, hel, hd_eq]⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hij, hjl, hQij, hQil, hQjl⟩
  have heuler := (part1_euler k t Q hpos_k ht_mono hQ_anti).2
  rw [hS0, hS1, ← hS2, ← hS3]
  have heuler_r : ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast heuler
  push_cast at heuler_r ⊢
  linarith

private lemma part4_universal_dominance : (by
  classical
  exact
    ∀ (X a : ℝ) (m : ℕ),
      1 ≤ X → (2 / 3 : ℝ) < a → a < 1 → X ≤ (m : ℝ) →
      let A : ℝ := X ^ (a / 2)
      let Z : ℝ := X ^ (1 - a)
      let B : ℝ := X ^ ((2 - a) / 2)
      let roughP : ℕ → Finset ℕ := fun d => d.primeFactors.filter (fun p => Z ≤ (p : ℝ))
      let jD : ℕ → ℕ := fun d => (roughP d).card
      let h21 : ℝ :=
        ∑ d ∈ m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, p < q ∧ ((p : ℝ) ^ 2 * (q : ℝ)) < B) ∨
            (jD d = 3 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, ∃ r ∈ roughP d,
              p < q ∧ q < r ∧ ((q : ℝ) ^ 2 * (r : ℝ)) < B))),
          (ArithmeticFunction.moebius d : ℝ)
      let g21 : ℝ :=
        if (∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)) then h21 else 0
      h21 - g21 ≤ if m.Prime then (1 : ℝ) else 0) := by
  classical
  intro X a m hX1 ha1 ha2 hXm A Z B roughP jD h21 g21
  by_cases hfac : ∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)
  · have hg : g21 = h21 := by dsimp only [g21]; split_ifs; rfl
    rw [hg, sub_self]
    split_ifs <;> norm_num
  · have hg : g21 = 0 := by dsimp only [g21]; split_ifs; rfl
    rw [hg, sub_zero]
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := le_trans hX1 hXm
      exact_mod_cast this
    have hm0 : m ≠ 0 := by omega
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
    rcases eq_or_lt_of_le hX1 with rfl | hXgt1
    · have hAeq : A = 1 := by dsimp only [A]; exact Real.one_rpow _
      have hempty : m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, p < q ∧ ((p : ℝ) ^ 2 * (q : ℝ)) < B) ∨
            (jD d = 3 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, ∃ r ∈ roughP d,
              p < q ∧ q < r ∧ ((q : ℝ) ^ 2 * (r : ℝ)) < B))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 (Nat.mem_divisors.mp hd.1).1)
        have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith [hd.2.1]
      have hh0 : h21 = 0 := by dsimp only [h21]; rw [hempty, Finset.sum_empty]
      rw [hh0]
      split_ifs <;> norm_num
    · have hA1 : 1 < A := by
        dsimp only [A]
        exact Real.one_lt_rpow hXgt1 (by linarith)
      have hApos : 0 < A := lt_trans zero_lt_one hA1
      have hBpos : 0 < B := by dsimp only [B]; exact Real.rpow_pos_of_pos hXpos _
      have hAZ : A * Z = B := by
        dsimp only [A, Z, B]
        rw [← Real.rpow_add hXpos]
        congr 1
        ring
      have hAB : A * B = X := by
        dsimp only [A, B]
        rw [← Real.rpow_add hXpos]
        have : a / 2 + (2 - a) / 2 = 1 := by ring
        rw [this, Real.rpow_one]
      have h_unfac : ∀ d : ℕ, d ∣ m → (d : ℝ) < B → (d : ℝ) < A := by
        intro d hd hltB
        by_contra hge
        push Not at hge
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hd
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd
        have hvA : A ≤ ((m / d : ℕ) : ℝ) := by
          have h1 : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmul
          have h2 : (d : ℝ) * A ≤ A * B := by
            rw [mul_comm (d : ℝ) A]
            exact mul_le_mul_of_nonneg_left (le_of_lt hltB) (le_of_lt hApos)
          have h3 : (d : ℝ) * A ≤ (d : ℝ) * ((m / d : ℕ) : ℝ) := by linarith
          exact le_of_mul_le_mul_left h3 hdpos
        exact hfac ⟨d, m / d, hmul, hge, hvA⟩
      by_cases hmp : m.Prime
      · simp only [hmp, ↓reduceIte]
        set S := m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, p < q ∧ ((p : ℝ) ^ 2 * (q : ℝ)) < B) ∨
            (jD d = 3 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, ∃ r ∈ roughP d,
              p < q ∧ q < r ∧ ((q : ℝ) ^ 2 * (r : ℝ)) < B)))
        have hsub : S ⊆ {1, m} := by
          intro d hd
          have hdiv := (Finset.mem_filter.mp hd).1
          rw [hmp.divisors] at hdiv
          exact hdiv
        have hne1m : (1 : ℕ) ≠ m := ne_of_lt hmp.one_lt
        have hsum_le : (∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)) ≤ 1 := by
          by_cases h1 : 1 ∈ S <;> by_cases hmS : m ∈ S
          · have hSeq : S = {1, m} := by
              ext d; constructor
              · exact fun hd => hsub hd
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl) <;> assumption
            rw [hSeq, Finset.sum_pair hne1m, ArithmeticFunction.moebius_apply_one,
              ArithmeticFunction.moebius_apply_prime hmp]
            norm_num
          · have hSeq : S = {1} := by
              ext d; simp only [Finset.mem_singleton]; constructor
              · intro hd
                have := hsub hd
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · rfl
                · exact absurd hd hmS
              · rintro rfl; exact h1
            rw [hSeq, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
            norm_num
          · have hSeq : S = {m} := by
              ext d; simp only [Finset.mem_singleton]; constructor
              · intro hd
                have := hsub hd
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact absurd hd h1
                · rfl
              · rintro rfl; exact hmS
            rw [hSeq, Finset.sum_singleton, ArithmeticFunction.moebius_apply_prime hmp]
            norm_num
          · have hSeq : S = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro d hd
              have := hsub hd
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact h1 hd
              · exact hmS hd
            rw [hSeq, Finset.sum_empty]
            norm_num
        exact hsum_le
      · simp only [hmp, ↓reduceIte]
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm1eq : m = 1 := by omega
          subst hm1eq
          push_cast at hXm
          linarith
        by_cases hsmooth : ∃ p ∈ m.primeFactors, (p : ℝ) < Z
        · rcases hsmooth with ⟨p, hpm, hpZ⟩
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
          have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
          have hzero : h21 = 0 := by
            dsimp only [h21]
            refine mul_cancel_moebius_sum hp hpdvd ?_
            intro d hd hsq hnd
            have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
            have hrough_inv : roughP (p * d) = roughP d := by
              ext q
              simp only [roughP, Finset.mem_filter, Nat.mem_primeFactors]
              constructor
              · rintro ⟨⟨hq, hqpd, hpd0⟩, hqZ⟩
                rcases hq.dvd_mul.mp hqpd with hqp | hqd
                · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
                  subst hqeq
                  linarith
                · exact ⟨⟨hq, hqd, hsq.ne_zero⟩, hqZ⟩
              · rintro ⟨⟨hq, hqd, _⟩, hqZ⟩
                exact ⟨⟨hq, dvd_mul_of_dvd_right hqd p, mul_ne_zero hp.ne_zero hsq.ne_zero⟩, hqZ⟩
            have hj_inv : jD (p * d) = jD d := by dsimp only [jD]; rw [hrough_inv]
            have hA_iff : (d : ℝ) < A ↔ ((p * d : ℕ) : ℝ) < A := by
              constructor
              · intro hdA
                have hpd_dvd : p * d ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpdvd (Nat.mem_divisors.mp hd).1
                have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
                have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
                have hpd_ltB : ((p * d : ℕ) : ℝ) < B := by
                  push_cast
                  have h1 : (p : ℝ) * (d : ℝ) < Z * A := by
                    have hZpos : 0 < Z := lt_trans hp_pos hpZ
                    calc (p : ℝ) * (d : ℝ) ≤ (p : ℝ) * A := by nlinarith
                      _ < Z * A := by nlinarith
                  linarith [hAZ]
                exact h_unfac (p * d) hpd_dvd hpd_ltB
              · intro hpdA
                have hle : (d : ℝ) ≤ ((p * d : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_mul_of_pos_left d hp.pos
                exact lt_of_le_of_lt hle hpdA
            rw [hrough_inv, hj_inv, hA_iff]
          linarith
        · push Not at hsmooth
          have hpos_k : 1 ≤ (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < A)).card := by
            rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
            obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
            by_cases hqA : (q : ℝ) < A
            · exact ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hm0⟩, hqA⟩⟩
            · push Not at hqA
              have hmq_ne1 : m / q ≠ 1 := by
                intro h1
                have hmq : m = q := by
                  have := Nat.mul_div_cancel' hq_dvd
                  rw [h1, mul_one] at this
                  exact this.symm
                rw [hmq] at hmp
                exact hmp hq_prime
              obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hmq_ne1
              have hmq_ltA : ((m / q : ℕ) : ℝ) < A := by
                by_contra hge
                push Not at hge
                exact hfac ⟨q, m / q, Nat.mul_div_cancel' hq_dvd, hqA, hge⟩
              have hmq_pos : 0 < m / q :=
                Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hq_dvd) hq_prime.pos
              have hr_le : (r : ℝ) ≤ ((m / q : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_of_dvd hmq_pos hr_dvd
              have hr_dvd_m : r ∣ m := dvd_trans hr_dvd (Nat.div_dvd_of_dvd hq_dvd)
              exact ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, hm0⟩,
                lt_of_le_of_lt hr_le hmq_ltA⟩⟩
          have hsmall_pair : ∀ p q : ℕ, p ∈ m.primeFactors → q ∈ m.primeFactors →
              p < q → ((p : ℝ) ^ 2 * (q : ℝ)) < B → ((p * q : ℕ) : ℝ) < A := by
            intro p q hpm hqm hpq hB
            have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
            have hq : q.Prime := Nat.prime_of_mem_primeFactors hqm
            have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
            have hdvd : p * q ∣ m :=
              hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hqm)
            have hle : ((p * q : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 * (q : ℝ) := by
              have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
              have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
              have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
              calc ((p * q : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) := by push_cast; rfl
                _ ≤ ((p : ℝ) * (p : ℝ)) * (q : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp0 hp1) hq0
                _ = (p : ℝ) ^ 2 * (q : ℝ) := by ring
            exact h_unfac (p * q) hdvd (lt_of_le_of_lt hle hB)
          have hsmall_tri : ∀ p q r : ℕ, p ∈ m.primeFactors → q ∈ m.primeFactors → r ∈ m.primeFactors →
              p < q → q < r → ((q : ℝ) ^ 2 * (r : ℝ)) < B → ((p * q * r : ℕ) : ℝ) < A := by
            intro p q r hpm hqm hrm hpq hqr hB
            have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
            have hq : q.Prime := Nat.prime_of_mem_primeFactors hqm
            have hr : r.Prime := Nat.prime_of_mem_primeFactors hrm
            have hcop12 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
            have hcop13 : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr (ne_of_lt (lt_trans hpq hqr))
            have hcop23 : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (ne_of_lt hqr)
            have hdvd : p * q * r ∣ m :=
              (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd
                (hcop12.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hqm))
                (Nat.dvd_of_mem_primeFactors hrm)
            have hle : ((p * q * r : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (r : ℝ) := by
              have hpq_r : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hpq
              have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
              have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
              calc ((p * q * r : ℕ) : ℝ) = ((p : ℝ) * (q : ℝ)) * (r : ℝ) := by push_cast; rfl
                _ ≤ ((q : ℝ) * (q : ℝ)) * (r : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpq_r hq0) hr0
                _ = (q : ℝ) ^ 2 * (r : ℝ) := by ring
            exact h_unfac (p * q * r) hdvd (lt_of_le_of_lt hle hB)
          exact part4_rough_sum_eval hm0 hA1 hBpos hsmooth hsmall_tri hsmall_pair hpos_k

private lemma part5_r4_loss : (by
  classical
  exact
    ∀ (a : ℝ) (t : Fin 4 → ℝ),
      (2 / 3 : ℝ) < a → a < 1 → Monotone t →
      (∀ i : Fin 4, 2 - 2 * a ≤ t i ∧ t i < a) → (∑ i : Fin 4, t i) = 2 →
      (∀ i j : Fin 4, i ≠ j → t i + t j < a ∨ 2 - a < t i + t j) →
      let E21 : Finset (Fin 4 × Fin 4) :=
        Finset.univ.filter (fun p => p.1 < p.2 ∧ 2 * t p.1 + t p.2 < 2 - a)
      let T21 : Finset (Fin 4 × Fin 4 × Fin 4) :=
        Finset.univ.filter (fun tr =>
          tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
          2 * t tr.1 + t tr.2.1 < 2 - a ∧ 2 * t tr.1 + t tr.2.2 < 2 - a ∧
          2 * t tr.2.1 + t tr.2.2 < 2 - a)
      (∀ i j : Fin 4, (1 : ℕ) ≤ i.val → i < j → 2 - a ≤ 2 * t i + t j) ∧
      T21.card = 0 ∧
      -((1 : ℤ) - 4 + (E21.card : ℤ) - (T21.card : ℤ)) =
        (3 : ℤ) - ((Finset.univ.filter (fun j : Fin 4 => (0 : ℕ) < j.val ∧ 2 * t 0 + t j < 2 - a)).card : ℤ)) := by
  classical
  intro a t ha1 ha2 hmono hbnd hsum hpair E21 T21
  have hsum4 : t 0 + t 1 + t 2 + t 3 = 2 := by
    rw [← fin4_sum]
    exact hsum
  have h01 : t 0 ≤ t 1 := hmono (by decide)
  have h12 : t 1 ≤ t 2 := hmono (by decide)
  have h23 : t 2 ≤ t 3 := hmono (by decide)
  have hb3 : t 3 < a := (hbnd 3).2
  have h12_ge : 2 - a ≤ 2 * t 1 + t 2 := by
    by_contra hlt
    push Not at hlt
    have h012 : t 0 + t 1 + t 2 < 2 - a := by linarith
    have ht3_gt : a < t 3 := by linarith
    linarith
  have hno_non0 : ∀ i j : Fin 4, (1 : ℕ) ≤ i.val → i < j → 2 - a ≤ 2 * t i + t j := by
    intro i j hi hij
    have hi1 : (1 : Fin 4) ≤ i := hi
    have hj2 : (2 : Fin 4) ≤ j := by
      have : (1 : ℕ) ≤ i.val := hi
      have : i.val < j.val := hij
      change (2 : ℕ) ≤ j.val
      omega
    have hti : t 1 ≤ t i := hmono hi1
    have htj : t 2 ≤ t j := hmono hj2
    linarith
  have hT0 : T21.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro tr htr
    simp only [T21, Finset.mem_filter, Finset.mem_univ, true_and] at htr
    rcases htr with ⟨h1, h2, _, _, h23_lt⟩
    have hi1 : (1 : ℕ) ≤ tr.2.1.val := by
      have : tr.1.val < tr.2.1.val := h1
      omega
    have hge := hno_non0 tr.2.1 tr.2.2 hi1 h2
    linarith
  have hEeq : E21.card =
      (Finset.univ.filter (fun j : Fin 4 => (0 : ℕ) < j.val ∧ 2 * t 0 + t j < 2 - a)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : p.1 = 0 := by
        by_contra hne
        have hpos : (1 : ℕ) ≤ p.1.val := by
          have : p.1.val ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        have hge := hno_non0 p.1 p.2 hpos hp.1
        linarith
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : (0 : ℕ) < p.2.val := by
        have : p.1.val < p.2.val := hp.1
        omega
      rw [hp1] at hp
      exact ⟨hlt, hp.2⟩
    · intro p hp q hq heq
      simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hp1 : p.1 = 0 := by
        by_contra hne
        have hpos : (1 : ℕ) ≤ p.1.val := by
          have : p.1.val ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        linarith [hno_non0 p.1 p.2 hpos hp.1]
      have hq1 : q.1 = 0 := by
        by_contra hne
        have hpos : (1 : ℕ) ≤ q.1.val := by
          have : q.1.val ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        linarith [hno_non0 q.1 q.2 hpos hq.1]
      exact Prod.ext (hp1.trans hq1.symm) heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(0, j), ?_, rfl⟩
      simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj.1, hj.2⟩
  refine ⟨hno_non0, hT0, ?_⟩
  rw [hT0, hEeq]
  push_cast
  ring

private lemma log_le_simpson {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ (y - 1) * (y ^ 2 + 10 * y + 1) / (6 * y * (y + 1)) := by
  let g : ℝ → ℝ := fun x => (x - 1) * (x ^ 2 + 10 * x + 1) / (6 * x * (x + 1)) - Real.log x
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt g ((x - 1) ^ 4 / (6 * x ^ 2 * (x + 1) ^ 2)) x := by
    intro x hx
    have hx1 : 1 ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have hx10 : x + 1 ≠ 0 := by linarith
    have hden0 : 6 * x * (x + 1) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t : ℝ => (t - 1) * (t ^ 2 + 10 * t + 1))
        (1 * (x ^ 2 + 10 * x + 1) + (x - 1) * (2 * x + 10)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + 10 * t + 1) (2 * x + 10) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x)
        have hm : HasDerivAt (fun t : ℝ => 10 * t) 10 x := by
          simpa using (hasDerivAt_id x).const_mul (10 : ℝ)
        simpa using (hp.add hm).add_const (1 : ℝ)
      exact h1.mul h2
    have hden : HasDerivAt (fun t : ℝ => 6 * t * (t + 1)) (6 * (x + 1) + 6 * x * 1) x := by
      have h1 : HasDerivAt (fun t : ℝ => 6 * t) 6 x := by
        simpa using (hasDerivAt_id x).const_mul (6 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
      exact h1.mul h2
    have hq := (hnum.div hden hden0).sub (Real.hasDerivAt_log hx0)
    convert hq using 1
    field_simp [hx0, hx10]
    ring
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      have hx1 : 1 ≤ x := interior_subset hx
      positivity
  have h1 : g 1 ≤ g y := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h1
  dsimp only [g] at h1
  linarith

private def simpsonLogQ (y : ℚ) : ℚ :=
  (y - 1) * (y ^ 2 + 10 * y + 1) / (6 * y * (y + 1))

private def logUbQ (x : ℚ) : ℚ :=
  if 4 ≤ x then 2 * (69315 / 100000 : ℚ) + simpsonLogQ (x / 4)
  else if 2 ≤ x then (69315 / 100000 : ℚ) + simpsonLogQ (x / 2)
  else simpsonLogQ x

private lemma log_le_logUbQ {x : ℚ} (hx : 1 ≤ x) :
    Real.log (x : ℝ) ≤ (logUbQ x : ℝ) := by
  have hlog2 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by
    have := Real.log_two_lt_d9
    linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hx
  unfold logUbQ
  split_ifs with h4 h2
  · have hx4 : (1 : ℝ) ≤ ((x / 4 : ℚ) : ℝ) := by
      have : (1 : ℚ) ≤ x / 4 := by linarith
      exact_mod_cast this
    have hlog_eq : Real.log (x : ℝ) = 2 * Real.log 2 + Real.log (((x / 4 : ℚ) : ℝ)) := by
      have hx_eq : (x : ℝ) = (2 : ℝ) ^ 2 * ((x / 4 : ℚ) : ℝ) := by push_cast; ring
      rw [hx_eq, Real.log_mul (by norm_num) (by linarith), Real.log_pow]
      ring
    have hs := log_le_simpson hx4
    have hcast : ((2 * (69315 / 100000 : ℚ) + simpsonLogQ (x / 4) : ℚ) : ℝ) =
        2 * (69315 / 100000 : ℝ) +
          ((((x / 4 : ℚ) : ℝ) - 1) * ((((x / 4 : ℚ) : ℝ)) ^ 2 + 10 * (((x / 4 : ℚ) : ℝ)) + 1) /
            (6 * (((x / 4 : ℚ) : ℝ)) * ((((x / 4 : ℚ) : ℝ)) + 1))) := by
      unfold simpsonLogQ
      push_cast
      ring
    rw [hcast, hlog_eq]
    linarith
  · have hx2 : (1 : ℝ) ≤ ((x / 2 : ℚ) : ℝ) := by
      have : (1 : ℚ) ≤ x / 2 := by linarith
      exact_mod_cast this
    have hlog_eq : Real.log (x : ℝ) = Real.log 2 + Real.log (((x / 2 : ℚ) : ℝ)) := by
      have hx_eq : (x : ℝ) = 2 * ((x / 2 : ℚ) : ℝ) := by push_cast; ring
      rw [hx_eq, Real.log_mul (by norm_num) (by linarith)]
    have hs := log_le_simpson hx2
    have hcast : (((69315 / 100000 : ℚ) + simpsonLogQ (x / 2) : ℚ) : ℝ) =
        (69315 / 100000 : ℝ) +
          ((((x / 2 : ℚ) : ℝ) - 1) * ((((x / 2 : ℚ) : ℝ)) ^ 2 + 10 * (((x / 2 : ℚ) : ℝ)) + 1) /
            (6 * (((x / 2 : ℚ) : ℝ)) * ((((x / 2 : ℚ) : ℝ)) + 1))) := by
      unfold simpsonLogQ
      push_cast
      ring
    rw [hcast, hlog_eq]
    linarith
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hs := log_le_simpson hx1
    have hcast : ((simpsonLogQ x : ℚ) : ℝ) =
        ((x : ℝ) - 1) * ((x : ℝ) ^ 2 + 10 * (x : ℝ) + 1) / (6 * (x : ℝ) * ((x : ℝ) + 1)) := by
      unfold simpsonLogQ
      push_cast
      ring
    rw [hcast]
    exact hs

private lemma integral_linear_prod {l r A B C D : ℝ} (hlr : l < r) :
    intervalIntegral
      (fun u : ℝ =>
        (((r - u) / (r - l)) * A + ((u - l) / (r - l)) * B) *
        (((r - u) / (r - l)) * C + ((u - l) / (r - l)) * D))
      l r MeasureTheory.volume =
    (r - l) * (2 * A * C + A * D + B * C + 2 * B * D) / 6 := by
  have hne : r - l ≠ 0 := ne_of_gt (sub_pos.mpr hlr)
  let F : ℝ → ℝ := fun u =>
    (-(r - u) ^ 3 * (A * C) / 3 + (u - l) ^ 3 * (B * D) / 3 +
      (A * D + B * C) * ((r - l) * (u - l) ^ 2 / 2 - (u - l) ^ 3 / 3)) / (r - l) ^ 2
  have hderiv : ∀ u ∈ Set.uIcc l r,
      HasDerivAt F
        ((((r - u) / (r - l)) * A + ((u - l) / (r - l)) * B) *
         (((r - u) / (r - l)) * C + ((u - l) / (r - l)) * D)) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ => -(r - t) ^ 3 * (A * C) / 3)
        ((r - u) ^ 2 * (A * C)) u := by
      have hru : HasDerivAt (fun t : ℝ => r - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub r
      have h3 : HasDerivAt (fun t : ℝ => (r - t) ^ 3) (3 * (r - u) ^ 2 * (-1)) u :=
        ((hasDerivAt_pow 3 (r - u)).comp u hru).congr_deriv (by ring)
      convert (h3.neg.mul_const (A * C)).div_const (3 : ℝ) using 1
      ring
    have hul : HasDerivAt (fun t : ℝ => t - l) 1 u := (hasDerivAt_id u).sub_const l
    have hul2 : HasDerivAt (fun t : ℝ => (t - l) ^ 2) (2 * (u - l)) u := by
      convert hul.mul hul using 1
      · funext t; simp only [Pi.mul_apply]; ring
      · ring
    have hul3 : HasDerivAt (fun t : ℝ => (t - l) ^ 3) (3 * (u - l) ^ 2) u := by
      convert hul2.mul hul using 1
      · funext t; simp only [Pi.mul_apply]; ring
      · ring
    have hd2 : HasDerivAt (fun t : ℝ => (t - l) ^ 3 * (B * D) / 3)
        ((u - l) ^ 2 * (B * D)) u := by
      convert (hul3.mul_const (B * D)).div_const (3 : ℝ) using 1
      ring
    have hd3 : HasDerivAt (fun t : ℝ => (A * D + B * C) * ((r - l) * (t - l) ^ 2 / 2 - (t - l) ^ 3 / 3))
        ((A * D + B * C) * ((r - u) * (u - l))) u := by
      have h2 : HasDerivAt (fun t : ℝ => (r - l) * (t - l) ^ 2 / 2)
          ((r - l) * (u - l)) u := by
        convert (hul2.const_mul (r - l)).div_const (2 : ℝ) using 1
        ring
      have h3 : HasDerivAt (fun t : ℝ => (t - l) ^ 3 / 3) ((u - l) ^ 2) u := by
        convert hul3.div_const (3 : ℝ) using 1
        ring
      convert (h2.sub h3).const_mul (A * D + B * C) using 1
      ring
    convert ((hd1.add hd2).add hd3).div_const ((r - l) ^ 2) using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ =>
        (((r - u) / (r - l)) * A + ((u - l) / (r - l)) * B) *
        (((r - u) / (r - l)) * C + ((u - l) / (r - l)) * D))
      MeasureTheory.volume l r := by
    refine Continuous.intervalIntegrable ?_ l r
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  field_simp [hne]
  ring

private lemma inv_le_secant {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    1 / x ≤ ((b - x) / (b - a)) * (1 / a) + ((x - a) / (b - a)) * (1 / b) := by
  have hb : 0 < b := lt_trans ha hab
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : ((b - x) / (b - a)) * (1 / a) + ((x - a) / (b - a)) * (1 / b) - 1 / x =
      (x - a) * (b - x) / (a * b * x) := by
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hx, ne_of_gt hba]
    ring
  have hnn : 0 ≤ (x - a) * (b - x) / (a * b * x) := by
    have h1 : 0 ≤ x - a := sub_nonneg.mpr hax
    have h2 : 0 ≤ b - x := sub_nonneg.mpr hxb
    have h3 : 0 < a * b * x := mul_pos (mul_pos ha hb) hx
    exact div_nonneg (mul_nonneg h1 h2) (le_of_lt h3)
  linarith

private lemma inv_u_two_sub_u_le_secant {l r u : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 2)
    (hlu : l ≤ u) (hur : u ≤ r) :
    1 / (u * (2 - u)) ≤
      ((r - u) / (r - l)) * (1 / (l * (2 - l))) + ((u - l) / (r - l)) * (1 / (r * (2 - r))) := by
  have h1 := inv_le_secant hl hlr hlu hur
  have h2 := inv_le_secant (show 0 < 2 - r by linarith) (show 2 - r < 2 - l by linarith)
    (show 2 - r ≤ 2 - u by linarith) (show 2 - u ≤ 2 - l by linarith)
  have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hl hlu)
  have hu2 : 2 - u ≠ 0 := ne_of_gt (by linarith)
  have hl0 : l ≠ 0 := ne_of_gt hl
  have hl2 : 2 - l ≠ 0 := ne_of_gt (by linarith)
  have hr0 : r ≠ 0 := ne_of_gt (lt_trans hl hlr)
  have hr2 : 2 - r ≠ 0 := ne_of_gt (by linarith)
  have hrl : r - l ≠ 0 := ne_of_gt (sub_pos.mpr hlr)
  have hid_u : 1 / (u * (2 - u)) = (1 / 2) * (1 / u + 1 / (2 - u)) := by
    field_simp [hu0, hu2]; ring
  have hid_l : 1 / (l * (2 - l)) = (1 / 2) * (1 / l + 1 / (2 - l)) := by
    field_simp [hl0, hl2]; ring
  have hid_r : 1 / (r * (2 - r)) = (1 / 2) * (1 / r + 1 / (2 - r)) := by
    field_simp [hr0, hr2]; ring
  have h2' : 1 / (2 - u) ≤ ((r - u) / (r - l)) * (1 / (2 - l)) + ((u - l) / (r - l)) * (1 / (2 - r)) := by
    have ha : (2 - l - (2 - u)) / (2 - l - (2 - r)) = (u - l) / (r - l) := by
      field_simp [hrl]; ring
    have hb : (2 - u - (2 - r)) / (2 - l - (2 - r)) = (r - u) / (r - l) := by
      field_simp [hrl]; ring
    rw [ha, hb] at h2
    linarith
  rw [hid_u, hid_l, hid_r]
  linarith

private lemma log_concave_comb {xl xr wa wb : ℝ}
    (hxl : 0 < xl) (hxr : 0 < xr) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hab : wa + wb = 1) :
    wa * Real.log xl + wb * Real.log xr ≤ Real.log (wa * xl + wb * xr) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hxl hxr hwa hwb hab
  simpa only [smul_eq_mul] using h

private lemma log_div_sub_le_secant {c l r u : ℝ} (hc : 0 < c) (hlr : l < r)
    (hr : r < 11 / 10) (hlu : l ≤ u) (hur : u ≤ r) :
    Real.log (c / ((11 / 10 : ℝ) - u)) ≤
      ((r - u) / (r - l)) * Real.log (c / ((11 / 10 : ℝ) - l)) +
      ((u - l) / (r - l)) * Real.log (c / ((11 / 10 : ℝ) - r)) := by
  have hrl : 0 < r - l := sub_pos.mpr hlr
  have hdl : 0 < (11 / 10 : ℝ) - l := by linarith
  have hdr : 0 < (11 / 10 : ℝ) - r := by linarith
  have hdu : 0 < (11 / 10 : ℝ) - u := by linarith
  have ha : 0 ≤ (r - u) / (r - l) := div_nonneg (sub_nonneg.mpr hur) (le_of_lt hrl)
  have hb : 0 ≤ (u - l) / (r - l) := div_nonneg (sub_nonneg.mpr hlu) (le_of_lt hrl)
  have hab : (r - u) / (r - l) + (u - l) / (r - l) = 1 := by
    field_simp [ne_of_gt hrl]; ring
  have hcomb : ((r - u) / (r - l)) * ((11 / 10 : ℝ) - l) +
      ((u - l) / (r - l)) * ((11 / 10 : ℝ) - r) = (11 / 10 : ℝ) - u := by
    field_simp [ne_of_gt hrl]; ring
  have hconc := log_concave_comb hdl hdr ha hb hab
  rw [hcomb] at hconc
  rw [Real.log_div (ne_of_gt hc) (ne_of_gt hdu),
      Real.log_div (ne_of_gt hc) (ne_of_gt hdl),
      Real.log_div (ne_of_gt hc) (ne_of_gt hdr)]
  have hmulc : ((r - u) / (r - l)) * Real.log c + ((u - l) / (r - l)) * Real.log c = Real.log c := by
    rw [← add_mul, hab, one_mul]
  linarith

private def x1Q (i : ℕ) : ℚ := (1 / 5 : ℚ) + (i : ℚ) * (7 / 120 : ℚ)

private def term1Q (i : ℕ) : ℚ :=
  let l := x1Q i
  let r := x1Q (i + 1)
  let A := logUbQ ((9 / 10 : ℚ) / ((11 / 10 : ℚ) - l))
  let B := logUbQ ((9 / 10 : ℚ) / ((11 / 10 : ℚ) - r))
  let C := (1 : ℚ) / (l * (2 - l))
  let D := (1 : ℚ) / (r * (2 - r))
  (r - l) * (2 * A * C + A * D + B * C + 2 * B * D) / 6

private def x2Q (i : ℕ) : ℚ := (11 / 15 : ℚ) + (i : ℚ) * (1 / 36 : ℚ)

private def term2Q (i : ℕ) : ℚ :=
  let l := x2Q i
  let r := x2Q (i + 1)
  let m := (l + r) / 2
  let A := logUbQ ((2 * m - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - l)) - (r - l) / (2 * m - (11 / 10 : ℚ))
  let B := logUbQ ((2 * m - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - r)) + (r - l) / (2 * m - (11 / 10 : ℚ))
  let C := (2 : ℚ) / (l * (2 - l))
  let D := (2 : ℚ) / (r * (2 - r))
  (r - l) * (2 * A * C + A * D + B * C + 2 * B * D) / 6

private lemma integral1_subinterval_le {i : ℕ} (hi : i < 12) :
    intervalIntegral (fun u : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)))
      (x1Q i : ℝ) (x1Q (i + 1) : ℝ) MeasureTheory.volume ≤ (term1Q i : ℝ) := by
  set lq : ℚ := x1Q i
  set rq : ℚ := x1Q (i + 1)
  have hl_ge : (1 / 5 : ℚ) ≤ lq := by
    dsimp only [lq, x1Q]
    have : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    linarith
  have hr_le : rq ≤ (9 / 10 : ℚ) := by
    dsimp only [rq, x1Q]
    have hi' : (i + 1 : ℚ) ≤ 12 := by exact_mod_cast hi
    push_cast
    linarith
  have hlr_q : lq < rq := by
    dsimp only [lq, rq, x1Q]; push_cast; linarith
  have hlr : (lq : ℝ) < (rq : ℝ) := by exact_mod_cast hlr_q
  have hl_r : (1 / 5 : ℝ) ≤ (lq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hl_ge
    push_cast at this; exact this
  have hr_r : (rq : ℝ) ≤ (9 / 10 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hr_le
    push_cast at this; exact this
  set Aq : ℚ := logUbQ ((9 / 10 : ℚ) / ((11 / 10 : ℚ) - lq))
  set Bq : ℚ := logUbQ ((9 / 10 : ℚ) / ((11 / 10 : ℚ) - rq))
  set Cq : ℚ := (1 : ℚ) / (lq * (2 - lq))
  set Dq : ℚ := (1 : ℚ) / (rq * (2 - rq))
  have hAq : Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - (lq : ℝ))) ≤ (Aq : ℝ) := by
    have hge1 : (1 : ℚ) ≤ (9 / 10 : ℚ) / ((11 / 10 : ℚ) - lq) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have := log_le_logUbQ hge1
    push_cast at this
    exact this
  have hBq : Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - (rq : ℝ))) ≤ (Bq : ℝ) := by
    have hge1 : (1 : ℚ) ≤ (9 / 10 : ℚ) / ((11 / 10 : ℚ) - rq) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have := log_le_logUbQ hge1
    push_cast at this
    exact this
  have hpt : ∀ u ∈ Set.Icc (lq : ℝ) (rq : ℝ),
      Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)) ≤
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ)) *
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Cq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Dq : ℝ)) := by
    intro u hu
    have hlu : (lq : ℝ) ≤ u := hu.1
    have hur : u ≤ (rq : ℝ) := hu.2
    have hrl : 0 < (rq : ℝ) - (lq : ℝ) := sub_pos.mpr hlr
    have hwa : 0 ≤ ((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ)) := div_nonneg (sub_nonneg.mpr hur) (le_of_lt hrl)
    have hwb : 0 ≤ (u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ)) := div_nonneg (sub_nonneg.mpr hlu) (le_of_lt hrl)
    have hlog_ge0 : 0 ≤ Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hlog_le : Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) ≤
        (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
        ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ) := by
      have hsec := log_div_sub_le_secant (by norm_num : (0 : ℝ) < 9 / 10) hlr (by linarith) hlu hur
      have h1 : (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) *
            Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - (lq : ℝ))) ≤
          (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) :=
        mul_le_mul_of_nonneg_left hAq hwa
      have h2 : ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) *
            Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - (rq : ℝ))) ≤
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ) :=
        mul_le_mul_of_nonneg_left hBq hwb
      linarith
    have hinv_le : 1 / (u * (2 - u)) ≤
        (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Cq : ℝ) +
        ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Dq : ℝ) := by
      have hsec := inv_u_two_sub_u_le_secant (by linarith) hlr (by linarith) hlu hur
      have hC : (Cq : ℝ) = 1 / ((lq : ℝ) * (2 - (lq : ℝ))) := by dsimp only [Cq]; push_cast; rfl
      have hD : (Dq : ℝ) = 1 / ((rq : ℝ) * (2 - (rq : ℝ))) := by dsimp only [Dq]; push_cast; rfl
      rw [hC, hD]
      exact hsec
    have hinv_nn : 0 ≤ 1 / (u * (2 - u)) := by
      have hu1 : 0 < u := by linarith
      have hu2 : 0 < 2 - u := by linarith
      exact div_nonneg zero_le_one (le_of_lt (mul_pos hu1 hu2))
    rw [div_eq_mul_one_div]
    exact mul_le_mul hlog_le hinv_le hinv_nn (le_trans hlog_ge0 hlog_le)
  have hint_l : IntervalIntegrable
      (fun u : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)))
      MeasureTheory.volume (lq : ℝ) (rq : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hlr)]
    intro u hu
    have hu1 : 0 < u := by linarith [hu.1]
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have hdu : 0 < (11 / 10 : ℝ) - u := by linarith [hu.2]
    have hc1 : ContinuousAt (fun t : ℝ => (9 / 10 : ℝ) / ((11 / 10 : ℝ) - t)) u :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (ne_of_gt hdu)
    have hc2 : ContinuousAt (fun t : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - t))) u :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => (9 / 10 : ℝ) / ((11 / 10 : ℝ) - t))
        (Real.continuousAt_log (ne_of_gt (div_pos (by norm_num) hdu))) hc1
    have hc3 : ContinuousAt (fun t : ℝ => t * (2 - t)) u :=
      continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
    exact (hc2.div hc3 (ne_of_gt (mul_pos hu1 hu2))).continuousWithinAt
  have hint_r : IntervalIntegrable
      (fun u : ℝ =>
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ)) *
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Cq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Dq : ℝ)))
      MeasureTheory.volume (lq : ℝ) (rq : ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hlr) hint_l hint_r hpt
  rw [integral_linear_prod hlr] at hmono
  have hcast : (term1Q i : ℝ) =
      ((rq : ℝ) - (lq : ℝ)) * (2 * (Aq : ℝ) * (Cq : ℝ) + (Aq : ℝ) * (Dq : ℝ) +
        (Bq : ℝ) * (Cq : ℝ) + 2 * (Bq : ℝ) * (Dq : ℝ)) / 6 := by
    dsimp only [term1Q, Aq, Bq, Cq, Dq, lq, rq]
    push_cast
    ring
  rw [hcast]
  exact hmono

private lemma integral2_subinterval_le {i : ℕ} (hi : i < 6) :
    intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)))
      (x2Q i : ℝ) (x2Q (i + 1) : ℝ) MeasureTheory.volume ≤ (term2Q i : ℝ) := by
  set lq : ℚ := x2Q i
  set rq : ℚ := x2Q (i + 1)
  set mq : ℚ := (lq + rq) / 2
  have hl_ge : (11 / 15 : ℚ) ≤ lq := by
    dsimp only [lq, x2Q]
    have : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    linarith
  have hr_le : rq ≤ (9 / 10 : ℚ) := by
    dsimp only [rq, x2Q]
    have hi' : (i + 1 : ℚ) ≤ 6 := by exact_mod_cast hi
    push_cast
    linarith
  have hlr_q : lq < rq := by
    dsimp only [lq, rq, x2Q]; push_cast; linarith
  have hlr : (lq : ℝ) < (rq : ℝ) := by exact_mod_cast hlr_q
  have hl_r : (11 / 15 : ℝ) ≤ (lq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hl_ge
    push_cast at this; exact this
  have hr_r : (rq : ℝ) ≤ (9 / 10 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hr_le
    push_cast at this; exact this
  have hm_eq : (mq : ℝ) = ((lq : ℝ) + (rq : ℝ)) / 2 := by dsimp only [mq]; push_cast; ring
  have hcm_pos : (0 : ℝ) < 2 * (mq : ℝ) - (11 / 10 : ℝ) := by linarith
  set Aq : ℚ := logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - lq)) - (rq - lq) / (2 * mq - (11 / 10 : ℚ))
  set Bq : ℚ := logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - rq)) + (rq - lq) / (2 * mq - (11 / 10 : ℚ))
  set Cq : ℚ := (2 : ℚ) / (lq * (2 - lq))
  set Dq : ℚ := (2 : ℚ) / (rq * (2 - rq))
  have hlogL : Real.log ((2 * (mq : ℝ) - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - (lq : ℝ))) ≤
      (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - lq)) : ℝ) := by
    have hge1 : (1 : ℚ) ≤ (2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - lq) := by
      rw [le_div_iff₀ (by linarith)]
      dsimp only [mq]
      linarith
    have := log_le_logUbQ hge1
    push_cast at this
    exact this
  have hlogR : Real.log ((2 * (mq : ℝ) - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - (rq : ℝ))) ≤
      (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - rq)) : ℝ) := by
    have hge1 : (1 : ℚ) ≤ (2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - rq) := by
      rw [le_div_iff₀ (by linarith)]
      dsimp only [mq]
      linarith
    have := log_le_logUbQ hge1
    push_cast at this
    exact this
  have hpt : ∀ u ∈ Set.Icc (lq : ℝ) (rq : ℝ),
      (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)) ≤
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ)) *
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Cq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Dq : ℝ)) := by
    intro u hu
    have hlu : (lq : ℝ) ≤ u := hu.1
    have hur : u ≤ (rq : ℝ) := hu.2
    have hrl : 0 < (rq : ℝ) - (lq : ℝ) := sub_pos.mpr hlr
    have hwa : 0 ≤ ((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ)) := div_nonneg (sub_nonneg.mpr hur) (le_of_lt hrl)
    have hwb : 0 ≤ (u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ)) := div_nonneg (sub_nonneg.mpr hlu) (le_of_lt hrl)
    have hnum_pos : 0 < 2 * u - (11 / 10 : ℝ) := by linarith
    have hden_pos : 0 < (11 / 10 : ℝ) - u := by linarith
    have hlog_ge0 : 0 ≤ Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hden_pos]
      linarith
    have hlog_split : Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)) =
        Real.log ((2 * u - (11 / 10 : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ))) +
        Real.log ((2 * (mq : ℝ) - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hnum_pos hcm_pos)) (ne_of_gt (div_pos hcm_pos hden_pos))]
      rw [div_mul_div_cancel₀ (ne_of_gt hcm_pos)]
    have hpart1 : Real.log ((2 * u - (11 / 10 : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ))) ≤
        (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (-((rq : ℝ) - (lq : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ))) +
        ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (((rq : ℝ) - (lq : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ))) := by
      have hsub1 := Real.log_le_sub_one_of_pos (div_pos hnum_pos hcm_pos)
      set D := 2 * (mq : ℝ) - (11 / 10 : ℝ)
      have hD : D ≠ 0 := ne_of_gt hcm_pos
      have hid : (2 * u - (11 / 10 : ℝ)) / D - 1 =
          (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (-((rq : ℝ) - (lq : ℝ)) / D) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (((rq : ℝ) - (lq : ℝ)) / D) := by
        have h1 : (2 * u - (11 / 10 : ℝ)) / D - 1 = (2 * u - (lq : ℝ) - (rq : ℝ)) / D := by
          rw [div_sub_one hD]
          congr 1
          dsimp only [D]
          linarith
        have h2 : (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (-((rq : ℝ) - (lq : ℝ)) / D) +
            ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (((rq : ℝ) - (lq : ℝ)) / D) =
            (2 * u - (lq : ℝ) - (rq : ℝ)) / D := by
          field_simp [ne_of_gt hrl, hD]
          ring
        rw [h1, h2]
      linarith
    have hpart2 : Real.log ((2 * (mq : ℝ) - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)) ≤
        (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - lq)) : ℝ) +
        ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - rq)) : ℝ) := by
      have hsec := log_div_sub_le_secant hcm_pos hlr (by linarith) hlu hur
      have h1 := mul_le_mul_of_nonneg_left hlogL hwa
      have h2 := mul_le_mul_of_nonneg_left hlogR hwb
      linarith
    have hlog_le : Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)) ≤
        (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
        ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ) := by
      have hA_cast : (Aq : ℝ) =
          (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - lq)) : ℝ) -
          ((rq : ℝ) - (lq : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ)) := by
        dsimp only [Aq]; push_cast; ring
      have hB_cast : (Bq : ℝ) =
          (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - rq)) : ℝ) +
          ((rq : ℝ) - (lq : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ)) := by
        dsimp only [Bq]; push_cast; ring
      have hcomb :
          (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
            ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ) =
          ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (-((rq : ℝ) - (lq : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ))) +
            ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (((rq : ℝ) - (lq : ℝ)) / (2 * (mq : ℝ) - (11 / 10 : ℝ)))) +
          ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - lq)) : ℝ) +
            ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (logUbQ ((2 * mq - (11 / 10 : ℚ)) / ((11 / 10 : ℚ) - rq)) : ℝ)) := by
        rw [hA_cast, hB_cast]
        ring
      rw [hcomb, hlog_split]
      linarith
    have hinv_le : 2 / (u * (2 - u)) ≤
        (((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Cq : ℝ) +
        ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Dq : ℝ) := by
      have hsec := inv_u_two_sub_u_le_secant (by linarith) hlr (by linarith) hlu hur
      have hC : (Cq : ℝ) = 2 * (1 / ((lq : ℝ) * (2 - (lq : ℝ)))) := by
        dsimp only [Cq]; push_cast; ring
      have hD : (Dq : ℝ) = 2 * (1 / ((rq : ℝ) * (2 - (rq : ℝ)))) := by
        dsimp only [Dq]; push_cast; ring
      have h2u : 2 / (u * (2 - u)) = 2 * (1 / (u * (2 - u))) := by ring
      rw [h2u, hC, hD]
      linarith
    have hinv_nn : 0 ≤ 2 / (u * (2 - u)) := by
      have hu1 : 0 < u := by linarith
      have hu2 : 0 < 2 - u := by linarith
      exact div_nonneg (by norm_num) (le_of_lt (mul_pos hu1 hu2))
    rw [mul_comm]
    exact mul_le_mul hlog_le hinv_le hinv_nn (le_trans hlog_ge0 hlog_le)
  have hint_l : IntervalIntegrable
      (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)))
      MeasureTheory.volume (lq : ℝ) (rq : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hlr)]
    intro u hu
    have hu1 : 0 < u := by linarith [hu.1]
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have hnum : 0 < 2 * u - (11 / 10 : ℝ) := by linarith [hu.1]
    have hden : 0 < (11 / 10 : ℝ) - u := by linarith [hu.2]
    have hc1 : ContinuousAt (fun t : ℝ => 2 / (t * (2 - t))) u :=
      continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (ne_of_gt (mul_pos hu1 hu2))
    have hc2 : ContinuousAt (fun t : ℝ => (2 * t - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - t)) u :=
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
        (continuousAt_const.sub continuousAt_id) (ne_of_gt hden)
    have hc3 : ContinuousAt (fun t : ℝ => Real.log ((2 * t - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - t))) u :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => (2 * t - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - t))
        (Real.continuousAt_log (ne_of_gt (div_pos hnum hden))) hc2
    exact (hc1.mul hc3).continuousWithinAt
  have hint_r : IntervalIntegrable
      (fun u : ℝ =>
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Aq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Bq : ℝ)) *
        ((((rq : ℝ) - u) / ((rq : ℝ) - (lq : ℝ))) * (Cq : ℝ) +
          ((u - (lq : ℝ)) / ((rq : ℝ) - (lq : ℝ))) * (Dq : ℝ)))
      MeasureTheory.volume (lq : ℝ) (rq : ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hlr) hint_l hint_r hpt
  rw [integral_linear_prod hlr] at hmono
  have hcast : (term2Q i : ℝ) =
      ((rq : ℝ) - (lq : ℝ)) * (2 * (Aq : ℝ) * (Cq : ℝ) + (Aq : ℝ) * (Dq : ℝ) +
        (Bq : ℝ) * (Cq : ℝ) + 2 * (Bq : ℝ) * (Dq : ℝ)) / 6 := by
    dsimp only [term2Q, Aq, Bq, Cq, Dq, lq, rq, mq]
    push_cast
    ring
  rw [hcast]
  exact hmono

private lemma part6_integral_bound :
    ((4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)))
          (1 / 5 : ℝ) (9 / 10 : ℝ) MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)))
          (11 / 15 : ℝ) (9 / 10 : ℝ) MeasureTheory.volume < (84 / 100 : ℝ)) := by
  have hint1_adj : ∀ k < 12,
      IntervalIntegrable (fun u : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)))
        MeasureTheory.volume (x1Q k : ℝ) (x1Q (k + 1) : ℝ) := by
    intro k hk
    have hlr : (x1Q k : ℝ) < (x1Q (k + 1) : ℝ) := by
      dsimp only [x1Q]; push_cast; linarith
    have hl : (1 / 5 : ℝ) ≤ (x1Q k : ℝ) := by
      dsimp only [x1Q]
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    have hr : (x1Q (k + 1) : ℝ) ≤ (9 / 10 : ℝ) := by
      dsimp only [x1Q]
      have hk' : (k + 1 : ℝ) ≤ 12 := by exact_mod_cast hk
      push_cast; linarith
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hlr)]
    intro u hu
    have hu1 : 0 < u := by linarith [hu.1]
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have hdu : 0 < (11 / 10 : ℝ) - u := by linarith [hu.2]
    have hc1 : ContinuousAt (fun t : ℝ => (9 / 10 : ℝ) / ((11 / 10 : ℝ) - t)) u :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (ne_of_gt hdu)
    have hc2 : ContinuousAt (fun t : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - t))) u :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => (9 / 10 : ℝ) / ((11 / 10 : ℝ) - t))
        (Real.continuousAt_log (ne_of_gt (div_pos (by norm_num) hdu))) hc1
    have hc3 : ContinuousAt (fun t : ℝ => t * (2 - t)) u :=
      continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
    exact (hc2.div hc3 (ne_of_gt (mul_pos hu1 hu2))).continuousWithinAt
  have hsum1 := intervalIntegral.sum_integral_adjacent_intervals hint1_adj
  have hx1_0 : (x1Q 0 : ℝ) = (1 / 5 : ℝ) := by dsimp only [x1Q]; push_cast; ring
  have hx1_12 : (x1Q 12 : ℝ) = (9 / 10 : ℝ) := by dsimp only [x1Q]; push_cast; ring
  rw [hx1_0, hx1_12] at hsum1
  have hI1_le : intervalIntegral (fun u : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)))
      (1 / 5 : ℝ) (9 / 10 : ℝ) MeasureTheory.volume ≤
      ((∑ i ∈ Finset.range 12, term1Q i : ℚ) : ℝ) := by
    rw [← hsum1]
    push_cast
    exact Finset.sum_le_sum (fun i hi => integral1_subinterval_le (Finset.mem_range.mp hi))
  have hint2_adj : ∀ k < 6,
      IntervalIntegrable (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)))
        MeasureTheory.volume (x2Q k : ℝ) (x2Q (k + 1) : ℝ) := by
    intro k hk
    have hlr : (x2Q k : ℝ) < (x2Q (k + 1) : ℝ) := by
      dsimp only [x2Q]; push_cast; linarith
    have hl : (11 / 15 : ℝ) ≤ (x2Q k : ℝ) := by
      dsimp only [x2Q]
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    have hr : (x2Q (k + 1) : ℝ) ≤ (9 / 10 : ℝ) := by
      dsimp only [x2Q]
      have hk' : (k + 1 : ℝ) ≤ 6 := by exact_mod_cast hk
      push_cast; linarith
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hlr)]
    intro u hu
    have hu1 : 0 < u := by linarith [hu.1]
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have hnum : 0 < 2 * u - (11 / 10 : ℝ) := by linarith [hu.1]
    have hden : 0 < (11 / 10 : ℝ) - u := by linarith [hu.2]
    have hc1 : ContinuousAt (fun t : ℝ => 2 / (t * (2 - t))) u :=
      continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (ne_of_gt (mul_pos hu1 hu2))
    have hc2 : ContinuousAt (fun t : ℝ => (2 * t - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - t)) u :=
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
        (continuousAt_const.sub continuousAt_id) (ne_of_gt hden)
    have hc3 : ContinuousAt (fun t : ℝ => Real.log ((2 * t - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - t))) u :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => (2 * t - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - t))
        (Real.continuousAt_log (ne_of_gt (div_pos hnum hden))) hc2
    exact (hc1.mul hc3).continuousWithinAt
  have hsum2 := intervalIntegral.sum_integral_adjacent_intervals hint2_adj
  have hx2_0 : (x2Q 0 : ℝ) = (11 / 15 : ℝ) := by dsimp only [x2Q]; push_cast; ring
  have hx2_6 : (x2Q 6 : ℝ) = (9 / 10 : ℝ) := by dsimp only [x2Q]; push_cast; ring
  rw [hx2_0, hx2_6] at hsum2
  have hI2_le : intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)))
      (11 / 15 : ℝ) (9 / 10 : ℝ) MeasureTheory.volume ≤
      ((∑ i ∈ Finset.range 6, term2Q i : ℚ) : ℝ) := by
    rw [← hsum2]
    push_cast
    exact Finset.sum_le_sum (fun i hi => integral2_subinterval_le (Finset.mem_range.mp hi))
  have hrat : (4 / 3 : ℚ) * (∑ i ∈ Finset.range 12, term1Q i) +
      (∑ i ∈ Finset.range 6, term2Q i) < (84 / 100 : ℚ) := by
    norm_num [Finset.sum_range_succ, term1Q, term2Q, x1Q, x2Q, logUbQ, simpsonLogQ]
  have hrat_r : (4 / 3 : ℝ) * ((∑ i ∈ Finset.range 12, term1Q i : ℚ) : ℝ) +
      ((∑ i ∈ Finset.range 6, term2Q i : ℚ) : ℝ) < (84 / 100 : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hrat
    push_cast at this
    exact this
  linarith

theorem Conjectures.Goldbach.RoughPointwiseMaximalThresholdSieve : (by
  classical
  exact
    (∀ (k : ℕ) (t : Fin k → ℝ) (P : ℝ → ℝ → Prop),
      1 ≤ k → Monotone t →
      (∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ → P x₂ y₂ → P x₁ y₁) →
      let E : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p => p.1 < p.2 ∧ P (t p.1) (t p.2))
      let T : Finset (Fin k × Fin k × Fin k) :=
        Finset.univ.filter (fun tr =>
          tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
          P (t tr.1) (t tr.2.1) ∧ P (t tr.1) (t tr.2.2) ∧ P (t tr.2.1) (t tr.2.2))
      let dB : Fin k → ℕ := fun j =>
        (Finset.univ.filter (fun i : Fin k => i < j ∧ P (t i) (t j))).card
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => (0 : ℕ) < j.val),
          ((-1 : ℤ) + (dB j : ℤ) - (Nat.choose (dB j) 2 : ℤ))) ∧
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) ≤ 0)) ∧
    (∀ a x y z : ℝ, (2 / 3 : ℝ) < a → a < 1 → x ≤ y → y ≤ z →
      2 * y + z < 2 - a → x + y + z < 2 - a) ∧
    (∀ a x y : ℝ, (2 / 3 : ℝ) < a → a < 1 →
      2 - 2 * a < x → x ≤ y → x + y < a → 2 - a < 2 * x + y →
      ∃ t : Fin 4 → ℝ,
        (∀ i : Fin 4, 2 - 2 * a < t i ∧ t i < a) ∧
        (∑ i : Fin 4, t i) = 2 ∧
        (∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
          (∑ i ∈ S, t i) < a ∨ 2 - a < (∑ i ∈ S, t i)) ∧
        t 0 < t 1 ∧ t 1 = x ∧ t 2 = y ∧ 2 - a < t 0 + t 1 + t 2) ∧
    (∀ (X a : ℝ) (m : ℕ),
      1 ≤ X → (2 / 3 : ℝ) < a → a < 1 → X ≤ (m : ℝ) →
      let A : ℝ := X ^ (a / 2)
      let Z : ℝ := X ^ (1 - a)
      let B : ℝ := X ^ ((2 - a) / 2)
      let roughP : ℕ → Finset ℕ := fun d => d.primeFactors.filter (fun p => Z ≤ (p : ℝ))
      let jD : ℕ → ℕ := fun d => (roughP d).card
      let h21 : ℝ :=
        ∑ d ∈ m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, p < q ∧ ((p : ℝ) ^ 2 * (q : ℝ)) < B) ∨
            (jD d = 3 ∧ ∃ p ∈ roughP d, ∃ q ∈ roughP d, ∃ r ∈ roughP d,
              p < q ∧ q < r ∧ ((q : ℝ) ^ 2 * (r : ℝ)) < B))),
          (ArithmeticFunction.moebius d : ℝ)
      let g21 : ℝ :=
        if (∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)) then h21 else 0
      h21 - g21 ≤ if m.Prime then (1 : ℝ) else 0) ∧
    (∀ (a : ℝ) (t : Fin 4 → ℝ),
      (2 / 3 : ℝ) < a → a < 1 → Monotone t →
      (∀ i : Fin 4, 2 - 2 * a ≤ t i ∧ t i < a) → (∑ i : Fin 4, t i) = 2 →
      (∀ i j : Fin 4, i ≠ j → t i + t j < a ∨ 2 - a < t i + t j) →
      let E21 : Finset (Fin 4 × Fin 4) :=
        Finset.univ.filter (fun p => p.1 < p.2 ∧ 2 * t p.1 + t p.2 < 2 - a)
      let T21 : Finset (Fin 4 × Fin 4 × Fin 4) :=
        Finset.univ.filter (fun tr =>
          tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
          2 * t tr.1 + t tr.2.1 < 2 - a ∧ 2 * t tr.1 + t tr.2.2 < 2 - a ∧
          2 * t tr.2.1 + t tr.2.2 < 2 - a)
      (∀ i j : Fin 4, (1 : ℕ) ≤ i.val → i < j → 2 - a ≤ 2 * t i + t j) ∧
      T21.card = 0 ∧
      -((1 : ℤ) - 4 + (E21.card : ℤ) - (T21.card : ℤ)) =
        (3 : ℤ) - ((Finset.univ.filter (fun j : Fin 4 => (0 : ℕ) < j.val ∧ 2 * t 0 + t j < 2 - a)).card : ℤ)) ∧
    ((4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((9 / 10 : ℝ) / ((11 / 10 : ℝ) - u)) / (u * (2 - u)))
          (1 / 5 : ℝ) (9 / 10 : ℝ) MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((2 * u - (11 / 10 : ℝ)) / ((11 / 10 : ℝ) - u)))
          (11 / 15 : ℝ) (9 / 10 : ℝ) MeasureTheory.volume < (84 / 100 : ℝ))) := by
  exact ⟨part1_euler, part2_hollow, part3_maximality, part4_universal_dominance, part5_r4_loss, part6_integral_bound⟩
