import Mathlib

private lemma greedy_part_a_nat (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 2 ≤ p)
    (hwf : ∀ i (hi : i < ps.length), ((ps.take i).prod : ℝ) * (ps[i] : ℝ) ^ 2 ≤ A * B) :
    ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 * d2 = ps.prod ∧ (d1 : ℝ) ≤ A ∧ (d2 : ℝ) ≤ B := by
  suffices h : ∀ k ≤ ps.length, ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧
      d1 * d2 = (ps.take k).prod ∧ (d1 : ℝ) ≤ A ∧ (d2 : ℝ) ≤ B by
    obtain ⟨d1, d2, h1, h2, hprod, hle1, hle2⟩ := h ps.length le_rfl
    exact ⟨d1, d2, h1, h2, by simpa using hprod, hle1, hle2⟩
  intro k hk
  induction k with
  | zero => exact ⟨1, 1, le_rfl, le_rfl, by simp, by simpa using hA, by simpa using hB⟩
  | succ k ih =>
    obtain ⟨d1, d2, h1, h2, hprod, hle1, hle2⟩ := ih (Nat.le_of_succ_le hk)
    have htake : (ps.take (k + 1)).prod = (ps.take k).prod * ps[k] := by
      rw [List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
    have hpmem : ps[k] ∈ ps := List.getElem_mem hk
    have hp2 : 2 ≤ ps[k] := hp _ hpmem
    have hp1 : 1 ≤ ps[k] := by omega
    have hwf_k := hwf k hk
    rw [← hprod, Nat.cast_mul] at hwf_k
    have hchoice : (d1 : ℝ) * (ps[k] : ℝ) ≤ A ∨ (d2 : ℝ) * (ps[k] : ℝ) ≤ B := by
      by_contra h
      push Not at h
      have hAB : 0 < A ∧ 0 < B := ⟨by linarith, by linarith⟩
      have hmul : A * B < ((d1 : ℝ) * (ps[k] : ℝ)) * ((d2 : ℝ) * (ps[k] : ℝ)) :=
        mul_lt_mul'' h.1 h.2 hAB.1.le hAB.2.le
      nlinarith
    rcases hchoice with h1' | h2'
    · refine ⟨d1 * ps[k], d2, Nat.mul_pos h1 hp1, h2, ?_, ?_, hle2⟩
      · rw [htake, ← hprod]; ring
      · push_cast; exact h1'
    · refine ⟨d1, d2 * ps[k], h1, Nat.mul_pos h2 hp1, ?_, hle1, ?_⟩
      · rw [htake, ← hprod]; ring
      · push_cast; exact h2'

private lemma rpow_le_rpow_of_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx hab

private lemma isDispOk_of_log {x A : ℝ} {d1 d2 d3 : ℕ}
    (hx : 2 ≤ x) (hA : 1 ≤ A) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3)
    (h1 : Real.log d1 / Real.log x ≤ Real.log A / Real.log x)
    (h2 : 2 * (Real.log A / Real.log x) + Real.log d2 / Real.log x +
          2 * (Real.log d3 / Real.log x) ≤ 1)
    (h3 : 7 / 32 + Real.log A / Real.log x + Real.log d1 / Real.log x +
          5 * (Real.log d2 / Real.log x) + 2 * (Real.log d3 / Real.log x) ≤ 2)
    (h4 : 7 / 16 * (Real.log A / Real.log x + Real.log d3 / Real.log x - Real.log d2 / Real.log x) +
          Real.log A / Real.log x + Real.log d1 / Real.log x +
          5 * (Real.log d2 / Real.log x) + 2 * (Real.log d3 / Real.log x) ≤ 2) :
    (d1 : ℝ) ≤ A ∧
    A ^ 2 * (d2 : ℝ) * (d3 : ℝ) ^ 2 ≤ x ∧
    x ^ ((7 : ℝ) / 32) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (d3 : ℝ) ^ 2 ≤ x ^ 2 ∧
    (A * (d3 : ℝ) / (d2 : ℝ)) ^ ((7 : ℝ) / 16) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (d3 : ℝ) ^ 2 ≤ x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hApos : 0 < A := by linarith
  have hd1pos : (0 : ℝ) < d1 := by positivity
  have hd2pos : (0 : ℝ) < d2 := by positivity
  have hd3pos : (0 : ℝ) < d3 := by positivity
  have to_le : ∀ {u v : ℝ}, 0 < u → 0 < v → Real.log u / Real.log x ≤ Real.log v / Real.log x → u ≤ v := by
    intro u v hu hv h
    have := (div_le_div_iff_of_pos_right hlogx).mp h
    exact (Real.log_le_log_iff hu hv).mp this
  refine ⟨to_le hd1pos hApos h1, to_le (by positivity) hxpos ?_,
    to_le (by positivity) (by positivity) ?_, to_le (by positivity) (by positivity) ?_⟩
  · have : Real.log (A ^ 2 * (d2 : ℝ) * (d3 : ℝ) ^ 2) =
        2 * Real.log A + Real.log d2 + 2 * Real.log d3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]; push_cast; ring
    rw [this]
    have hx1 : Real.log x / Real.log x = 1 := div_self hlogx.ne'
    have hsplit : (2 * Real.log A + Real.log d2 + 2 * Real.log d3) / Real.log x =
        2 * (Real.log A / Real.log x) + Real.log d2 / Real.log x +
        2 * (Real.log d3 / Real.log x) := by field_simp
    rw [hx1, hsplit]; exact h2
  · have : Real.log (x ^ ((7 : ℝ) / 32) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (d3 : ℝ) ^ 2) =
        7 / 32 * Real.log x + Real.log A + Real.log d1 + 5 * Real.log d2 + 2 * Real.log d3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hxpos, Real.log_pow, Real.log_pow]; push_cast; ring
    have hrhs : Real.log (x ^ 2) / Real.log x = 2 := by
      rw [Real.log_pow]; push_cast; field_simp
    rw [this, hrhs]
    have : (7 / 32 * Real.log x + Real.log A + Real.log d1 + 5 * Real.log d2 + 2 * Real.log d3) / Real.log x =
        7 / 32 + Real.log A / Real.log x + Real.log d1 / Real.log x +
        5 * (Real.log d2 / Real.log x) + 2 * (Real.log d3 / Real.log x) := by field_simp
    linarith
  · have : Real.log ((A * (d3 : ℝ) / (d2 : ℝ)) ^ ((7 : ℝ) / 16) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (d3 : ℝ) ^ 2) =
        7 / 16 * (Real.log A + Real.log d3 - Real.log d2) +
        Real.log A + Real.log d1 + 5 * Real.log d2 + 2 * Real.log d3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    have hrhs : Real.log (x ^ 2) / Real.log x = 2 := by
      rw [Real.log_pow]; push_cast; field_simp
    rw [this, hrhs]
    have : (7 / 16 * (Real.log A + Real.log d3 - Real.log d2) +
        Real.log A + Real.log d1 + 5 * Real.log d2 + 2 * Real.log d3) / Real.log x =
        7 / 16 * (Real.log A / Real.log x + Real.log d3 / Real.log x - Real.log d2 / Real.log x) +
        Real.log A / Real.log x + Real.log d1 / Real.log x +
        5 * (Real.log d2 / Real.log x) + 2 * (Real.log d3 / Real.log x) := by field_simp
    linarith

private lemma part_a_proof (x A vartheta : ℝ) (ps : List ℕ)
    (hx : 2 ≤ x) (hA1 : 1 ≤ A) (hAhi : A ≤ x ^ ((1 : ℝ) / 3))
    (hvlo : (1 / 2 : ℝ) ≤ vartheta) (hvhi : vartheta ≤ (5 / 8 : ℝ))
    (hAlo : x ^ ((5 * vartheta - 2 + (7 : ℝ) / 32) / 3) ≤ A)
    (hpair : ps.Pairwise (· ≥ ·)) (hp : ∀ p ∈ ps, 2 ≤ p)
    (hwf : ∀ i (hi : i < ps.length), ((ps.take i).prod : ℝ) * (ps[i] : ℝ) ^ 2 ≤ x ^ vartheta) :
    ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 * d2 = ps.prod ∧
      (d1 : ℝ) ≤ A ∧
      A ^ 2 * (d2 : ℝ) * (1 : ℝ) ^ 2 ≤ x ∧
      x ^ ((7 : ℝ) / 32) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 ≤ x ^ 2 ∧
      (A * (1 : ℝ) / (d2 : ℝ)) ^ ((7 : ℝ) / 16) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 ≤ x ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hApos : 0 < A := by linarith
  have hAB : A * (x ^ vartheta / A) = x ^ vartheta := by field_simp
  have hB1 : 1 ≤ x ^ vartheta / A := by
    rw [one_le_div hApos]
    exact hAhi.trans (rpow_le_rpow_of_le hx1 (by linarith))
  obtain ⟨d1, d2, hd1, hd2, hprod, h1, h2⟩ :=
    greedy_part_a_nat A (x ^ vartheta / A) hA1 hB1 ps hp (by rwa [hAB])
  refine ⟨d1, d2, hd1, hd2, hprod, ?_⟩
  let a := Real.log A / Real.log x
  let b1 := Real.log d1 / Real.log x
  let b2 := Real.log d2 / Real.log x
  have hdiv : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≤ v → Real.log u / Real.log x ≤ Real.log v / Real.log x :=
    fun hu hv h => (div_le_div_iff_of_pos_right hlogx).mpr (Real.log_le_log hu h)
  have hlog_rpow : ∀ t : ℝ, Real.log (x ^ t) / Real.log x = t := fun t => by
    rw [Real.log_rpow hxpos]; field_simp
  have ha_ge0 : 0 ≤ a := div_nonneg (Real.log_nonneg hA1) hlogx.le
  have ha_hi : a ≤ 1 / 3 := by
    simpa [a, hlog_rpow] using hdiv hApos (Real.rpow_pos_of_pos hxpos _) hAhi
  have ha_lo : (5 * vartheta - 2 + 7 / 32) / 3 ≤ a := by
    simpa [a, hlog_rpow] using hdiv (Real.rpow_pos_of_pos hxpos _) hApos hAlo
  have hb1 : b1 ≤ a := hdiv (by positivity) hApos h1
  have hb2 : b2 ≤ vartheta - a := by
    have := hdiv (by positivity) (by positivity) h2
    rw [Real.log_div (Real.rpow_pos_of_pos hxpos _).ne' hApos.ne', sub_div, hlog_rpow] at this
    exact this
  have hlog1 : Real.log (1 : ℕ) / Real.log x = 0 := by simp
  have hok := isDispOk_of_log (d3 := 1) hx hA1 hd1 hd2 le_rfl hb1
    (by simp only [hlog1]; linarith)
    (by simp only [hlog1]; linarith)
    (by simp only [hlog1]; linarith)
  simpa using hok

private lemma part_b_greedy (x A : ℝ) (ps : List ℕ)
    (hx : 2 ≤ x) (hA1 : 1 ≤ A)
    (ha_hi : Real.log A / Real.log x ≤ 149 / 448)
    (hpair : ps.Pairwise (· ≥ ·)) (hp : ∀ p ∈ ps, 2 ≤ p)
    (hwf : ∀ i (hi : i < ps.length), ((ps.take i).prod : ℝ) * (ps[i] : ℝ) ^ 2 ≤ x ^ ((249 : ℝ) / 448))
    (hpm : ∀ p ∈ ps, (p : ℝ) ≤ x ^ ((25 : ℝ) / 128)) :
    ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3 ∧ d1 * d2 * d3 = ps.prod ∧
      let a := Real.log A / Real.log x
      let b1 := Real.log d1 / Real.log x
      let b2 := Real.log d2 / Real.log x
      let b3 := Real.log d3 / Real.log x
      b1 ≤ a ∧ b2 ≤ 25 / 112 ∧ 2 * a + b2 + 2 * b3 ≤ 1 ∧
      (b2 + b3 = 0 ∨ a + b2 + b3 ≤ 249 / 448) ∧
      b1 + b2 + b3 ≤ 249 / 448 := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let lf : ℕ → ℝ := fun n => Real.log n / Real.log x
  let a := Real.log A / Real.log x
  have hlf_one : lf 1 = 0 := by simp [lf]
  have hlf_mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → lf (m * n) = lf m + lf n := by
    intro m n hm hn
    simp only [lf, Nat.cast_mul, Real.log_mul (by positivity : (m : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
    field_simp
  have hlf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ lf n := fun n hn =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogx.le
  have hlf_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → lf m ≤ lf n := fun m n hm hmn =>
    (div_le_div_iff_of_pos_right hlogx).mpr (Real.log_le_log (by positivity) (by exact_mod_cast hmn))
  have ha_ge0 : 0 ≤ a := div_nonneg (Real.log_nonneg hA1) hlogx.le
  have hpm_log : ∀ p ∈ ps, lf p ≤ 25 / 128 := by
    intro p hmem
    have hle := hpm p hmem
    have hp2 : 2 ≤ p := hp p hmem
    have := (div_le_div_iff_of_pos_right hlogx).mpr (Real.log_le_log (by positivity) hle)
    rw [Real.log_rpow hxpos] at this
    simpa [lf, mul_div_cancel_right₀ _ hlogx.ne'] using this
  have hwf_log : ∀ i (hi : i < ps.length), lf (ps.take i).prod + 2 * lf ps[i] ≤ 249 / 448 := by
    intro i hi
    have h1 := hwf i hi
    have htake_pos : 1 ≤ (ps.take i).prod := by
      have : ∀ q ∈ ps.take i, 1 ≤ q := fun q hq => by
        have := hp q (List.mem_of_mem_take hq); omega
      exact List.one_le_prod this
    have hp_pos : 1 ≤ ps[i] := by have := hp _ (List.getElem_mem hi); omega
    have h2 := (div_le_div_iff_of_pos_right hlogx).mpr (Real.log_le_log (by positivity) h1)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hxpos] at h2
    have hsp : (Real.log ((ps.take i).prod : ℝ) + ↑(2 : ℕ) * Real.log (ps[i] : ℝ)) / Real.log x =
        lf (ps.take i).prod + 2 * lf ps[i] := by simp only [lf]; push_cast; field_simp
    rw [hsp] at h2
    simpa [mul_div_cancel_right₀ _ hlogx.ne'] using h2
  have hsum_wf : ∀ k ≤ ps.length,
      ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3 ∧
        d1 * d2 * d3 = (ps.take k).prod ∧
        lf d1 ≤ a ∧ lf d2 ≤ 25 / 112 ∧ 2 * a + lf d2 + 2 * lf d3 ≤ 1 ∧
        (lf d2 + lf d3 = 0 ∨ a + lf d2 + lf d3 ≤ 249 / 448) ∧
        (lf d3 = 0 ∨ 25 / 224 ≤ lf d2) ∧
        (lf d2 = 0 ∨ ∀ h : k < ps.length, lf ps[k] ≤ lf d2) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, by simp,
        by rw [hlf_one]; exact ha_ge0,
        by rw [hlf_one]; norm_num,
        by rw [hlf_one]; linarith,
        Or.inl (by rw [hlf_one]; norm_num),
        Or.inl hlf_one,
        Or.inl hlf_one⟩
    | succ k ih =>
      obtain ⟨d1, d2, d3, h1, h2, h3, hprod, hb1, hb2, hb23, h4, h5, h6⟩ :=
        ih (Nat.le_of_succ_le hk)
      have htake : (ps.take (k + 1)).prod = (ps.take k).prod * ps[k] := by
        rw [List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
      have hpmem : ps[k] ∈ ps := List.getElem_mem hk
      have hp1 : 1 ≤ ps[k] := by have := hp _ hpmem; omega
      have hp_le : lf ps[k] ≤ 25 / 128 := hpm_log _ hpmem
      have hp_nonneg : 0 ≤ lf ps[k] := hlf_nonneg _ hp1
      have hsum_eq : lf d1 + lf d2 + lf d3 = lf (ps.take k).prod := by
        rw [← hprod, hlf_mul _ _ (Nat.mul_pos h1 h2) h3, hlf_mul _ _ h1 h2]
      have hwf_k : lf d1 + lf d2 + lf d3 + 2 * lf ps[k] ≤ 249 / 448 := by
        rw [hsum_eq]; exact hwf_log k hk
      have hd2_ge_next : ∀ hsucc : k + 1 < ps.length, lf ps[k + 1] ≤ lf ps[k] := by
        intro hsucc
        have := List.pairwise_iff_getElem.mp hpair k (k + 1) hk hsucc (Nat.lt_succ_self k)
        exact hlf_mono _ _ (by have := hp _ (List.getElem_mem hsucc); omega) this
      have hd2_ge_p : lf d2 = 0 ∨ lf ps[k] ≤ lf d2 := by
        rcases h6 with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (hge hk)
      by_cases c1 : lf d1 + lf ps[k] ≤ a
      · refine ⟨d1 * ps[k], d2, d3, Nat.mul_pos h1 hp1, h2, h3, ?_, ?_, hb2, hb23, h4, h5, ?_⟩
        · rw [htake, ← hprod]; ring
        · rw [hlf_mul _ _ h1 hp1]; exact c1
        · rcases hd2_ge_p with h0 | hge
          · exact Or.inl h0
          · exact Or.inr fun hs => (hd2_ge_next hs).trans hge
      · push Not at c1
        by_cases c2 : 2 * a + (lf d2 + lf ps[k]) + 2 * lf d3 ≤ 1 ∧ lf d2 + lf ps[k] ≤ 25 / 112
        · refine ⟨d1, d2 * ps[k], d3, h1, Nat.mul_pos h2 hp1, h3, ?_, hb1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htake, ← hprod]; ring
          · rw [hlf_mul _ _ h2 hp1]; exact c2.2
          · rw [hlf_mul _ _ h2 hp1]; exact c2.1
          · right; rw [hlf_mul _ _ h2 hp1]; linarith
          · rcases h5 with h0 | hge
            · exact Or.inl h0
            · right; rw [hlf_mul _ _ h2 hp1]; linarith
          · right; intro hs; rw [hlf_mul _ _ h2 hp1]
            linarith [hlf_nonneg _ h2, hd2_ge_next hs]
        · have hd2_min : 25 / 224 ≤ lf d2 := by
            rcases h5 with hd30 | hge
            · rw [not_and_or] at c2
              rcases c2 with c2a | c2b
              · push Not at c2a
                have hgt : 1 < 2 * a + (lf d2 + lf ps[k]) := by linarith
                have hlt : lf d2 + lf ps[k] < 50 / 448 := by linarith
                linarith
              · push Not at c2b
                rcases hd2_ge_p with hd20 | hle
                · linarith
                · linarith
            · exact hge
          refine ⟨d1, d2, d3 * ps[k], h1, h2, Nat.mul_pos h3 hp1, ?_, hb1, hb2, ?_, ?_, Or.inr hd2_min, ?_⟩
          · rw [htake, ← hprod]; ring
          · rw [hlf_mul _ _ h3 hp1]; linarith
          · right; rw [hlf_mul _ _ h3 hp1]; linarith
          · rcases hd2_ge_p with h0 | hge
            · exact Or.inl h0
            · exact Or.inr fun hs => (hd2_ge_next hs).trans hge
  obtain ⟨d1, d2, d3, h1, h2, h3, hprod, hb1, hb2, hb23, h4, _, _⟩ := hsum_wf ps.length le_rfl
  refine ⟨d1, d2, d3, h1, h2, h3, by simpa using hprod, hb1, hb2, hb23, h4, ?_⟩
  have hsum_prod : lf d1 + lf d2 + lf d3 = lf ps.prod := by
    have hp' : d1 * d2 * d3 = ps.prod := by simpa using hprod
    rw [← hp', hlf_mul _ _ (Nat.mul_pos h1 h2) h3, hlf_mul _ _ h1 h2]
  rw [hsum_prod]
  rcases hlen : ps.length with _ | m
  · have : ps = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; simp [lf]; norm_num
  · have hm : m < ps.length := by omega
    have htake : ps.prod = (ps.take m).prod * ps[m] := by
      have h1 : ps.take (m + 1) = ps := List.take_of_length_le (by omega)
      have h2 := congrArg List.prod (h1.symm.trans (List.take_succ_eq_append_getElem hm))
      rw [List.prod_append, List.prod_singleton] at h2
      exact h2
    have htake_pos : 1 ≤ (ps.take m).prod := List.one_le_prod fun q hq => by
      have := hp q (List.mem_of_mem_take hq); omega
    have hp_pos : 1 ≤ ps[m] := by have := hp _ (List.getElem_mem hm); omega
    have hwf_m := hwf_log m hm
    rw [htake, hlf_mul _ _ htake_pos hp_pos]
    linarith [hlf_nonneg _ hp_pos]

private lemma part_c_proof (D : ℝ) (q : ℕ) (cs : List ℕ)
    (hD : 0 < D) (hq : 2 ≤ q) (hcs : ∀ p ∈ cs, p ≤ q) :
    ((cs.Pairwise (· ≥ ·) ∧ (∀ p ∈ cs, 2 ≤ p) ∧
      ∀ i (hi : i < cs.length), Even i → ((cs.take i).prod : ℝ) * (cs[i] : ℝ) ^ 3 < D / (q : ℝ)) ∧
      (q : ℝ) ^ 2 < D) ↔
    ((q :: cs).Pairwise (· ≥ ·) ∧ (∀ p ∈ q :: cs, 2 ≤ p) ∧
      (∀ h0 : 0 < (q :: cs).length, ((q :: cs)[0] : ℝ) ^ 2 < D) ∧
      ∀ i (hi : i < (q :: cs).length), Odd i →
        (((q :: cs).take i).prod : ℝ) * ((q :: cs)[i] : ℝ) ^ 3 < D) := by
  have hqpos : (0 : ℝ) < q := by positivity
  constructor
  · rintro ⟨⟨hpair, hge2, hcond⟩, hq2⟩
    refine ⟨List.pairwise_cons.mpr ⟨hcs, hpair⟩, ?_, fun _ => hq2, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hq
      · exact hge2 p hp'
    · intro i hi hodd
      cases i with
      | zero => exact absurd hodd (by decide)
      | succ j =>
        have hj : j < cs.length := by simpa using hi
        have heven : Even j := by
          rw [Nat.even_iff]; rw [Nat.odd_iff] at hodd; omega
        have hc := hcond j hj heven
        rw [lt_div_iff₀ hqpos] at hc
        simpa [List.take_succ_cons, List.prod_cons, mul_assoc, mul_left_comm, mul_comm] using hc
  · rintro ⟨hpair, hge2, h0, hcond⟩
    have hpair' := (List.pairwise_cons.mp hpair).2
    refine ⟨⟨hpair', fun p hp => hge2 p (List.mem_cons_of_mem q hp), ?_⟩, h0 (by simp)⟩
    intro j hj heven
    have hodd : Odd (j + 1) := heven.add_one
    have hc := hcond (j + 1) (by simpa using hj) hodd
    rw [lt_div_iff₀ hqpos]
    simpa [List.take_succ_cons, List.prod_cons, mul_assoc, mul_left_comm, mul_comm] using hc

theorem Conjectures.Goldbach.RoughS0LichtmanFactorizationAndPascadiGreedyCore : (by
  classical
  exact
    let isWellFact (D : ℝ) (ps : List ℕ) : Prop :=
      ps.Pairwise (· ≥ ·) ∧ (∀ p ∈ ps, 2 ≤ p) ∧
      ∀ i (hi : i < ps.length), ((ps.take i).prod : ℝ) * (ps[i] : ℝ) ^ 2 ≤ D
    let isDispOk (x A : ℝ) (d1 d2 d3 : ℕ) : Prop :=
      (d1 : ℝ) ≤ A ∧
      A ^ 2 * (d2 : ℝ) * (d3 : ℝ) ^ 2 ≤ x ∧
      x ^ ((7 : ℝ) / 32) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (d3 : ℝ) ^ 2 ≤ x ^ 2 ∧
      (A * (d3 : ℝ) / (d2 : ℝ)) ^ ((7 : ℝ) / 16) * A * (d1 : ℝ) * (d2 : ℝ) ^ 5 * (d3 : ℝ) ^ 2 ≤ x ^ 2
    (∀ (x A vartheta : ℝ) (ps : List ℕ),
      2 ≤ x → 1 ≤ A → A ≤ x ^ ((1 : ℝ) / 3) →
      (1 / 2 : ℝ) ≤ vartheta → vartheta ≤ (5 / 8 : ℝ) →
      x ^ ((5 * vartheta - 2 + (7 : ℝ) / 32) / 3) ≤ A →
      isWellFact (x ^ vartheta) ps →
      ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 * d2 = ps.prod ∧ isDispOk x A d1 d2 1) ∧
    (∀ (x A : ℝ) (ps : List ℕ),
      2 ≤ x → 1 ≤ A → A ≤ x ^ ((1 : ℝ) / 3) →
      isWellFact (x ^ ((249 : ℝ) / 448)) ps →
      (∀ p ∈ ps, (p : ℝ) ≤ x ^ ((25 : ℝ) / 128)) →
      ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3 ∧
        d1 * d2 * d3 = ps.prod ∧ isDispOk x A d1 d2 d3) ∧
    (∀ (D : ℝ) (q : ℕ) (cs : List ℕ),
      0 < D → 2 ≤ q → (∀ p ∈ cs, p ≤ q) →
      let isDPlus (B : ℝ) (ls : List ℕ) : Prop :=
        ls.Pairwise (· ≥ ·) ∧ (∀ p ∈ ls, 2 ≤ p) ∧
        ∀ i (hi : i < ls.length), Even i → ((ls.take i).prod : ℝ) * (ls[i] : ℝ) ^ 3 < B
      let isDMinus (B : ℝ) (ls : List ℕ) : Prop :=
        ls.Pairwise (· ≥ ·) ∧ (∀ p ∈ ls, 2 ≤ p) ∧
        (∀ h0 : 0 < ls.length, (ls[0] : ℝ) ^ 2 < B) ∧
        ∀ i (hi : i < ls.length), Odd i → ((ls.take i).prod : ℝ) * (ls[i] : ℝ) ^ 3 < B
      ((isDPlus (D / (q : ℝ)) cs ∧ (q : ℝ) ^ 2 < D) ↔ isDMinus D (q :: cs)))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x A vartheta ps hx hA1 hAhi hvlo hvhi hAlo ⟨hpair, hp, hwf⟩
    exact part_a_proof x A vartheta ps hx hA1 hAhi hvlo hvhi hAlo hpair hp hwf
  · intro x A ps hx hA1 hAhi ⟨hpair, hp, hwf⟩ hpm
    have hxpos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hApos : 0 < A := by linarith
    by_cases hbig : x ^ ((149 : ℝ) / 448) ≤ A
    · have hAlo : x ^ ((5 * ((249 : ℝ) / 448) - 2 + (7 : ℝ) / 32) / 3) ≤ A := by
        have : (5 * ((249 : ℝ) / 448) - 2 + (7 : ℝ) / 32) / 3 = (149 : ℝ) / 448 := by norm_num
        rwa [this]
      obtain ⟨d1, d2, h1, h2, hprod, hok⟩ :=
        part_a_proof x A (249 / 448) ps hx hA1 hAhi (by norm_num) (by norm_num) hAlo hpair hp hwf
      exact ⟨d1, d2, 1, h1, h2, le_rfl, by simpa using hprod, hok⟩
    · push Not at hbig
      have ha_hi : Real.log A / Real.log x ≤ 149 / 448 := by
        have := (div_le_div_iff_of_pos_right hlogx).mpr (Real.log_le_log hApos hbig.le)
        rw [Real.log_rpow hxpos] at this
        simpa [mul_div_cancel_right₀ _ hlogx.ne'] using this
      obtain ⟨d1, d2, d3, h1, h2, h3, hprod, hb1, hb2, hb23, h4, hsum⟩ :=
        part_b_greedy x A ps hx hA1 ha_hi hpair hp hwf hpm
      refine ⟨d1, d2, d3, h1, h2, h3, hprod, ?_⟩
      have ha_ge0 : 0 ≤ Real.log A / Real.log x := div_nonneg (Real.log_nonneg hA1) hlogx.le
      have hb1_ge0 : 0 ≤ Real.log d1 / Real.log x :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast h1)) hlogx.le
      have hb2_ge0 : 0 ≤ Real.log d2 / Real.log x :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast h2)) hlogx.le
      have hb3_ge0 : 0 ≤ Real.log d3 / Real.log x :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast h3)) hlogx.le
      refine isDispOk_of_log hx hA1 h1 h2 h3 hb1 hb23 ?_ ?_
      · rcases h4 with h0 | hle <;> linarith
      · rcases h4 with h0 | hle <;> linarith
  · intro D q cs hD hq hcs
    exact part_c_proof D q cs hD hq hcs
