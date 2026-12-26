import Mathlib

theorem partOde1 : (∀ (N z Qmax n : ℕ),
      2 ≤ N → 2 ≤ z → z < Qmax → Qmax < N →
      N < n → n ≤ 2 * N → 2 * N ≤ z ^ 2 * Qmax →
      Squarefree n → (∀ p ∈ n.primeFactors, z ≤ p) →
      let P := n.primeFactors
      let Wlog : ℝ := 1 - (∑ p ∈ P.filter (fun p => p ≤ Qmax), Real.log (p : ℝ)) / Real.log (N : ℝ)
      (n.Prime → Wlog = 1) ∧
      (P.card = 2 → (∀ p ∈ P, p ≤ Qmax) → Wlog < 0) ∧
      (3 ≤ P.card → Wlog < 0)) := by
  intro N z Qmax n hN hz _ hQ hn hn' hbound hsf hmin P Wlog
  have hp : ∏ p ∈ P, p = n := Nat.prod_primeFactors_of_squarefree hsf
  have hall (h : ∀ p ∈ P, p ≤ Qmax) : Wlog < 0 := by
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hpos : 0 < (N : ℝ) := by positivity
    have hlt := Real.log_lt_log hpos (show (N : ℝ) < n by exact_mod_cast hn)
    have hs : ∑ p ∈ P, Real.log (p : ℝ) = Real.log n := by
      rw [← Real.log_prod (f := fun p : ℕ => (p : ℝ)) (s := P)
        (fun p h => by exact_mod_cast (show p ≠ 0 by have := hmin p h; omega)),
        ← Nat.cast_prod, hp]
    unfold Wlog
    rw [Finset.filter_true_of_mem h, hs, sub_neg, one_lt_div hlog]
    exact hlt
  refine ⟨?_, fun _ h => hall h, ?_⟩
  · intro h
    simp [Wlog, P, h.primeFactors, Finset.filter_singleton, show ¬ n ≤ Qmax by omega]
  · intro hc
    apply hall
    intro p h
    have hcard : 2 ≤ (P.erase p).card := by rw [Finset.card_erase_of_mem h]; omega
    have hpow : z ^ 2 ≤ ∏ q ∈ P.erase p, q := by
      refine le_trans (Nat.pow_le_pow_right (by omega : 0 < z) hcard) ?_
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun q hq => hmin q (Finset.mem_of_mem_erase hq)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < z ^ 2)
    calc
      z ^ 2 * p ≤ (∏ q ∈ P.erase p, q) * p := Nat.mul_le_mul_right _ hpow
      _ = n := (Finset.prod_erase_mul _ _ h).trans hp
      _ ≤ _ := hn'.trans hbound

theorem partOde2 : (∀ (z q1 q2 d1 d2 : ℕ),
      q1.Prime → q2.Prime → z ≤ q1 → z ≤ q2 →
      d1 ≠ 0 → d2 ≠ 0 →
      (∀ p ∈ d1.primeFactors, p < z) →
      (∀ p ∈ d2.primeFactors, p < z) →
      q1 * d1 = q2 * d2 →
      q1 = q2 ∧ d1 = d2 ∧ Nat.Coprime q1 d1) := by
  intro z q1 q2 d1 d2 h1 h2 hz1 _ hd1 hd2 hs1 hs2 he
  have hn (d : ℕ) (hd : d ≠ 0) (hs : ∀ p ∈ d.primeFactors, p < z) : ¬ q1 ∣ d :=
    fun h => (not_lt_of_ge hz1) (hs q1 (Nat.mem_primeFactors.mpr ⟨h1, h, hd⟩))
  have hdiv : q1 ∣ q2 * d2 := he ▸ dvd_mul_right q1 d1
  have heq := (Nat.prime_dvd_prime_iff_eq h1 h2).mp
    ((h1.dvd_mul.mp hdiv).resolve_right (hn d2 hd2 hs2))
  subst q2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left h1.pos he, h1.coprime_iff_not_dvd.mpr (hn d1 hd1 hs1)⟩

theorem partOde3 : (∀ (F : ℝ → ℝ) (v η : ℝ),
      ContinuousOn F (Set.Ici (1 : ℝ)) →
      (∀ u ∈ Set.Ici (1 : ℝ), 0 ≤ F u) →
      (∀ u ∈ Set.Icc (1 : ℝ) 3, F u = 2 / u) →
      4 ≤ v → 0 < η → η < 1 / v →
      2 * Real.log (2 - v * η) ≤
        (1 / (1 - η)) * (∫ u in (1 : ℝ)..(v * (1 - η) - 1), F u) -
        (∫ u in (2 - v * η)..(v * (1 - η) - 1), F u)) := by
  intro F v η hc hn he hv hη hηv
  have h1 := (lt_div_iff₀ (by linarith : 0 < v)).mp hηv
  have h2 : 0 < v * η := mul_pos (by linarith) hη
  have ha : 1 ≤ 2 - v * η := by nlinarith
  have hb : 2 - v * η ≤ v * (1 - η) - 1 := by linarith
  have h3 : 0 < 1 - η := by nlinarith
  have hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable F MeasureTheory.volume a b := by
    intro a b h g
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [Set.uIcc_of_le g]
    exact fun x hx => h.trans hx.1
  have eq : (∫ u in (1:ℝ)..(2-v*η), F u) = 2 * Real.log (2-v*η) := by
    have h := integral_one_div_of_pos (by norm_num : (0:ℝ)<1) (by linarith : 0<2-v*η)
    rw [div_one] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha]
    intro x hx
    rw [he x ⟨hx.1,by linarith [hx.2]⟩]
    ring
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi 1 _ le_rfl ha) (hi _ _ ha hb)
  have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := F) (ha.trans hb)
    (fun x hx => hn x hx.1)
  have hle : 1 ≤ 1 / (1 - η) := (le_div_iff₀ h3).mpr (by linarith)
  linarith only [e,eq,mul_le_mul_of_nonneg_right hle hnn]

theorem partOde4 : (∀ (θ ε : ℝ),
      3 / 4 < θ → θ ≤ 1 → 0 < ε → ε < (4 * θ - 3) / 2 →
      let β : ℝ := 2 * (1 - θ) + ε
      let v : ℝ := (1 - θ + (3 / 4) * ε)⁻¹
      0 < β ∧ β < 1 / 2 ∧ β < 2 / v ∧ 1 < v * (θ - 1 + β) ∧ 2 ≤ θ * v) := by
  intro θ ε l u h he
  dsimp only
  have hp : 0 < 1 - θ + 3 / 4 * ε := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [div_inv_eq_mul]
    linarith
  · rw [inv_mul_eq_div, lt_div_iff₀ hp]
    linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hp]
    linarith

theorem Conjectures.Goldbach.RoughS0EhLogWeightOdeTelescopeCore : (by
  classical
  exact
    (∀ (N z Qmax n : ℕ),
      2 ≤ N → 2 ≤ z → z < Qmax → Qmax < N →
      N < n → n ≤ 2 * N → 2 * N ≤ z ^ 2 * Qmax →
      Squarefree n → (∀ p ∈ n.primeFactors, z ≤ p) →
      let P := n.primeFactors
      let Wlog : ℝ := 1 - (∑ p ∈ P.filter (fun p => p ≤ Qmax), Real.log (p : ℝ)) / Real.log (N : ℝ)
      (n.Prime → Wlog = 1) ∧
      (P.card = 2 → (∀ p ∈ P, p ≤ Qmax) → Wlog < 0) ∧
      (3 ≤ P.card → Wlog < 0)) ∧
    (∀ (z q1 q2 d1 d2 : ℕ),
      q1.Prime → q2.Prime → z ≤ q1 → z ≤ q2 →
      d1 ≠ 0 → d2 ≠ 0 →
      (∀ p ∈ d1.primeFactors, p < z) →
      (∀ p ∈ d2.primeFactors, p < z) →
      q1 * d1 = q2 * d2 →
      q1 = q2 ∧ d1 = d2 ∧ Nat.Coprime q1 d1) ∧
    (∀ (F : ℝ → ℝ) (v η : ℝ),
      ContinuousOn F (Set.Ici (1 : ℝ)) →
      (∀ u ∈ Set.Ici (1 : ℝ), 0 ≤ F u) →
      (∀ u ∈ Set.Icc (1 : ℝ) 3, F u = 2 / u) →
      4 ≤ v → 0 < η → η < 1 / v →
      2 * Real.log (2 - v * η) ≤
        (1 / (1 - η)) * (∫ u in (1 : ℝ)..(v * (1 - η) - 1), F u) -
        (∫ u in (2 - v * η)..(v * (1 - η) - 1), F u)) ∧
    (∀ (θ ε : ℝ),
      3 / 4 < θ → θ ≤ 1 → 0 < ε → ε < (4 * θ - 3) / 2 →
      let β : ℝ := 2 * (1 - θ) + ε
      let v : ℝ := (1 - θ + (3 / 4) * ε)⁻¹
      0 < β ∧ β < 1 / 2 ∧ β < 2 / v ∧ 1 < v * (θ - 1 + β) ∧ 2 ≤ θ * v)) := by
  exact ⟨partOde1, partOde2, partOde3, partOde4⟩
