import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

private theorem ws_meas (n U R : ℕ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / ((q : ℝ) * (n : ℝ))} := by
  have h : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / ((q : ℝ) * (n : ℝ))} =
      ⋃ q : ℕ, ⋃ a : ℕ,
        {t : ℝ | 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ Nat.Coprime a q} ∩
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / ((q : ℝ) * (n : ℝ))} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩; exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨q, a, h1, h2, h3, h4, h5⟩
  rw [h]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))

private theorem ws_pow (k : ℕ) (hk : 40 ≤ k) : k ^ 6 + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h10 : (m + 1) * 10 ≤ 11 * m := by omega
    have hpow : ((m + 1) * 10) ^ 6 ≤ (11 * m) ^ 6 := Nat.pow_le_pow_left h10 6
    have h1 : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
      have h11 : (11 : ℕ) ^ 6 ≤ 2 * 10 ^ 6 := by norm_num
      have hA : (m + 1) ^ 6 * 10 ^ 6 ≤ (11 ^ 6) * m ^ 6 := by
        simpa [mul_pow] using hpow
      have hB : (11 ^ 6) * m ^ 6 ≤ (2 * 10 ^ 6) * m ^ 6 := Nat.mul_le_mul_right _ h11
      have hC : (m + 1) ^ 6 * 10 ^ 6 ≤ (2 * m ^ 6) * 10 ^ 6 := by
        calc (m + 1) ^ 6 * 10 ^ 6 ≤ 11 ^ 6 * m ^ 6 := hA
          _ ≤ (2 * 10 ^ 6) * m ^ 6 := hB
          _ = (2 * m ^ 6) * 10 ^ 6 := by ring
      exact Nat.le_of_mul_le_mul_right hC (by norm_num)
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private theorem ws_q_le (n : ℕ) (hn : 2 ^ 40 ≤ n) :
    (Nat.log 2 (n + 2)) ^ 2 ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  have hl : 40 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hp := ws_pow _ hl
  have hq : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h6 : (Nat.log 2 (n + 2)) ^ 6 ≤ n := by omega
  apply Nat.le_floor
  have h6' : (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) := by
    have : (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) ^ 3 = (((Nat.log 2 (n + 2)) ^ 6 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]; exact_mod_cast h6
  have h0 : (0 : ℝ) ≤ (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ)
      = ((((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h6' (by norm_num)

theorem Conjectures.Goldbach.WideSignedUnconditional :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => wideArcs n \ arcs n) := by
  intro w E S Q arcs f Q₁ H wideArcs _lowWideArcs _lowPart _remainder _inner J floor e he
  obtain ⟨N₀, hN₀⟩ := Conjectures.Goldbach.FrontierGrhMediumZones LFunction_eq_zero_re e he
  refine ⟨max N₀ (2 ^ 40), fun n hn hEv => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn40 : 2 ^ 40 ≤ n := le_trans (le_max_right _ _) hn
  have hbase := hN₀ n hn0 hEv
  have hQQ₁ : Q n ≤ Q₁ n := ws_q_le n hn40
  have hQ₁pos : 1 ≤ Q₁ n := by
    have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have : 1 ≤ Q n := by dsimp [Q]; nlinarith
    omega
  have hQH : Q n ≤ H n := by dsimp [H]; nlinarith
  let midArcs : Set ℝ := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
  have hAM : arcs n ⊆ midArcs := by
    rintro t ⟨q, a, h1, h2, h3, h4, h5⟩
    exact ⟨q, a, h1, le_trans h2 hQQ₁, h3, h4, h5⟩
  have hMW : midArcs ⊆ wideArcs n := by
    rintro t ⟨q, a, h1, h2, h3, h4, h5⟩
    refine ⟨q, a, h1, h2, h3, h4, le_trans h5 ?_⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hQH) (by positivity)
  have hcont : Continuous (f n) := by simp only [f, S, E]; fun_prop
  have hint : MeasureTheory.IntegrableOn (f n) (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
    (hcont.intervalIntegrable (0 : ℝ) 1).1
  have hm1 : MeasurableSet (midArcs \ arcs n) := (ws_meas n (Q₁ n) (Q n)).diff (ws_meas n (Q n) (Q n))
  have hm2 : MeasurableSet (wideArcs n \ midArcs) := (ws_meas n (Q₁ n) (H n)).diff (ws_meas n (Q₁ n) (Q n))
  have hi1 : IntervalIntegrable (fun t => (midArcs \ arcs n).indicator (f n) t) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.indicator hm1)
  have hi2 : IntervalIntegrable (fun t => (wideArcs n \ midArcs).indicator (f n) t) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.indicator hm2)
  have hsplit : (intervalIntegral (fun t => (midArcs \ arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume) +
      (intervalIntegral (fun t => (wideArcs n \ midArcs).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume) =
      intervalIntegral (fun t => (wideArcs n \ arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ha : t ∈ arcs n
    · have hm : t ∈ midArcs := hAM ha
      simp [ha, hm]
    · by_cases hm : t ∈ midArcs
      · have hw : t ∈ wideArcs n := hMW hm
        simp [ha, hm, hw]
      · by_cases hw : t ∈ wideArcs n
        · simp [ha, hm, hw]
        · simp [ha, hm, hw]
  change -(e * (n : ℝ)) ≤
      ((intervalIntegral (fun t => (midArcs \ arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume) +
       (intervalIntegral (fun t => (wideArcs n \ midArcs).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume)).re at hbase
  rw [hsplit] at hbase
  exact hbase
