import Mathlib

theorem Conjectures.Goldbach.RoughS0CrtBandSeparationAndDefectFloorCore : (by
  classical
  exact
    (∀ (c γ η w0 : ℝ) (k0 m0 : ℕ),
      0 < c → 1 < γ → 0 < η → η < 1 → 0 < w0 → 1 ≤ k0 →
      1 + 2 * c / η ≤ γ ^ k0 →
      2 * c * (∑ i ∈ Finset.range m0, w0 * γ ^ i) ≤
        η * (∑ r ∈ Finset.range k0, w0 * γ ^ (m0 + r))) ∧
    (∀ (k0 : ℕ) (p : Fin k0 → ℕ) (h : Fin k0 → ℤ),
      (∀ i, (p i).Prime) → Function.Injective p →
      let Q : ℕ := ∏ i : Fin k0, p i
      ∃ hstar : ℤ, 0 ≤ hstar ∧ hstar < (Q : ℤ) ∧
        (∀ i : Fin k0, (p i : ℤ) ∣ (hstar - h i)) ∧
        (∀ h2 : ℤ, 0 ≤ h2 → h2 < (Q : ℤ) →
          (∀ i : Fin k0, (p i : ℤ) ∣ (h2 - h i)) → h2 = hstar)) ∧
    (∀ (E cR L R : ℝ) (J : ℕ),
      0 < E → 0 < cR → 1 < L → 0 < R → 1 ≤ J →
      cR * (J : ℝ) ≤ R → R * L ^ (2 * E) ≤ (J : ℝ) + 1 →
      L ^ (2 * E) ≤ 2 / cR) ∧
    (∀ (δ0 δ R : ℝ),
      0 < δ0 → δ0 < 1 → 0 < δ → δ < Real.exp 1 / 2 → 0 < R →
      1 ≤ 2 * R * δ * δ0 → R ≤ Real.log (1 / δ0) → False)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: geometric band separation
    intro c γ η w0 k0 m0 hc hγ hη _hη1 hw0 _hk0 hgap
    have hγne : γ ≠ 1 := ne_of_gt hγ
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hsum1 : ∑ i ∈ Finset.range m0, w0 * γ ^ i = w0 * ((γ ^ m0 - 1) / (γ - 1)) := by
      rw [← Finset.mul_sum, geom_sum_eq hγne]
    have hsum2 : ∑ r ∈ Finset.range k0, w0 * γ ^ (m0 + r) =
        w0 * γ ^ m0 * ((γ ^ k0 - 1) / (γ - 1)) := by
      have : ∑ r ∈ Finset.range k0, w0 * γ ^ (m0 + r) =
          w0 * γ ^ m0 * ∑ r ∈ Finset.range k0, γ ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add, mul_assoc]
      rw [this, geom_sum_eq hγne]
    rw [hsum1, hsum2]
    have hgap' : 2 * c ≤ η * (γ ^ k0 - 1) := by
      have h1 : 2 * c / η ≤ γ ^ k0 - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hη)
      have h3 : η * (2 * c / η) = 2 * c := mul_div_cancel₀ _ (ne_of_gt hη)
      linarith
    have hpow_nonneg : 0 ≤ γ ^ m0 := by positivity
    have hstep1 : 2 * c * (γ ^ m0 - 1) ≤ 2 * c * γ ^ m0 := by nlinarith
    have hstep2 : 2 * c * γ ^ m0 ≤ η * γ ^ m0 * (γ ^ k0 - 1) := by nlinarith
    have hnum : 2 * c * w0 * (γ ^ m0 - 1) ≤ η * w0 * γ ^ m0 * (γ ^ k0 - 1) := by nlinarith
    have hdiv : 2 * c * w0 * (γ ^ m0 - 1) / (γ - 1) ≤
        η * w0 * γ ^ m0 * (γ ^ k0 - 1) / (γ - 1) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hγ1)
    linarith [show 2 * c * (w0 * ((γ ^ m0 - 1) / (γ - 1))) =
        2 * c * w0 * (γ ^ m0 - 1) / (γ - 1) by ring,
      show η * (w0 * γ ^ m0 * ((γ ^ k0 - 1) / (γ - 1))) =
        η * w0 * γ ^ m0 * (γ ^ k0 - 1) / (γ - 1) by ring]
  · -- Part 2: CRT existence and uniqueness
    intro k0 p h hp hinj
    dsimp only
    set Q : ℕ := ∏ i : Fin k0, p i with hQdef
    have hcop_prod : ∀ (a : Fin k0) (s : Finset (Fin k0)), a ∉ s →
        Nat.Coprime (p a) (∏ i ∈ s, p i) := by
      intro a s ha
      exact Nat.Coprime.prod_right fun i hi =>
        (Nat.coprime_primes (hp a) (hp i)).mpr fun heq => ha (hinj heq ▸ hi)
    have hex : ∀ s : Finset (Fin k0), ∃ x : ℤ, ∀ i ∈ s, (p i : ℤ) ∣ (x - h i) := by
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨x, hx⟩ := ih
        set M : ℕ := ∏ i ∈ s, p i
        have hcop : Nat.Coprime (p a) M := hcop_prod a s ha
        have hg : Int.gcd (p a : ℤ) (M : ℤ) = 1 := by exact_mod_cast hcop
        have hbez : (1 : ℤ) = (p a : ℤ) * Int.gcdA (p a : ℤ) (M : ℤ) +
            (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ) := by
          simpa [hg] using Int.gcd_eq_gcd_ab (p a : ℤ) (M : ℤ)
        refine ⟨x + (h a - x) * (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ), ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · refine ⟨(x - h i) * Int.gcdA (p i : ℤ) (M : ℤ), ?_⟩
          linear_combination (x - h i) * hbez
        · have hpi_M : (p i : ℤ) ∣ (M : ℤ) := by
            exact_mod_cast Finset.dvd_prod_of_mem p his
          have h1 : (p i : ℤ) ∣ (x - h i) := hx i his
          have h2 : (p i : ℤ) ∣ (h a - x) * (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ) := by
            rcases hpi_M with ⟨t, ht⟩
            exact ⟨(h a - x) * t * Int.gcdB (p a : ℤ) (M : ℤ), by rw [ht]; ring⟩
          rw [show x + (h a - x) * (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ) - h i =
            (x - h i) + (h a - x) * (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ) by ring]
          exact dvd_add h1 h2
    have hprod_dvd : ∀ (s : Finset (Fin k0)) (d : ℤ),
        (∀ i ∈ s, (p i : ℤ) ∣ d) → ((∏ i ∈ s, p i : ℕ) : ℤ) ∣ d := by
      intro s d hd
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.cast_mul]
        have hpa : (p a : ℤ) ∣ d := hd a (Finset.mem_insert_self a s)
        have hM : ((∏ i ∈ s, p i : ℕ) : ℤ) ∣ d :=
          ih fun i hi => hd i (Finset.mem_insert_of_mem hi)
        rcases hpa with ⟨u, hu⟩
        rcases hM with ⟨v, hv⟩
        set M : ℕ := ∏ i ∈ s, p i
        have hg : Int.gcd (p a : ℤ) (M : ℤ) = 1 := by exact_mod_cast hcop_prod a s ha
        have hbez : (1 : ℤ) = (p a : ℤ) * Int.gcdA (p a : ℤ) (M : ℤ) +
            (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ) := by
          simpa [hg] using Int.gcd_eq_gcd_ab (p a : ℤ) (M : ℤ)
        refine ⟨v * Int.gcdA (p a : ℤ) (M : ℤ) + u * Int.gcdB (p a : ℤ) (M : ℤ), ?_⟩
        linear_combination d * hbez + (p a : ℤ) * Int.gcdA (p a : ℤ) (M : ℤ) * hv +
          (M : ℤ) * Int.gcdB (p a : ℤ) (M : ℤ) * hu
    obtain ⟨x, hx⟩ := hex Finset.univ
    have hQpos : (0 : ℤ) < (Q : ℤ) := by
      exact_mod_cast Finset.prod_pos fun i _ => (hp i).pos
    refine ⟨x % (Q : ℤ), Int.emod_nonneg x (ne_of_gt hQpos), Int.emod_lt_of_pos x hQpos, ?_, ?_⟩
    · intro i
      have h1 : (p i : ℤ) ∣ (x - h i) := hx i (Finset.mem_univ i)
      have h2 : (p i : ℤ) ∣ (Q : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      have h3 : (p i : ℤ) ∣ (Q : ℤ) * (x / (Q : ℤ)) := dvd_mul_of_dvd_left h2 _
      have heq : x % (Q : ℤ) - h i = (x - h i) - (Q : ℤ) * (x / (Q : ℤ)) := by
        linarith [Int.mul_ediv_add_emod x (Q : ℤ)]
      rw [heq]
      exact dvd_sub h1 h3
    · intro h2 h2lo h2hi hh2
      have hdvd : (Q : ℤ) ∣ (h2 - x % (Q : ℤ)) := by
        apply hprod_dvd Finset.univ
        intro i _
        have h1 : (p i : ℤ) ∣ (h2 - h i) := hh2 i
        have h2' : (p i : ℤ) ∣ (x % (Q : ℤ) - h i) := by
          have hx' : (p i : ℤ) ∣ (x - h i) := hx i (Finset.mem_univ i)
          have hQ' : (p i : ℤ) ∣ (Q : ℤ) := by
            exact_mod_cast Finset.dvd_prod_of_mem p (Finset.mem_univ i)
          have heq : x % (Q : ℤ) - h i = (x - h i) - (Q : ℤ) * (x / (Q : ℤ)) := by
            linarith [Int.mul_ediv_add_emod x (Q : ℤ)]
          rw [heq]
          exact dvd_sub hx' (dvd_mul_of_dvd_left hQ' _)
        have hsub : h2 - x % (Q : ℤ) = (h2 - h i) - (x % (Q : ℤ) - h i) := by ring
        rw [hsub]
        exact dvd_sub h1 h2'
      rcases hdvd with ⟨k, hk⟩
      have hlo : -(Q : ℤ) < h2 - x % (Q : ℤ) := by
        linarith [Int.emod_lt_of_pos x hQpos]
      have hhi : h2 - x % (Q : ℤ) < (Q : ℤ) := by
        linarith [Int.emod_nonneg x (ne_of_gt hQpos)]
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      linarith
  · -- Part 3: elementary power bound
    intro E cR L R J _hE hcR hL _hR hJ hlo hhi
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hJpos : (0 : ℝ) < (J : ℝ) := by linarith
    have hLpos : 0 < L ^ (2 * E) := Real.rpow_pos_of_pos (by linarith) _
    have hmul : cR * (J : ℝ) * L ^ (2 * E) ≤ 2 * (J : ℝ) := by nlinarith
    have hdiv : cR * L ^ (2 * E) ≤ 2 := by nlinarith
    exact (le_div_iff₀ hcR).mpr (by linarith)
  · -- Part 4: defect floor contradiction
    intro δ0 δ R hδ0 _hδ01 hδ hδhi _hR hlo hhi
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 / δ0) / Real.exp 1 by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    have h1 : Real.log (1 / δ0) ≤ (1 / δ0) / Real.exp 1 := by linarith
    have h2 : δ0 * Real.log (1 / δ0) ≤ 1 / Real.exp 1 := by
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ0)
      field_simp at hm ⊢
      linarith
    have h3 : 2 * R * δ * δ0 ≤ 2 * δ * (δ0 * Real.log (1 / δ0)) := by nlinarith
    have h4 : 2 * δ * (δ0 * Real.log (1 / δ0)) ≤ 2 * δ * (1 / Real.exp 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 2 * δ * (1 / Real.exp 1) < 1 := by
      rw [mul_one_div]
      exact (div_lt_one (Real.exp_pos 1)).mpr (by linarith)
    linarith
