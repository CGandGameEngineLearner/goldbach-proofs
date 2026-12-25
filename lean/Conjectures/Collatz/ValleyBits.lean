import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

private lemma dist_le_abs_mul_sub (u d : ℕ) (hd : 0 < d) (t : ℤ) :
    ((min (u % d) (d - u % d) : ℕ) : ℤ) ≤ |(d : ℤ) * t - (u : ℤ)| := by
  have hdm : (u : ℤ) = (d : ℤ) * ((u / d : ℕ) : ℤ) + ((u % d : ℕ) : ℤ) := by
    have := (Nat.div_add_mod u d).symm
    zify at this ⊢
    linarith only [this]
  have hrlt : ((u % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt u hd
  have hr0 : (0 : ℤ) ≤ ((u % d : ℕ) : ℤ) := Nat.cast_nonneg _
  let k : ℤ := t - ((u / d : ℕ) : ℤ)
  have hdiff : (d : ℤ) * t - (u : ℤ) = (d : ℤ) * k - ((u % d : ℕ) : ℤ) := by
    dsimp only [k]; rw [hdm]; ring
  rw [hdiff]
  have hmin1 : ((min (u % d) (d - u % d) : ℕ) : ℤ) ≤ ((u % d : ℕ) : ℤ) := by
    exact_mod_cast Nat.min_le_left (u % d) (d - u % d)
  have hmin2 : ((min (u % d) (d - u % d) : ℕ) : ℤ) ≤ (d : ℤ) - ((u % d : ℕ) : ℤ) := by
    have hle : min (u % d) (d - u % d) ≤ d - u % d := Nat.min_le_right _ _
    have hrle : u % d ≤ d := le_of_lt (Nat.mod_lt u hd)
    have hleZ : ((min (u % d) (d - u % d) : ℕ) : ℤ) ≤ ((d - u % d : ℕ) : ℤ) := by
      exact_mod_cast hle
    have hsub : ((d - u % d : ℕ) : ℤ) = (d : ℤ) - ((u % d : ℕ) : ℤ) := by
      rw [Nat.cast_sub hrle]
    linarith only [hleZ, hsub]
  by_cases hk0 : k = 0
  · rw [hk0, mul_zero, zero_sub, abs_neg, abs_of_nonneg hr0]
    exact hmin1
  · by_cases hk1 : k = 1
    · rw [hk1, mul_one, abs_of_nonneg (by linarith only [hrlt])]
      exact hmin2
    · by_cases hkneg : k ≤ -1
      · have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
        have hle : (d : ℤ) * k ≤ -(d : ℤ) := by nlinarith only [hd0, hkneg]
        have hneg : (d : ℤ) * k - ((u % d : ℕ) : ℤ) ≤ 0 := by linarith only [hle, hr0, hd0]
        rw [abs_of_nonpos hneg]
        linarith only [hmin1, hle, hr0]
      · have hk2 : 2 ≤ k := by omega
        have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
        have hge : 2 * (d : ℤ) ≤ (d : ℤ) * k := by nlinarith only [hd0, hk2]
        have hpos : 0 ≤ (d : ℤ) * k - ((u % d : ℕ) : ℤ) := by linarith only [hge, hrlt, hd0]
        rw [abs_of_nonneg hpos]
        linarith only [hmin2, hge, hrlt]

private lemma exists_nearest_mul (x M : ℕ) (hM : 0 < M) :
    ∃ J : ℕ, |(x : ℤ) - (M : ℤ) * (J : ℤ)| = ((min (x % M) (M - x % M) : ℕ) : ℤ) := by
  have hdm : (x : ℤ) = (M : ℤ) * ((x / M : ℕ) : ℤ) + ((x % M : ℕ) : ℤ) := by
    have := (Nat.div_add_mod x M).symm
    zify at this ⊢
    linarith only [this]
  have hrlt : x % M < M := Nat.mod_lt x hM
  by_cases h : x % M ≤ M - x % M
  · refine ⟨x / M, ?_⟩
    rw [min_eq_left h]
    have : (x : ℤ) - (M : ℤ) * ((x / M : ℕ) : ℤ) = ((x % M : ℕ) : ℤ) := by linarith only [hdm]
    rw [this, abs_of_nonneg (Nat.cast_nonneg _)]
  · refine ⟨x / M + 1, ?_⟩
    rw [min_eq_right (le_of_not_ge h)]
    have hrle : x % M ≤ M := le_of_lt hrlt
    have hsub : (x : ℤ) - (M : ℤ) * ((x / M + 1 : ℕ) : ℤ) = -(((M - x % M : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hrle]
      linarith only [hdm]
    rw [hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

theorem Conjectures.Collatz.ValleyBits : (by
  classical
  exact (
    let dist : ℕ → ℕ → ℕ := fun a d => min (a % d) (d - a % d)
    
    ∀ a A c d g D ρ w P q v : ℕ,
    0 < a → a < A → A ≤ q → 0 < D → 0 < ρ → 0 < v →
    c < d * a → Nat.Coprime P q →
    ρ * dist (g * (d * a - c)) (d * D) < d * D * 2 ^ w + 2 * (d * a - c) * ρ →
    2 ^ v * (ρ * A * ((q * g - P * D) + (P * D - q * g)) + q * (D * 2 ^ w + 2 * A * ρ)) ≤ D * ρ →
    d < 2 * P * c ∧ 2 ^ v * dist (P * c) d < d)) := by
  classical
  dsimp only
  intro a A c d g D ρ w P q v ha haA hAq hD hρ hv hcda hcop h1 h2
  have hd : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this
    simp at hcda
  have hq : 0 < q := by omega
  have hM : 0 < d * D := Nat.mul_pos hd hD
  obtain ⟨J, hJ⟩ := exists_nearest_mul (g * (d * a - c)) (d * D) hM
  let t : ℤ := (P : ℤ) * (a : ℤ) - (q : ℤ) * (J : ℤ)
  have ht_ne : t ≠ 0 := by
    intro ht0
    have heqZ : (P : ℤ) * (a : ℤ) = (q : ℤ) * (J : ℤ) := by dsimp only [t] at ht0; linarith only [ht0]
    have heqN : P * a = q * J := by exact_mod_cast heqZ
    have hqdvd : q ∣ P * a := ⟨J, heqN⟩
    have hqa : q ∣ a := hcop.symm.dvd_of_dvd_mul_left hqdvd
    have hqle : q ≤ a := Nat.le_of_dvd ha hqa
    omega
  have habs_t : (1 : ℤ) ≤ |t| := by
    have : 0 < |t| := abs_pos.mpr ht_ne
    omega
  let B : ℕ := d * a - c
  have hB_eq : (B : ℤ) = (d : ℤ) * (a : ℤ) - (c : ℤ) := by
    dsimp only [B]; rw [Nat.cast_sub (le_of_lt hcda), Nat.cast_mul]
  have hB_le : (B : ℤ) ≤ (d : ℤ) * (A : ℤ) := by
    have h1' : B ≤ d * a := Nat.sub_le _ _
    have h2' : d * a ≤ d * A := Nat.mul_le_mul_left d (le_of_lt haA)
    exact_mod_cast le_trans h1' h2'
  have hB_nn : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg _
  let Δ : ℕ := (q * g - P * D) + (P * D - q * g)
  have hΔ_eq : |(P : ℤ) * (D : ℤ) - (q : ℤ) * (g : ℤ)| = (Δ : ℤ) := by
    dsimp only [Δ]
    by_cases hle : q * g ≤ P * D
    · have h0 : q * g - P * D = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, zero_add]
      have hleZ : (q : ℤ) * (g : ℤ) ≤ (P : ℤ) * (D : ℤ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith only [hleZ]), Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]
    · have hle2 : P * D ≤ q * g := le_of_not_ge hle
      have h0 : P * D - q * g = 0 := Nat.sub_eq_zero_of_le hle2
      rw [h0, add_zero]
      have hleZ : (P : ℤ) * (D : ℤ) ≤ (q : ℤ) * (g : ℤ) := by exact_mod_cast hle2
      rw [abs_of_nonpos (by linarith only [hleZ]), Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_mul]
      ring
  have hid : (D : ℤ) * ((d : ℤ) * t - (P : ℤ) * (c : ℤ)) =
      ((P : ℤ) * (D : ℤ) - (q : ℤ) * (g : ℤ)) * (B : ℤ) +
      (q : ℤ) * ((g : ℤ) * (B : ℤ) - ((d * D : ℕ) : ℤ) * (J : ℤ)) := by
    dsimp only [t]; rw [hB_eq, Nat.cast_mul]; ring
  have htri : (D : ℤ) * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| ≤
      (Δ : ℤ) * (B : ℤ) + (q : ℤ) * ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ) := by
    have hD_nn : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg _
    have h1a : |(D : ℤ) * ((d : ℤ) * t - (P : ℤ) * (c : ℤ))| = (D : ℤ) * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| := by
      rw [abs_mul, abs_of_nonneg hD_nn]
    rw [← h1a, hid]
    calc |((P : ℤ) * (D : ℤ) - (q : ℤ) * (g : ℤ)) * (B : ℤ) +
            (q : ℤ) * ((g : ℤ) * (B : ℤ) - ((d * D : ℕ) : ℤ) * (J : ℤ))|
        ≤ |((P : ℤ) * (D : ℤ) - (q : ℤ) * (g : ℤ)) * (B : ℤ)| +
            |(q : ℤ) * ((g : ℤ) * (B : ℤ) - ((d * D : ℕ) : ℤ) * (J : ℤ))| := abs_add_le _ _
      _ = |(P : ℤ) * (D : ℤ) - (q : ℤ) * (g : ℤ)| * |(B : ℤ)| +
            |(q : ℤ)| * |(g : ℤ) * (B : ℤ) - ((d * D : ℕ) : ℤ) * (J : ℤ)| := by rw [abs_mul, abs_mul]
      _ = (Δ : ℤ) * (B : ℤ) + (q : ℤ) * ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ) := by
            rw [hΔ_eq, abs_of_nonneg hB_nn, abs_of_nonneg hq_nn]
            have hJ' : |(g : ℤ) * (B : ℤ) - ((d * D : ℕ) : ℤ) * (J : ℤ)| =
                ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ) := by
              simpa [Nat.cast_mul] using hJ
            rw [hJ']
  have hρ_pos : (0 : ℤ) < (ρ : ℤ) := by exact_mod_cast hρ
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have h1Z : (ρ : ℤ) * ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ) <
      (d : ℤ) * (D : ℤ) * (2 : ℤ) ^ w + 2 * (B : ℤ) * (ρ : ℤ) := by
    exact_mod_cast h1
  have h1Z' : (ρ : ℤ) * ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ) <
      (d : ℤ) * ((D : ℤ) * (2 : ℤ) ^ w + 2 * (A : ℤ) * (ρ : ℤ)) := by
    have h2B : 2 * (B : ℤ) * (ρ : ℤ) ≤ 2 * ((d : ℤ) * (A : ℤ)) * (ρ : ℤ) := by
      nlinarith only [hB_le, hρ_pos]
    linarith only [h1Z, h2B]
  have h2Z : (2 : ℤ) ^ v * ((ρ : ℤ) * (A : ℤ) * (Δ : ℤ) +
      (q : ℤ) * ((D : ℤ) * (2 : ℤ) ^ w + 2 * (A : ℤ) * (ρ : ℤ))) ≤ (D : ℤ) * (ρ : ℤ) := by
    exact_mod_cast h2
  have hstep : (ρ : ℤ) * (D : ℤ) * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| <
      (d : ℤ) * ((ρ : ℤ) * (A : ℤ) * (Δ : ℤ) +
        (q : ℤ) * ((D : ℤ) * (2 : ℤ) ^ w + 2 * (A : ℤ) * (ρ : ℤ))) := by
    have hm1 : (ρ : ℤ) * ((D : ℤ) * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)|) ≤
        (ρ : ℤ) * ((Δ : ℤ) * (B : ℤ) + (q : ℤ) * ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left htri (le_of_lt hρ_pos)
    have hm2 : (ρ : ℤ) * ((Δ : ℤ) * (B : ℤ)) ≤ (d : ℤ) * ((ρ : ℤ) * (A : ℤ) * (Δ : ℤ)) := by
      have hΔ_nn : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg _
      have hρΔ_nn : (0 : ℤ) ≤ (ρ : ℤ) * (Δ : ℤ) := mul_nonneg (le_of_lt hρ_pos) hΔ_nn
      have hmul := mul_le_mul_of_nonneg_left hB_le hρΔ_nn
      linarith only [hmul]
    have hm3 : (q : ℤ) * ((ρ : ℤ) * ((min (g * B % (d * D)) (d * D - g * B % (d * D)) : ℕ) : ℤ)) <
        (q : ℤ) * ((d : ℤ) * ((D : ℤ) * (2 : ℤ) ^ w + 2 * (A : ℤ) * (ρ : ℤ))) :=
      mul_lt_mul_of_pos_left h1Z' hq_pos
    linarith only [hm1, hm2, hm3]
  have h2v_pos : (0 : ℤ) < (2 : ℤ) ^ v := pow_pos (by decide) v
  have hDρ_pos : (0 : ℤ) < (D : ℤ) * (ρ : ℤ) := mul_pos (by exact_mod_cast hD) hρ_pos
  have hd_posZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hmain : (2 : ℤ) ^ v * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| < (d : ℤ) := by
    have hm := mul_lt_mul_of_pos_left hstep h2v_pos
    have hm2 := mul_le_mul_of_nonneg_left h2Z (le_of_lt hd_posZ)
    have hmul : (D : ℤ) * (ρ : ℤ) * ((2 : ℤ) ^ v * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)|) <
        (D : ℤ) * (ρ : ℤ) * (d : ℤ) := by linarith only [hm, hm2]
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hDρ_pos)
  refine ⟨?_, ?_⟩
  · have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ v := by
      have : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
      exact_mod_cast this
    have h2lt : 2 * |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| < (d : ℤ) := by
      have habs_nn : 0 ≤ |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| := abs_nonneg _
      have hmul := mul_le_mul_of_nonneg_right h2le habs_nn
      linarith only [hmul, hmain]
    have hdt : (d : ℤ) ≤ |(d : ℤ) * t| := by
      rw [abs_mul, abs_of_pos hd_posZ]
      exact le_mul_of_one_le_right (le_of_lt hd_posZ) habs_t
    have hsub : |(d : ℤ) * t| - (P : ℤ) * (c : ℤ) ≤ |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| := by
      have hPc_nn : (0 : ℤ) ≤ (P : ℤ) * (c : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 := abs_sub_abs_le_abs_sub ((d : ℤ) * t) ((P : ℤ) * (c : ℤ))
      rw [abs_of_nonneg hPc_nn] at h1
      exact h1
    have hdltZ : (d : ℤ) < 2 * (P : ℤ) * (c : ℤ) := by linarith only [h2lt, hdt, hsub]
    exact_mod_cast hdltZ
  · have hdist := dist_le_abs_mul_sub (P * c) d hd t
    have hdist' : ((min (P * c % d) (d - P * c % d) : ℕ) : ℤ) ≤ |(d : ℤ) * t - (P : ℤ) * (c : ℤ)| := by
      simpa [Nat.cast_mul] using hdist
    have hltZ : (2 : ℤ) ^ v * ((min (P * c % d) (d - P * c % d) : ℕ) : ℤ) < (d : ℤ) := by
      have hmul := mul_le_mul_of_nonneg_left hdist' (le_of_lt h2v_pos)
      linarith only [hmul, hmain]
    exact_mod_cast hltZ
