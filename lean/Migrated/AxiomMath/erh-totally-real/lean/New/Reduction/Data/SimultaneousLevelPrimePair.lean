import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Lib.General.NumberTheory.TotallyRealBase

/-!
# Selecting the two principal-level primes on the same ray window

The counts used here concern single primes with a prescribed divisor of their predecessor.
Möbius inversion gives the ordered-pair count, including the full forced prime powers.
The weight exclusion uses one first moment over the real candidate set.
-/

noncomputable section

open Finset Filter Real
open scoped ArithmeticFunction.Moebius

namespace New

/-- The height cost of the distinct prime divisors of the predecessor. -/
def levelPredecessorWeight (p : ℕ) : ℝ :=
  ∑ l ∈ (p - 1).primeFactors, log l / (l - 1)

/-- The one-prime progression counted at the sieve divisor j. -/
def levelProgressionCount (A : Finset ℕ) (G j : ℕ) : ℕ :=
  (A.filter fun p ↦ G * j ∣ p - 1).card

private theorem moebius_common_divisors (Y u v : ℕ) (hu : 0 < u) (hY : u ≤ Y) :
    (∑ j ∈ Icc 1 Y, if j ∣ u ∧ j ∣ v then (μ j : ℝ) else 0) =
      if u.Coprime v then 1 else 0 := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  have eq : (Icc 1 Y).filter (fun j ↦ j ∣ u ∧ j ∣ v) = (u.gcd v).divisors := by
    ext j
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · exact fun h ↦ ⟨h.2, hg.ne'⟩
    · rintro ⟨⟨hju, hjv⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hju hu, (Nat.le_of_dvd hu hju).trans hY⟩, hju, hjv⟩
  rw [← sum_filter, eq]
  have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f (u.gcd v))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  change _ = if u.gcd v = 1 then _ else _
  split_ifs at hm ⊢ with h <;> exact_mod_cast hm

/-- One sum of squares of one-prime counts gives the exact number of ordered pairs at
the forced gcd. The upper bound Y is for the excess predecessor (p − 1)/G. -/
theorem levelPrimePair_moebius_count (A : Finset ℕ) (G Y : ℕ) (hG : 0 < G)
    (hd : ∀ p ∈ A, G ∣ p - 1) (hpos : ∀ p ∈ A, 0 < (p - 1) / G)
    (hY : ∀ p ∈ A, (p - 1) / G ≤ Y) :
    (∑ j ∈ Icc 1 Y, (μ j : ℝ) * (levelProgressionCount A G j : ℝ) ^ 2) =
      ∑ p ∈ A, ∑ r ∈ A, if Nat.gcd (p - 1) (r - 1) = G then (1 : ℝ) else 0 := by
  classical
  let u := fun p : ℕ ↦ (p - 1) / G
  have hdvd (p) (hp : p ∈ A) (j) : G * j ∣ p - 1 ↔ j ∣ u p := by
    exact (Nat.dvd_div_iff_mul_dvd (a := j) (hd p hp)).symm
  have cnt (j) : (levelProgressionCount A G j : ℝ) =
      ∑ p ∈ A, if j ∣ u p then 1 else 0 := by
    rw [levelProgressionCount, natCast_card_filter]
    exact sum_congr rfl fun p hp ↦ by simp only [hdvd p hp j]
  calc
    _ = ∑ j ∈ Icc 1 Y, ∑ p ∈ A, ∑ r ∈ A,
        if j ∣ u p ∧ j ∣ u r then (μ j : ℝ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [cnt, pow_two, sum_mul]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro r _
      split_ifs <;> simp_all
    _ = ∑ p ∈ A, ∑ r ∈ A, ∑ j ∈ Icc 1 Y,
        if j ∣ u p ∧ j ∣ u r then (μ j : ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      refine sum_congr rfl fun p hp ↦ sum_congr rfl fun r hr ↦ ?_
      rw [moebius_common_divisors _ _ _ (hpos p hp) (hY p hp)]
      have gcd_eq : Nat.gcd (p - 1) (r - 1) = G * Nat.gcd (u p) (u r) := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (hd p hp), Nat.mul_div_cancel' (hd r hr)]
      have iff : Nat.gcd (p - 1) (r - 1) = G ↔ (u p).Coprime (u r) := by
        rw [gcd_eq, Nat.Coprime, Nat.mul_eq_left hG.ne']
      simp only [iff, u]

/-- Probability of passing a one-prime test under the normalized tent weights. -/
def levelTestMass (A : Finset ℕ) (w : ℕ → ℝ) (D : ℕ → Finset ℕ) (l : ℕ) : ℝ :=
  ∑ p ∈ A, if l ∈ D p then w p else 0

private lemma levelTestMass_nonneg (A : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ A, 0 ≤ w p) (D : ℕ → Finset ℕ) (l : ℕ) :
    0 ≤ levelTestMass A w D l :=
  sum_nonneg fun p hp ↦ by split_ifs <;> simp [hw p hp]

private lemma sum_levelTestMass (A S : Finset ℕ) (w f : ℕ → ℝ) (D : ℕ → Finset ℕ) :
    (∑ p ∈ A, w p * ∑ l ∈ S, if l ∈ D p then f l else 0) =
      ∑ l ∈ S, levelTestMass A w D l * f l := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [levelTestMass, sum_mul]
  exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp

private lemma levelPredecessorWeight_nonneg (p : ℕ) : 0 ≤ levelPredecessorWeight p := by
  apply sum_nonneg
  intro l hl
  have h : (2 : ℝ) ≤ l := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
  exact div_nonneg (log_nonneg (by linarith)) (by linarith)

/-- Two independent draws from the same window. The small-prime contribution is a sum
of squares of one-prime probabilities. The large-prime contribution is bounded for each
first draw. Both height exceptions are paid for with the same first moment. -/
theorem exists_simultaneousLevelPrimePair (A S : Finset ℕ) (w : ℕ → ℝ) (G : ℕ) (C : ℝ)
    (hG : 0 < G) (hC : 0 < C) (hd : ∀ p ∈ A, G ∣ p - 1)
    (hgt : ∀ p ∈ A, G < p - 1) (hw : ∀ p ∈ A, 0 ≤ w p) (hm : ∑ p ∈ A, w p = 1)
    (hsmall : ∑ l ∈ S, (levelTestMass A w (fun p ↦ ((p - 1) / G).primeFactors) l) ^ 2 ≤ 27/64)
    (htail : ∀ p ∈ A, ∑ l ∈ ((p - 1) / G).primeFactors \ S,
      levelTestMass A w (fun r ↦ ((r - 1) / G).primeFactors) l ≤ 1/32)
    (hheight : ∑ p ∈ A, w p * levelPredecessorWeight p ≤ C) :
    ∃ p ∈ A, ∃ r ∈ A, p ≠ r ∧ Nat.gcd (p - 1) (r - 1) = G ∧
      levelPredecessorWeight p ≤ 16 * C ∧ levelPredecessorWeight r ≤ 16 * C := by
  classical
  let D := fun p : ℕ ↦ ((p - 1) / G).primeFactors
  let m := levelTestMass A w D
  let b := fun p : ℕ ↦ if 16 * C < levelPredecessorWeight p then (1 : ℝ) else 0
  let B := ∑ p ∈ A, w p * b p
  have hb p : 0 ≤ b p := by dsimp [b]; split_ifs <;> norm_num
  have hB : B ≤ 1/16 := by
    have h : B * (16 * C) ≤ C := calc
      _ = ∑ p ∈ A, w p * (b p * (16 * C)) := by simp [B, sum_mul, mul_assoc]
      _ ≤ ∑ p ∈ A, w p * levelPredecessorWeight p := by
        refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (hw p hp)
        dsimp [b]
        split_ifs with h
        · simpa using h.le
        · simpa using levelPredecessorWeight_nonneg p
      _ ≤ C := hheight
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    apply (mul_le_mul_iff_left₀ hC).mp
    linarith
  have splitCost (p) : (∑ l ∈ D p, m l) =
      (∑ l ∈ S, if l ∈ D p then m l else 0) + ∑ l ∈ D p \ S, m l := by
    rw [← sum_filter, show S.filter (· ∈ D p) = D p ∩ S by ext; simp [and_comm]]
    exact (Finset.sum_inter_add_sum_sdiff (D p) S m).symm
  have hcost : ∑ p ∈ A, w p * (∑ l ∈ D p, m l) ≤ 27/64 + 1/32 := calc
    _ = (∑ l ∈ S, m l ^ 2) + ∑ p ∈ A, w p * ∑ l ∈ D p \ S, m l := by
      simp_rw [splitCost, mul_add, sum_add_distrib, sum_levelTestMass, pow_two, m]
    _ ≤ 27/64 + ∑ p ∈ A, w p * (1/32) := add_le_add hsmall
      (sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (htail p hp) (hw p hp))
    _ = _ := by rw [← sum_mul, hm, one_mul]
  by_contra! hnone
  have cover (p) (hp : p ∈ A) (r) (hr : r ∈ A) :
      1 ≤ b p + b r + ∑ l ∈ D p, if l ∈ D r then (1 : ℝ) else 0 := by
    have hn : 0 ≤ ∑ l ∈ D p, if l ∈ D r then (1 : ℝ) else 0 :=
      sum_nonneg fun l _ ↦ by split_ifs <;> norm_num
    by_cases hpH : 16 * C < levelPredecessorWeight p
    · have : b p = 1 := ite_eq_left hpH
      linarith [hb r]
    by_cases hrH : 16 * C < levelPredecessorWeight r
    · have : b r = 1 := ite_eq_left hrH
      linarith [hb p]
    have gnc : ¬ ((p - 1) / G).Coprime ((r - 1) / G) := by
      intro hc
      have hg : Nat.gcd (p - 1) (r - 1) = G := calc
        _ = Nat.gcd (G * ((p - 1) / G)) (G * ((r - 1) / G)) := by
          rw [Nat.mul_div_cancel' (hd p hp), Nat.mul_div_cancel' (hd r hr)]
        _ = G := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
      have hne : p ≠ r := by rintro rfl; simp at hg; exact (hgt p hp).ne hg.symm
      exact hrH (hnone p hp r hr hne hg (le_of_not_gt hpH))
    obtain ⟨l, hl, hlp, hlr⟩ := Nat.Prime.not_coprime_iff_dvd.mp gnc
    have hu (q) (hq : q ∈ A) : (q - 1) / G ≠ 0 := (Nat.div_pos (hgt q hq).le hG).ne'
    have hlp' : l ∈ D p := Nat.mem_primeFactors.mpr ⟨hl, hlp, hu p hp⟩
    have hlr' : l ∈ D r := Nat.mem_primeFactors.mpr ⟨hl, hlr, hu r hr⟩
    have hle := single_le_sum (f := fun i ↦ if i ∈ D r then (1 : ℝ) else 0)
      (fun i (_ : i ∈ D p) ↦ by split_ifs <;> norm_num) hlp'
    rw [ite_eq_left hlr'] at hle
    linarith [hb p, hb r]
  have first (p) (hp : p ∈ A) : 1 ≤ b p + B + ∑ l ∈ D p, m l := calc
    _ = ∑ r ∈ A, w r * 1 := by simp [hm]
    _ ≤ ∑ r ∈ A, w r * (b p + b r + ∑ l ∈ D p, if l ∈ D r then 1 else 0) :=
      sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (cover p hp r hr) (hw r hr)
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul,
      sum_levelTestMass, mul_one, B, m]
  have h : (1 : ℝ) ≤ B + B + (27/64 + 1/32) := calc
    _ = ∑ p ∈ A, w p * 1 := by simp [hm]
    _ ≤ ∑ p ∈ A, w p * (b p + B + ∑ l ∈ D p, m l) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (first p hp) (hw p hp)
    _ = B + B + ∑ p ∈ A, w p * (∑ l ∈ D p, m l) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul, B]
    _ ≤ _ := by linarith only [hcost]
  linarith

private lemma sum_level_collision_majorant (N : ℕ) :
    (∑ l ∈ Ico 5 (5 + N), (9 / (8 * ((l : ℝ) - 1))) ^ 2) ≤
      81/64 * (1/3 - 1/(3 + (N : ℝ))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega)]
    push_cast
    refine le_trans (add_le_add_left ih _) ?_
    have hn : 0 ≤ (n : ℝ) := by positivity
    rw [show (5 : ℝ) + n - 1 = (3 + n) + 1 by ring, ← add_assoc]
    have hy : 0 < 3 + (n : ℝ) := by positivity
    generalize 3 + (n : ℝ) = y at hy ⊢
    have hy' : 0 < y + 1 := by positivity
    rw [div_pow, mul_pow]
    field_simp
    nlinarith

/-- The small-prime part of (T3) is a one-prime bound. Extending its square
to all integers at least five and telescoping costs at most 27/64. -/
theorem level_small_collision_of_progressions (A S : Finset ℕ) (w : ℕ → ℝ)
    (D : ℕ → Finset ℕ) (N : ℕ) (hS : S ⊆ Ico 5 (5 + N))
    (hw : ∀ p ∈ A, 0 ≤ w p)
    (hprog : ∀ l ∈ S, levelTestMass A w D l ≤ 9 / (8 * ((l : ℝ) - 1))) :
    ∑ l ∈ S, levelTestMass A w D l ^ 2 ≤ 27/64 := calc
  _ ≤ ∑ l ∈ S, (9 / (8 * ((l : ℝ) - 1))) ^ 2 :=
    sum_le_sum fun l hl ↦ pow_le_pow_left₀ (levelTestMass_nonneg A w hw D l) (hprog l hl) _
  _ ≤ ∑ l ∈ Ico 5 (5 + N), (9 / (8 * ((l : ℝ) - 1))) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _
  _ ≤ _ := (sum_level_collision_majorant N).trans (by
    have : 0 ≤ 1 / (3 + (N : ℝ)) := by positivity
    linarith)

/-- The retained ray window can be enumerated by the analytic supplier. Each of its
single-prime records specifies a splitting field, colour and logarithmic interval.
The large-prime cutoff is allowed to move with the physical window. -/
theorem eventually_exists_simultaneousLevelPrimePair
    {κ : Type*} (H : ℕ → Type) [∀ x, Field (H x)] [∀ x, NumberField (H x)]
    (A S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (G q N : ℕ → ℕ) (V : ℕ → ℝ)
    (colour : ℕ → ℕ → κ) (rayColour : ℕ → κ) {C : ℝ} (hC : 0 < C)
    (hwindow : ∀ᶠ x in atTop, ∀ p ∈ A x, p.Prime ∧ SplitsCompletely (H x) p ∧
      p ≡ 1 [MOD q x] ∧ log (p : ℝ) ∈ Set.Ioo (V x) (V x + 1/4) ∧ colour x p = rayColour x)
    (hG : ∀ᶠ x in atTop, 0 < G x ∧ ∀ p ∈ A x, G x ∣ p - 1 ∧ G x < p - 1)
    (hw : ∀ᶠ x in atTop, (∀ p ∈ A x, 0 ≤ w x p) ∧ ∑ p ∈ A x, w x p = 1)
    (hsmall : ∀ᶠ x in atTop, S x ⊆ Ico 5 (5 + N x) ∧ ∀ l ∈ S x,
      levelTestMass (A x) (w x) (fun p ↦ ((p - 1) / G x).primeFactors) l ≤
        9 / (8 * ((l : ℝ) - 1)))
    (htail : ∀ᶠ x in atTop, ∀ p ∈ A x, ∑ l ∈ ((p - 1) / G x).primeFactors \ S x,
      levelTestMass (A x) (w x) (fun r ↦ ((r - 1) / G x).primeFactors) l ≤ 1/32)
    (hheight : ∀ᶠ x in atTop, ∑ p ∈ A x, w x p * levelPredecessorWeight p ≤ C) :
    ∀ᶠ x in atTop, ∃ p ∈ A x, ∃ r ∈ A x, p ≠ r ∧ p.Prime ∧ r.Prime ∧
      SplitsCompletely (H x) p ∧ SplitsCompletely (H x) r ∧
      p ≡ 1 [MOD q x] ∧ r ≡ 1 [MOD q x] ∧
      log (p : ℝ) ∈ Set.Ioo (V x) (V x + 1/4) ∧ log (r : ℝ) ∈ Set.Ioo (V x) (V x + 1/4) ∧
      colour x p = colour x r ∧ Nat.gcd (p - 1) (r - 1) = G x ∧
      levelPredecessorWeight p ≤ 16 * C ∧ levelPredecessorWeight r ≤ 16 * C := by
  filter_upwards [hwindow, hG, hw, hsmall, htail, hheight] with x hW hG hw hs ht hH
  obtain ⟨p, hp, r, hr, hne, hg, hpH, hrH⟩ := exists_simultaneousLevelPrimePair
    (A x) (S x) (w x) (G x) C hG.1 hC (fun p hp ↦ (hG.2 p hp).1)
    (fun p hp ↦ (hG.2 p hp).2) hw.1 hw.2
    (level_small_collision_of_progressions _ _ _ _ _ hs.1 hw.1 hs.2) ht hH
  obtain ⟨hp', hps, hpm, hpI, hpc⟩ := hW p hp
  obtain ⟨hr', hrs, hrm, hrI, hrc⟩ := hW r hr
  exact ⟨p, hp, r, hr, hne, hp', hr', hps, hrs, hpm, hrm, hpI, hrI, hpc.trans hrc.symm,
    hg, hpH, hrH⟩

private def primeWeight (l : ℕ) : ℝ := log l / (l - 1)

private lemma primeWeight_nonneg (l : ℕ) : 0 ≤ primeWeight l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [primeWeight]
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  exact div_nonneg (log_nonneg h) (by linarith)

private lemma sum_primeFactor_logs_le {u : ℕ} (hu : 0 < u) :
    ∑ l ∈ u.primeFactors, log (l : ℝ) ≤ log u := by
  rw [← log_prod (fun l hl ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hl).ne_zero),
    ← Nat.cast_prod]
  apply log_le_log
  · exact_mod_cast Finset.prod_pos fun l hl ↦ (Nat.prime_of_mem_primeFactors hl).pos
  · exact_mod_cast Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)

/-- The number of large distinct primes is bounded by the log of the original
predecessor divided by the log cutoff. -/
private lemma card_large_factors_mul_log_le {u : ℕ} (hu : 0 < u) (D : Finset ℕ)
    (hD : D ⊆ u.primeFactors) {R : ℝ} (hR : 0 < R) (hl : ∀ l ∈ D, R ≤ l) :
    (D.card : ℝ) * log R ≤ log u := calc
  _ = ∑ _ ∈ D, log R := by simp
  _ ≤ ∑ l ∈ D, log (l : ℝ) := sum_le_sum fun l hm ↦ log_le_log hR (hl l hm)
  _ ≤ ∑ l ∈ u.primeFactors, log (l : ℝ) := sum_le_sum_of_subset_of_nonneg hD
    fun l hm _ ↦ log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).one_lt.le)
  _ ≤ _ := sum_primeFactor_logs_le hu

private lemma level_mass_tail_one_prime {A : Finset ℕ} {w : ℕ → ℝ} {N G l : ℕ} {W : ℝ}
    (_hl : 0 < l) (hN : ∀ p ∈ A, 0 < p - 1 ∧ p - 1 ≤ N)
    (hdvd : ∀ p ∈ A, G ∣ p - 1) (hw : ∀ p ∈ A, w p ≤ W) (hW : 0 ≤ W) :
    levelTestMass A w (fun p ↦ ((p - 1) / G).primeFactors) l ≤ (N : ℝ) / l * W := by
  classical
  let S := A.filter fun p ↦ l ∈ ((p - 1) / G).primeFactors
  have hcard : S.card ≤ N / l := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply Finset.card_le_card_of_injOn (fun p ↦ p - 1)
    · intro p hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (hN p hp), ?_⟩
      exact (Nat.dvd_of_mem_primeFactors hd).trans (Nat.div_dvd_of_dvd (hdvd p hp))
    · intro p hp r hr h
      have hp' := (hN p (Finset.mem_filter.mp hp).1).1
      have hr' := (hN r (Finset.mem_filter.mp hr).1).1
      dsimp at h
      omega
  calc
    _ = ∑ p ∈ S, w p := (sum_filter _ _).symm
    _ ≤ ∑ _ ∈ S, W := sum_le_sum fun p hp ↦ hw p (Finset.mem_filter.mp hp).1
    _ = (S.card : ℝ) * W := by simp
    _ ≤ (N : ℝ) / l * W := by
      apply mul_le_mul_of_nonneg_right _ hW
      exact (Nat.cast_le.mpr hcard).trans (Nat.cast_div_le ..)

/-- The large-prime collision contribution uses only the number of integers in
a progression and the maximal normalized mass W of a single candidate. -/
theorem level_tail_collision_of_window {A S : Finset ℕ} {w : ℕ → ℝ} {G N : ℕ} {W R V : ℝ}
    (hR : 1 < R) (_hV : 0 ≤ V) (hW : 0 ≤ W) (hw : ∀ p ∈ A, w p ≤ W)
    (hN : ∀ p ∈ A, 0 < p - 1 ∧ p - 1 ≤ N) (hd : ∀ p ∈ A, G ∣ p - 1)
    (hcut : ∀ p ∈ A, ∀ l ∈ ((p - 1) / G).primeFactors \ S, R ≤ l)
    (hlog : ∀ p ∈ A, log ((p - 1 : ℕ) : ℝ) ≤ V) {p : ℕ} (hp : p ∈ A) :
    ∑ l ∈ ((p - 1) / G).primeFactors \ S,
      levelTestMass A w (fun r ↦ ((r - 1) / G).primeFactors) l ≤ V / log R * (N / R * W) := by
  let D := ((p - 1) / G).primeFactors \ S
  have hRpos := lt_trans zero_lt_one hR
  have sub : D ⊆ (p - 1).primeFactors := fun l hl ↦
    let h := Nat.mem_primeFactors.mp (mem_sdiff.mp hl).1
    h.1.mem_primeFactors (h.2.1.trans (Nat.div_dvd_of_dvd (hd p hp))) (hN p hp).1.ne'
  have hc : (D.card : ℝ) ≤ V / log R :=
    (le_div_iff₀ (log_pos hR)).mpr ((card_large_factors_mul_log_le (hN p hp).1 D sub
      hRpos (hcut p hp)).trans (hlog p hp))
  calc
    _ ≤ ∑ _ ∈ D, ((N : ℝ) / R * W) := by
      apply sum_le_sum
      intro l hl
      have hlp := Nat.prime_of_mem_primeFactors (sub hl)
      refine (level_mass_tail_one_prime hlp.pos hN hd hw hW).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hRpos
        (hcut p hp l hl)) hW
    _ = (D.card : ℝ) * (N / R * W) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

private def logEnvelope (x : ℝ) : ℝ := (log x + 2) / (x - 1)

private lemma primeWeight_step {x : ℝ} (hx : 5 ≤ x) :
    log x / (x - 1)^2 ≤ logEnvelope (x - 1) - logEnvelope x := by
  have hx' : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x - 1 - 1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hx' h1)
  rw [log_div hx'.ne' h1.ne'] at hl
  have hd : (log x - log (x-1)) * (x-1) ≤ 1 := by
    have h := (mul_le_mul_iff_left₀ h1).mpr hl
    field_simp at h
    linarith
  have hlx := log_nonneg (show 1 ≤ x by linarith)
  have hmajor : log x / (x-1)^2 ≤ log x / ((x-1)*(x-1-1)) := by
    apply div_le_div_of_nonneg_left hlx (mul_pos h1 h2)
    nlinarith
  refine hmajor.trans ?_
  dsimp [logEnvelope]
  field_simp
  nlinarith

private lemma small_height_majorant (N : ℕ) :
    (∑ l ∈ Ico 5 (5 + N), log (l : ℝ) / ((l : ℝ) - 1)^2) ≤
      logEnvelope 4 - logEnvelope (4 + (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, sum_Ico_succ_top (by omega)]
    push_cast
    have h := primeWeight_step (x := 5 + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show (5:ℝ) + n - 1 = 4 + n by ring] at h ⊢
    rw [show (4:ℝ) + (n+1) = 5 + n by ring]
    linarith

/-- The constant in the predecessor height bound only depends on the fixed bad
support. The individual estimates are those of (T3); there is no height moment
hypothesis. -/
theorem level_height_moment_of_progressions {A S bad : Finset ℕ} {w : ℕ → ℝ}
    {G N : ℕ} {V R : ℝ} (hd : ∀ p ∈ A, G ∣ p - 1) (hgt : ∀ p ∈ A, G < p - 1)
    (hG : 0 < G) (hbad : G.primeFactors ⊆ bad) (hw : ∀ p ∈ A, 0 ≤ w p)
    (hm : ∑ p ∈ A, w p = 1) (hS : S ⊆ Ico 5 (5 + N)) (hR : 1 < R)
    (hcut : ∀ p ∈ A, ∀ l ∈ ((p - 1) / G).primeFactors \ S, R ≤ l)
    (hlog : ∀ p ∈ A, log ((p - 1 : ℕ) : ℝ) ≤ V) (hsize : V/(R-1) ≤ 1)
    (hprog : ∀ l ∈ S, levelTestMass A w (fun p ↦ ((p - 1) / G).primeFactors) l
      ≤ 9 / (8 * ((l : ℝ) - 1))) :
    ∑ p ∈ A, w p * levelPredecessorWeight p ≤ 20 + ∑ l ∈ bad, log l / (l - 1) := by
  classical
  let D := fun p : ℕ ↦ ((p - 1) / G).primeFactors
  let fixed := ∑ l ∈ bad, primeWeight l
  have point (p : ℕ) (hp : p ∈ A) : levelPredecessorWeight p ≤
      fixed + (∑ l ∈ S, if l ∈ D p then primeWeight l else 0) + 1 := by
    have hu : 0 < (p - 1) / G := Nat.div_pos (hgt p hp).le hG
    have hfac : (p - 1).primeFactors = G.primeFactors ∪ D p := by
      change _ = G.primeFactors ∪ ((p - 1)/G).primeFactors
      rw [← Nat.primeFactors_mul hG.ne' hu.ne', Nat.mul_div_cancel' (hd p hp)]
    have hfull : levelPredecessorWeight p ≤ fixed + ∑ l ∈ D p, primeWeight l := by
      change (∑ l ∈ (p - 1).primeFactors, primeWeight l) ≤ _
      rw [hfac]
      have hw₀ : 0 ≤ ∑ l ∈ G.primeFactors ∩ D p, primeWeight l :=
        sum_nonneg fun l _ ↦ primeWeight_nonneg l
      have hb' : (∑ l ∈ G.primeFactors, primeWeight l) ≤ fixed :=
        sum_le_sum_of_subset_of_nonneg hbad fun l _ _ ↦ primeWeight_nonneg l
      linarith only [sum_union_inter (s₁ := G.primeFactors) (s₂ := D p) (f := primeWeight), hw₀, hb']
    have htail : (∑ l ∈ D p \ S, primeWeight l) ≤ 1 := calc
      _ ≤ ∑ l ∈ D p \ S, log (l : ℝ) / (R-1) := by
        refine sum_le_sum fun l hl ↦ div_le_div_of_nonneg_left ?_ (by linarith) ?_
        · exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hl).1).one_lt.le)
        · linarith only [hcut p hp l hl]
      _ = (∑ l ∈ D p \ S, log (l : ℝ)) / (R-1) := (Finset.sum_div ..).symm
      _ ≤ V / (R-1) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        refine le_trans (sum_le_sum_of_subset_of_nonneg (t := (p-1).primeFactors) ?_ ?_)
          ((sum_primeFactor_logs_le (hG.trans (hgt p hp))).trans (hlog p hp))
        · rw [hfac]
          exact fun l hl ↦ mem_union_right _ (mem_sdiff.mp hl).1
        · intro l hl _
          exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le)
      _ ≤ 1 := hsize
    rw [← sum_filter, show S.filter (· ∈ D p) = D p ∩ S by ext; simp [and_comm]]
    linarith only [hfull, htail, sum_inter_add_sum_sdiff (D p) S primeWeight]
  have small : (∑ l ∈ S, levelTestMass A w D l * primeWeight l) ≤ 3 := calc
    _ ≤ ∑ l ∈ S, 9/8 * (log (l : ℝ) / ((l : ℝ)-1)^2) := by
      apply sum_le_sum
      intro l hl
      refine (mul_le_mul_of_nonneg_right (hprog l hl) (primeWeight_nonneg l)).trans_eq ?_
      unfold primeWeight
      have h5 : (5:ℝ) ≤ l := by exact_mod_cast (mem_Ico.mp (hS hl)).1
      have hn : (l:ℝ) - 1 ≠ 0 := by linarith
      field_simp
    _ = 9/8 * ∑ l ∈ S, log (l : ℝ) / ((l : ℝ)-1)^2 := (Finset.mul_sum ..).symm
    _ ≤ 9/8 * (logEnvelope 4 - logEnvelope (4 + (N : ℝ))) := by
      gcongr
      refine (sum_le_sum_of_subset_of_nonneg hS ?_).trans (small_height_majorant N)
      intro l hl _
      have h5 : (5:ℝ) ≤ l := by exact_mod_cast (mem_Ico.mp hl).1
      exact div_nonneg (log_nonneg (by linarith)) (sq_nonneg _)
    _ ≤ 3 := by
      have h4 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
      have hn : 0 ≤ logEnvelope (4 + (N : ℝ)) :=
        div_nonneg (by linarith [log_nonneg (show 1 ≤ 4 + (N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) N])])
          (by linarith [Nat.cast_nonneg (α := ℝ) N])
      unfold logEnvelope at *
      linarith
  have total := sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (point p hp) (hw p hp)
  simp only [mul_add, sum_add_distrib, ← sum_mul, mul_one, hm, one_mul, sum_levelTestMass] at total
  change _ ≤ 20 + fixed
  linarith only [total, small]

end New
