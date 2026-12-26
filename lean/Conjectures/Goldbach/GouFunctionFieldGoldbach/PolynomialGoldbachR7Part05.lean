import Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part04

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part05
section
section


open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial BigOperators




























open scoped BigOperators


namespace PolynomialGoldbach








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weak_lefschetz_double_sum_bound (L : ℕ) (chi h : ℕ → ℕ)
    (hchi : ∀ a ≤ L, chi (L - a) ≤ ∑ r ∈ Finset.range (a + 1), h r) :
    chi 0 + 2 * ∑ j ∈ Finset.Icc 1 L, chi j ≤
      ∑ r ∈ Finset.range (L + 1), (2 * (L - r) + 1) * h r := by

  have h0 : chi 0 ≤ ∑ r ∈ Finset.range (L + 1), h r := by
    have := hchi L le_rfl
    rwa [Nat.sub_self] at this

  have hrest : ∑ j ∈ Finset.Icc 1 L, chi j ≤ ∑ r ∈ Finset.range (L + 1), (L - r) * h r := by
    have hreidx : ∑ j ∈ Finset.Icc 1 L, chi j = ∑ a ∈ Finset.range L, chi (L - a) := by
      refine Finset.sum_nbij (fun j => L - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        dsimp only at heq; omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_range] at ha
        exact ⟨L - a, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        congr 1; omega
    rw [hreidx]
    calc ∑ a ∈ Finset.range L, chi (L - a)
        ≤ ∑ a ∈ Finset.range L, ∑ r ∈ Finset.range (a + 1), h r :=
          Finset.sum_le_sum (fun a ha => hchi a (by rw [Finset.mem_range] at ha; omega))
      _ = ∑ a ∈ Finset.range L, ∑ r ∈ Finset.range (L + 1), if r ≤ a then h r else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mem_range] at ha
          rw [← Finset.sum_filter]
          congr 1
          ext r
          simp only [Finset.mem_range, Finset.mem_filter]
          omega
      _ = ∑ r ∈ Finset.range (L + 1), ∑ a ∈ Finset.range L, if r ≤ a then h r else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ Finset.range (L + 1), (L - r) * h r := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 1
          have hfilt : (Finset.range L).filter (fun a => r ≤ a) = Finset.Ico r L := by
            ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]
  calc chi 0 + 2 * ∑ j ∈ Finset.Icc 1 L, chi j
      ≤ (∑ r ∈ Finset.range (L + 1), h r) +
          2 * ∑ r ∈ Finset.range (L + 1), (L - r) * h r := by omega
    _ = ∑ r ∈ Finset.range (L + 1), (2 * (L - r) + 1) * h r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _; ring







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weighted_odd_geom_sum_identity (u : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (1 - u) ^ 2 * (∑ t ∈ Finset.range N, (2 * (t : ℝ) + 1) * u ^ t) =
      1 + u - ((2 * (N : ℝ) + 1) * u ^ N - (2 * (N : ℝ) - 1) * u ^ (N + 1)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp; ring
    · rw [Finset.sum_range_succ, mul_add, ih (by omega)]
      push_cast
      ring




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weighted_odd_geom_sum_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (N : ℕ) :
    (∑ t ∈ Finset.range N, (2 * (t : ℝ) + 1) * u ^ t) ≤ (1 + u) / (1 - u) ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp; positivity
  · have h1u : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
    rw [le_div_iff₀ h1u, mul_comm, weighted_odd_geom_sum_identity u N (by omega)]
    have hrem : 0 ≤ (2 * (N : ℝ) + 1) * u ^ N - (2 * (N : ℝ) - 1) * u ^ (N + 1) := by
      have hrew : (2 * (N : ℝ) + 1) * u ^ N - (2 * (N : ℝ) - 1) * u ^ (N + 1) =
          u ^ N * ((2 * (N : ℝ) + 1) - (2 * (N : ℝ) - 1) * u) := by ring
      rw [hrew]
      apply mul_nonneg (pow_nonneg hu0.le N)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
    linarith






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bihom_saddle_bound_of_nonneg_coeffs (a b : ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ p q, 0 ≤ c p q) {u₀ v₀ G_val : ℝ}
    (hu0 : 0 < u₀) (hu1 : u₀ ≤ 1) (hv0 : 0 < v₀) (hv1 : v₀ ≤ 1)
    (hG : (∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        c p q * u₀ ^ p * v₀ ^ q) ≤ G_val) :
    |∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        (-1 : ℝ) ^ (a - p + (b - q)) * c p q| ≤
      G_val / (u₀ ^ a * v₀ ^ b) := by
  have hden : 0 < u₀ ^ a * v₀ ^ b := mul_pos (pow_pos hu0 a) (pow_pos hv0 b)
  rw [le_div_iff₀ hden]
  calc |∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ (a - p + (b - q)) * c p q| * (u₀ ^ a * v₀ ^ b)
      ≤ (∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), c p q) * (u₀ ^ a * v₀ ^ b) := by
        apply mul_le_mul_of_nonneg_right _ hden.le
        calc |∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
                (-1 : ℝ) ^ (a - p + (b - q)) * c p q|
            ≤ ∑ p ∈ Finset.range (a + 1), |∑ q ∈ Finset.range (b + 1),
                (-1 : ℝ) ^ (a - p + (b - q)) * c p q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
                |(-1 : ℝ) ^ (a - p + (b - q)) * c p q| :=
              Finset.sum_le_sum (fun p _ => Finset.abs_sum_le_sum_abs _ _)
          _ = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), c p q := by
              apply Finset.sum_congr rfl; intro p _
              apply Finset.sum_congr rfl; intro q _
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hc p q)]
    _ = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), c p q * u₀ ^ a * v₀ ^ b := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro q _; ring
    _ ≤ ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), c p q * u₀ ^ p * v₀ ^ q := by
        apply Finset.sum_le_sum; intro p hp
        apply Finset.sum_le_sum; intro q hq
        rw [Finset.mem_range] at hp hq
        have hu_le : u₀ ^ a ≤ u₀ ^ p := pow_le_pow_of_le_one hu0.le hu1 (by omega)
        have hv_le : v₀ ^ b ≤ v₀ ^ q := pow_le_pow_of_le_one hv0.le hv1 (by omega)
        have h1 : c p q * u₀ ^ a ≤ c p q * u₀ ^ p := mul_le_mul_of_nonneg_left hu_le (hc p q)
        exact mul_le_mul h1 hv_le (pow_nonneg hv0.le b) (mul_nonneg (hc p q) (pow_nonneg hu0.le p))
    _ ≤ G_val := hG








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperplane_excision_binom_bound (B : ℕ → ℕ → ℝ)
    (hnonneg : ∀ a r, 0 ≤ B a r)
    (hzero : ∀ r, B 0 r ≤ B 0 0)
    (hstep : ∀ a r, 1 ≤ a → 1 ≤ r → B a r ≤ B a (r - 1) + B (a - 1) (r - 1)) :
    ∀ e L : ℕ, B L e ≤
      ∑ k ∈ Finset.range (min L e + 1), (Nat.choose e k : ℝ) * B (L - k) 0 := by
  intro e
  induction e with
  | zero =>
    intro L; simp
  | succ r ih =>
    intro L
    by_cases hL : L = 0
    · subst hL
      simpa using hzero (r + 1)
    · have h1 := hstep L (r + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have h2 := ih L
      have h3 := ih (L - 1)

      have hpad : ∀ (e' L' : ℕ),
          ∑ k ∈ Finset.range (min L' e' + 1), (Nat.choose e' k : ℝ) * B (L' - k) 0 =
          ∑ k ∈ Finset.range (L' + 1), (Nat.choose e' k : ℝ) * B (L' - k) 0 := by
        intro e' L'
        apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left L' e') 1))
        intro k hk hnot
        rw [Finset.mem_range] at hk hnot
        have hgt : e' < k := by
          have hle : min L' e' + 1 ≤ k := Nat.not_lt.mp hnot
          have : e' ≤ L' ∨ L' ≤ e' := le_total e' L'
          rcases this with h | h
          · rw [min_eq_right h] at hle; omega
          · rw [min_eq_left h] at hle; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hpad r L] at h2
      rw [hpad r (L - 1)] at h3
      rw [hpad (r + 1) L]
      have hsum : (∑ k ∈ Finset.range (L + 1), (Nat.choose r k : ℝ) * B (L - k) 0) +
          (∑ k ∈ Finset.range (L - 1 + 1), (Nat.choose r k : ℝ) * B (L - 1 - k) 0) =
          ∑ k ∈ Finset.range (L + 1), (Nat.choose (r + 1) k : ℝ) * B (L - k) 0 := by
        have hLsub : L - 1 + 1 = L := by omega
        rw [hLsub]
        rw [Finset.sum_range_succ' (f := fun k => (Nat.choose (r + 1) k : ℝ) * B (L - k) 0)]
        rw [Finset.sum_range_succ' (f := fun k => (Nat.choose r k : ℝ) * B (L - k) 0)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have hinner : ∑ k ∈ Finset.range L, (Nat.choose (r + 1) (k + 1) : ℝ) * B (L - (k + 1)) 0 =
            (∑ k ∈ Finset.range L, (Nat.choose r (k + 1) : ℝ) * B (L - (k + 1)) 0) +
            (∑ k ∈ Finset.range L, (Nat.choose r k : ℝ) * B (L - 1 - k) 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          have hsub : L - (k + 1) = L - 1 - k := by omega
          rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
          ring
        rw [hinner]
        ring
      linarith





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperplane_excision_closed_bound (B : ℕ → ℕ → ℝ) (L e : ℕ) {M u₀ : ℝ}
    (hM : 0 ≤ M) (hu0 : 0 < u₀)
    (hnonneg : ∀ a r, 0 ≤ B a r)
    (hzero : ∀ r, B 0 r ≤ B 0 0)
    (hstep : ∀ a r, 1 ≤ a → 1 ≤ r → B a r ≤ B a (r - 1) + B (a - 1) (r - 1))
    (hbase : ∀ a ≤ L, B a 0 ≤ M / u₀ ^ a) :
    B L e ≤ M * (1 + u₀) ^ e / u₀ ^ L := by
  have h1 := hyperplane_excision_binom_bound B hnonneg hzero hstep e L
  have h2 : ∑ k ∈ Finset.range (min L e + 1), (Nat.choose e k : ℝ) * B (L - k) 0 ≤
      ∑ k ∈ Finset.range (min L e + 1), (Nat.choose e k : ℝ) * (M * u₀ ^ k / u₀ ^ L) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hbk := hbase (L - k) (Nat.sub_le L k)
    refine hbk.trans_eq ?_
    have hpow : u₀ ^ (L - k) * u₀ ^ k = u₀ ^ L := by
      have hkL : k ≤ L := by have := min_le_left L e; omega
      rw [← pow_add, Nat.sub_add_cancel hkL]
    rw [div_eq_div_iff (pow_pos hu0 (L - k)).ne' (pow_pos hu0 L).ne']
    calc M * u₀ ^ L = M * (u₀ ^ (L - k) * u₀ ^ k) := by rw [hpow]
      _ = M * u₀ ^ k * u₀ ^ (L - k) := by ring
  have h3 : ∑ k ∈ Finset.range (min L e + 1), (Nat.choose e k : ℝ) * (M * u₀ ^ k / u₀ ^ L) ≤
      ∑ k ∈ Finset.range (e + 1), (Nat.choose e k : ℝ) * (M * u₀ ^ k / u₀ ^ L) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right (min_le_right L e) 1))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hM (pow_nonneg hu0.le k)) (pow_nonneg hu0.le L)))
  have hbinom : ∑ k ∈ Finset.range (e + 1), (Nat.choose e k : ℝ) * (M * u₀ ^ k / u₀ ^ L) =
      M * (1 + u₀) ^ e / u₀ ^ L := by
    have hadd := add_pow u₀ 1 e
    rw [add_comm] at hadd
    simp only [one_pow, mul_one] at hadd
    calc ∑ k ∈ Finset.range (e + 1), (Nat.choose e k : ℝ) * (M * u₀ ^ k / u₀ ^ L)
        = (M / u₀ ^ L) * ∑ k ∈ Finset.range (e + 1), u₀ ^ k * (Nat.choose e k : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = (M / u₀ ^ L) * (1 + u₀) ^ e := by rw [← hadd]
      _ = M * (1 + u₀) ^ e / u₀ ^ L := by ring
  linarith









set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mod2_telescoping_euler_char (N : ℕ) (m t : ℕ → ℤ)
    (ht0 : t 0 = 0) (htN : t N = 0) :
    (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (m i + t (i + 1))) =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (m i - t i) := by
  have hshift : (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * t (i + 1)) =
      -(∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * t i) := by
    induction N with
    | zero => simp
    | succ k _ =>
      have hL : ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * t (i + 1) =
          ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * t (i + 1) := by
        rw [Finset.sum_range_succ, htN, mul_zero, add_zero]
      have hR : ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * t i =
          ∑ i ∈ Finset.range k, (-1 : ℤ) ^ (i + 1) * t (i + 1) := by
        rw [Finset.sum_range_succ', ht0, mul_zero, add_zero]
      rw [hL, hR, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]; ring
  calc ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (m i + t (i + 1))
      = (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * m i) +
          (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * t (i + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
    _ = (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * m i) -
          (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * t i) := by
        rw [hshift, sub_eq_add_neg]
    _ = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (m i - t i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem kappa_exponent_le_three_fourths (L : ℕ) (hL : 1 ≤ L) :
    (L : ℝ) - ((L / 2 - 1 : ℕ) : ℝ) / 2 ≤ (3 : ℝ) * L / 4 + 3 / 4 := by
  have hnat : 4 * L - 2 * (L / 2 - 1) ≤ 3 * L + 3 := by omega
  have hcast : 4 * (L : ℝ) - 2 * ((L / 2 - 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) + 3 := by
    have hle : 2 * (L / 2 - 1) ≤ 4 * L := by omega
    have h1 : (4 * L - 2 * (L / 2 - 1) : ℕ) ≤ 3 * L + 3 := hnat
    have h2 : ((4 * L - 2 * (L / 2 - 1) : ℕ) : ℝ) ≤ (3 * L + 3 : ℕ) := by exact_mod_cast h1
    rw [Nat.cast_sub hle] at h2
    push_cast at h2
    exact h2
  linarith


end PolynomialGoldbach














































namespace PolynomialGoldbach


open Polynomial
open scoped BigOperators


noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg





section MobiusSieving


variable {F : Type} [Field F] [Fintype F]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def squarefreeMonicDivisors (D : Polynomial F) : Finset (Polynomial F) :=
  (monicDivisors D).filter Squarefree


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_squarefreeMonicDivisors {D E : Polynomial F} (hD : D ≠ 0) :
    E ∈ squarefreeMonicDivisors D ↔ E.Monic ∧ E ∣ D ∧ Squarefree E := by
  unfold squarefreeMonicDivisors
  rw [Finset.mem_filter, mem_monicDivisors hD]
  tauto


omit [Fintype F] in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem isCoprime_iff_isUnit_gcd (g D : Polynomial F) :
    IsCoprime g D ↔ IsUnit (EuclideanDomain.gcd g D) := by
  constructor
  · rintro ⟨u, v, huv⟩
    have hd1 : EuclideanDomain.gcd g D ∣ g := EuclideanDomain.gcd_dvd_left g D
    have hd2 : EuclideanDomain.gcd g D ∣ D := EuclideanDomain.gcd_dvd_right g D
    have hd : EuclideanDomain.gcd g D ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hd1 u) (dvd_mul_of_dvd_right hd2 v)
    exact isUnit_of_dvd_one hd
  · intro hu
    obtain ⟨u, hu'⟩ := hu
    have hgcd := EuclideanDomain.gcd_eq_gcd_ab g D
    refine ⟨EuclideanDomain.gcdA g D * (u⁻¹ : (Polynomial F)ˣ),
      EuclideanDomain.gcdB g D * (u⁻¹ : (Polynomial F)ˣ), ?_⟩
    calc EuclideanDomain.gcdA g D * (u⁻¹ : (Polynomial F)ˣ) * g +
          EuclideanDomain.gcdB g D * (u⁻¹ : (Polynomial F)ˣ) * D
        = (g * EuclideanDomain.gcdA g D + D * EuclideanDomain.gcdB g D) *
            (u⁻¹ : (Polynomial F)ˣ) := by ring
      _ = EuclideanDomain.gcd g D * (u⁻¹ : (Polynomial F)ˣ) := by rw [← hgcd]
      _ = (u : Polynomial F) * (u⁻¹ : (Polynomial F)ˣ) := by rw [hu']
      _ = 1 := Units.mul_inv u


omit [Fintype F] in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem normalize_eq_one_iff_isUnit {g : Polynomial F} (hg : g ≠ 0) :
    normalize g = 1 ↔ IsUnit g := by
  constructor
  · intro h
    have hassoc : Associated g 1 := by
      rw [← h]
      exact associated_normalize g
    exact hassoc.isUnit_iff.mpr isUnit_one
  · intro hu
    have hmon : (normalize g).Monic := monic_normalize hg
    have hu' : IsUnit (normalize g) := (associated_normalize g).isUnit_iff.mp hu
    exact eq_one_of_monic_natDegree_zero hmon (natDegree_eq_zero_of_isUnit hu')




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coprime_indicator_eq_sum_squarefreeMonicDivisors {D : Polynomial F} (hD : D ≠ 0)
    (g : Polynomial F) :
    (if IsCoprime g D then (1 : ℝ) else 0) =
      ∑ E ∈ squarefreeMonicDivisors D, if E ∣ g then polyMu E else 0 := by
  let G0 : Polynomial F := EuclideanDomain.gcd g D
  have hG0 : G0 ≠ 0 := by
    intro h0
    exact hD (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  let G : Polynomial F := normalize G0
  have hG_mon : G.Monic := monic_normalize hG0
  have hfilter : (monicDivisors D).filter (· ∣ g) = monicDivisors G := by
    ext E
    rw [Finset.mem_filter, mem_monicDivisors hD, mem_monicDivisors hG_mon.ne_zero]
    constructor
    · rintro ⟨⟨hEm, hED⟩, hEg⟩
      refine ⟨hEm, ?_⟩
      exact (associated_normalize G0).dvd_iff_dvd_right.mp (EuclideanDomain.dvd_gcd hEg hED)
    · rintro ⟨hEm, hEG⟩
      have hEG0 : E ∣ G0 := (associated_normalize G0).dvd_iff_dvd_right.mpr hEG
      exact ⟨⟨hEm, hEG0.trans (EuclideanDomain.gcd_dvd_right g D)⟩,
        hEG0.trans (EuclideanDomain.gcd_dvd_left g D)⟩
  have hsum_sq :
      (∑ E ∈ squarefreeMonicDivisors D, if E ∣ g then polyMu E else 0) =
      ∑ E ∈ monicDivisors D, if E ∣ g then polyMu E else 0 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro E hE hEnot
    have hnsq : ¬Squarefree E := fun h => hEnot (Finset.mem_filter.mpr ⟨hE, h⟩)
    simp [polyMu_eq_zero_of_not_squarefree hnsq]
  rw [hsum_sq, ← Finset.sum_filter, hfilter, sum_monicDivisors_polyMu hG_mon]
  have hiff : IsCoprime g D ↔ G = 1 := by
    rw [isCoprime_iff_isUnit_gcd, ← normalize_eq_one_iff_isUnit hG0]
  simp [hiff]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_coprime_eq_sum_squarefreeMonicDivisors {D a b : Polynomial F} (hD : D ≠ 0)
    (L : ℕ) (f : Polynomial F → ℝ) :
    (∑ w ∈ polyDegLt F L, if IsCoprime (a * w + b) D then f w else 0) =
      ∑ E ∈ squarefreeMonicDivisors D,
        polyMu E * ∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w := by
  have h1 :
      (∑ w ∈ polyDegLt F L, if IsCoprime (a * w + b) D then f w else 0) =
      ∑ w ∈ polyDegLt F L,
        ∑ E ∈ squarefreeMonicDivisors D,
          if E ∣ a * w + b then polyMu E * f w else 0 := by
    apply Finset.sum_congr rfl
    intro w _
    have hind := coprime_indicator_eq_sum_squarefreeMonicDivisors hD (a * w + b)
    have hmul : (if IsCoprime (a * w + b) D then f w else 0) =
        (if IsCoprime (a * w + b) D then (1 : ℝ) else 0) * f w := by
      split_ifs <;> simp
    rw [hmul, hind, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro E _
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_primeDivisors_le_natDegree {D : Polynomial F} (hD : D ≠ 0) :
    (primeDivisors D).card ≤ D.natDegree := by
  have hsp : ∀ p ∈ primeDivisors D, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (mem_primeDivisors hD).mp hp; ⟨h.1, h.2.1⟩
  have hdvd : (∏ p ∈ primeDivisors D, p) ∣ D := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp r hr hne
      apply (hsp p hp).2.coprime_iff_not_dvd.mpr
      intro hpr
      exact hne (eq_of_monic_of_associated (hsp p hp).1 (hsp r hr).1
        ((hsp p hp).2.associated_of_dvd (hsp r hr).2 hpr))
    · intro p hp
      exact ((mem_primeDivisors hD).mp hp).2.2
  have hdeg_prod : (∏ p ∈ primeDivisors D, p).natDegree =
      ∑ p ∈ primeDivisors D, p.natDegree := by
    exact natDegree_prod_of_monic (primeDivisors D) id (fun p hp => (hsp p hp).1)
  calc (primeDivisors D).card
      = ∑ _p ∈ primeDivisors D, 1 := by simp
    _ ≤ ∑ p ∈ primeDivisors D, p.natDegree := by
        apply Finset.sum_le_sum
        intro p hp
        exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hsp p hp).2)
    _ = (∏ p ∈ primeDivisors D, p).natDegree := hdeg_prod.symm
    _ ≤ D.natDegree := natDegree_le_of_dvd hdvd hD



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_squarefreeMonicDivisors_le_two_pow {D : Polynomial F} (hD : D ≠ 0) :
    (squarefreeMonicDivisors D).card ≤ 2 ^ D.natDegree := by
  have hsub : squarefreeMonicDivisors D ⊆ (primeDivisors D).powerset.image (fun s => ∏ p ∈ s, p) := by
    intro E hE
    rw [mem_squarefreeMonicDivisors hD] at hE
    rcases hE with ⟨hEm, hED, hEsq⟩
    rw [Finset.mem_image]
    refine ⟨primeDivisors E, Finset.mem_powerset.mpr ?_,
      (eq_prod_primeDivisors_of_squarefree hEm hEsq).symm⟩
    intro p hp
    have hp' := (mem_primeDivisors hEm.ne_zero).mp hp
    exact (mem_primeDivisors hD).mpr ⟨hp'.1, hp'.2.1, hp'.2.2.trans hED⟩
  calc (squarefreeMonicDivisors D).card
      ≤ ((primeDivisors D).powerset.image (fun s => ∏ p ∈ s, p)).card :=
        Finset.card_le_card hsub
    _ ≤ (primeDivisors D).powerset.card := Finset.card_image_le
    _ = 2 ^ (primeDivisors D).card := Finset.card_powerset _
    _ ≤ 2 ^ D.natDegree := Nat.pow_le_pow_right (by norm_num) (card_primeDivisors_le_natDegree hD)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_coprime_le_sum_squarefreeMonicDivisors {D a b : Polynomial F} (hD : D ≠ 0)
    (L : ℕ) (f : Polynomial F → ℝ) :
    |∑ w ∈ polyDegLt F L, if IsCoprime (a * w + b) D then f w else 0| ≤
      ∑ E ∈ squarefreeMonicDivisors D,
        |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| := by
  rw [sum_coprime_eq_sum_squarefreeMonicDivisors hD L f]
  calc |∑ E ∈ squarefreeMonicDivisors D,
          polyMu E * ∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w|
      ≤ ∑ E ∈ squarefreeMonicDivisors D,
          |polyMu E * ∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ E ∈ squarefreeMonicDivisors D,
          |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| := by
        apply Finset.sum_le_sum
        intro E _
        rw [abs_mul]
        calc |polyMu E| * |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w|
            ≤ 1 * |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| := by
              gcongr
              exact abs_polyMu_le_one E
          _ = |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| := one_mul _



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_coprime_le_two_pow_mul {D a b : Polynomial F} (hD : D ≠ 0)
    (L : ℕ) (f : Polynomial F → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ E ∈ squarefreeMonicDivisors D,
      |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| ≤ B) :
    |∑ w ∈ polyDegLt F L, if IsCoprime (a * w + b) D then f w else 0| ≤
      (2 : ℝ) ^ D.natDegree * B := by
  calc |∑ w ∈ polyDegLt F L, if IsCoprime (a * w + b) D then f w else 0|
      ≤ ∑ E ∈ squarefreeMonicDivisors D,
          |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w| :=
        abs_sum_coprime_le_sum_squarefreeMonicDivisors hD L f
    _ ≤ ∑ _E ∈ squarefreeMonicDivisors D, B := Finset.sum_le_sum hbound
    _ = ((squarefreeMonicDivisors D).card : ℝ) * B := by simp
    _ ≤ (2 : ℝ) ^ D.natDegree * B := by
        gcongr
        exact_mod_cast card_squarefreeMonicDivisors_le_two_pow hD


end MobiusSieving





section AffineCongruence


variable {F : Type} [Field F] [Fintype F]


omit [Fintype F] in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem dvd_of_isCoprime_dvd_mul {a E x : Polynomial F}
    (hcop : IsCoprime a E) (hdvd : E ∣ a * x) : E ∣ x := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨u * k + v * x, ?_⟩
  linear_combination x * huv.symm + u * hk


omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isCoprime_of_dvd_affine {a b E w : Polynomial F}
    (hcop : IsCoprime a b) (hdvd : E ∣ a * w + b) : IsCoprime a E := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨u - v * w, v * k, ?_⟩
  linear_combination huv - v * hk




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem existsUnique_affine_dvd_polyDegLt {a b E : Polynomial F}
    (hE : E.Monic) (hcop : IsCoprime a E) :
    ∃! w₀ : Polynomial F, w₀ ∈ polyDegLt F E.natDegree ∧ E ∣ a * w₀ + b := by
  have ⟨u, v, huv⟩ := hcop
  let w₀ : Polynomial F := (-(u * b)) %ₘ E
  have hw₀_mem : w₀ ∈ polyDegLt F E.natDegree := by
    rw [mem_polyDegLt]
    have hlt := degree_modByMonic_lt (-(u * b)) hE
    rwa [degree_eq_natDegree hE.ne_zero] at hlt
  have hw₀_dvd : E ∣ a * w₀ + b := by
    have hdiv := modByMonic_add_div (-(u * b)) E
    refine ⟨v * b - a * (-(u * b) /ₘ E), ?_⟩
    linear_combination b * huv.symm + a * hdiv
  refine ⟨w₀, ⟨hw₀_mem, hw₀_dvd⟩, ?_⟩
  rintro w₁ ⟨hw₁_mem, hw₁_dvd⟩
  have hsub_dvd : E ∣ a * (w₁ - w₀) := by
    have : a * (w₁ - w₀) = (a * w₁ + b) - (a * w₀ + b) := by ring
    rw [this]
    exact dvd_sub hw₁_dvd hw₀_dvd
  have hdvd_diff : E ∣ w₁ - w₀ := dvd_of_isCoprime_dvd_mul hcop hsub_dvd
  by_contra hne
  have hdiff_ne : w₁ - w₀ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_ge : E.natDegree ≤ (w₁ - w₀).natDegree := natDegree_le_of_dvd hdvd_diff hdiff_ne
  have hdeg_lt : (w₁ - w₀).degree < (E.natDegree : WithBot ℕ) := by
    calc (w₁ - w₀).degree
        ≤ max w₁.degree w₀.degree := degree_sub_le w₁ w₀
      _ < (E.natDegree : WithBot ℕ) :=
          max_lt ((mem_polyDegLt w₁).mp hw₁_mem) ((mem_polyDegLt w₀).mp hw₀_mem)
  rw [degree_eq_natDegree hdiff_ne] at hdeg_lt
  exact absurd (Nat.cast_lt.mp hdeg_lt) (not_lt_of_ge hdeg_ge)


omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_dvd_iff_exists_add_mul {a b E w₀ : Polynomial F}
    (hcop : IsCoprime a E) (hw₀ : E ∣ a * w₀ + b) (w : Polynomial F) :
    E ∣ a * w + b ↔ ∃ u : Polynomial F, w = w₀ + E * u := by
  constructor
  · intro hw
    have hsub : E ∣ a * (w - w₀) := by
      have : a * (w - w₀) = (a * w + b) - (a * w₀ + b) := by ring
      rw [this]
      exact dvd_sub hw hw₀
    obtain ⟨u, hu⟩ := dvd_of_isCoprime_dvd_mul hcop hsub
    exact ⟨u, eq_add_of_sub_eq' hu⟩
  · rintro ⟨u, rfl⟩
    have : a * (w₀ + E * u) + b = (a * w₀ + b) + E * (a * u) := by ring
    rw [this]
    exact dvd_add hw₀ (dvd_mul_right E (a * u))



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem add_mul_mem_polyDegLt_iff {E w₀ : Polynomial F} {L : ℕ}
    (hE : E.Monic) (hEL : E.natDegree ≤ L) (hw₀ : w₀ ∈ polyDegLt F E.natDegree)
    (u : Polynomial F) :
    w₀ + E * u ∈ polyDegLt F L ↔ u ∈ polyDegLt F (L - E.natDegree) := by
  have hw₀_lt_E : w₀.degree < (E.natDegree : WithBot ℕ) := (mem_polyDegLt w₀).mp hw₀
  have hw₀_lt_L : w₀.degree < (L : WithBot ℕ) :=
    lt_of_lt_of_le hw₀_lt_E (Nat.cast_le.mpr hEL)
  rw [mem_polyDegLt, mem_polyDegLt]
  constructor
  · intro hsum
    have hEu_lt : (E * u).degree < (L : WithBot ℕ) := by
      have hsub : E * u = (w₀ + E * u) - w₀ := by ring
      rw [hsub]
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hsum hw₀_lt_L)
    by_cases hu : u = 0
    · simp [hu]
    · have hEu_ne : E * u ≠ 0 := mul_ne_zero hE.ne_zero hu
      rw [degree_eq_natDegree hEu_ne, Nat.cast_lt,
        natDegree_mul hE.ne_zero hu] at hEu_lt
      rw [degree_eq_natDegree hu, Nat.cast_lt]
      omega
  · intro hu_lt
    have hEu_lt : (E * u).degree < (L : WithBot ℕ) := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [degree_eq_natDegree hu, Nat.cast_lt] at hu_lt
        rw [degree_eq_natDegree (mul_ne_zero hE.ne_zero hu), Nat.cast_lt,
          natDegree_mul hE.ne_zero hu]
        omega
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hw₀_lt_L hEu_lt)




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem filter_affine_dvd_eq_image {a b E w₀ : Polynomial F} {L : ℕ}
    (hE : E.Monic) (hcop : IsCoprime a E) (hEL : E.natDegree ≤ L)
    (hw₀_mem : w₀ ∈ polyDegLt F E.natDegree) (hw₀_dvd : E ∣ a * w₀ + b) :
    (polyDegLt F L).filter (fun w => E ∣ a * w + b) =
      (polyDegLt F (L - E.natDegree)).image (fun u => w₀ + E * u) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_image, affine_dvd_iff_exists_add_mul hcop hw₀_dvd]
  constructor
  · rintro ⟨hwL, u, rfl⟩
    exact ⟨u, (add_mul_mem_polyDegLt_iff hE hEL hw₀_mem u).mp hwL, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(add_mul_mem_polyDegLt_iff hE hEL hw₀_mem u).mpr hu, u, rfl⟩




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_filter_affine_dvd_eq_sum_polyDegLt {a b E w₀ : Polynomial F} {L : ℕ}
    (hE : E.Monic) (hcop : IsCoprime a E) (hEL : E.natDegree ≤ L)
    (hw₀_mem : w₀ ∈ polyDegLt F E.natDegree) (hw₀_dvd : E ∣ a * w₀ + b)
    (f : Polynomial F → ℝ) :
    (∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a * w + b), f w) =
      ∑ u ∈ polyDegLt F (L - E.natDegree), f (w₀ + E * u) := by
  rw [filter_affine_dvd_eq_image hE hcop hEL hw₀_mem hw₀_dvd, Finset.sum_image]
  intro u₁ _ u₂ _ heq
  exact mul_left_cancel₀ hE.ne_zero (add_left_cancel heq)




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_filter_affine_dvd_le_one_of_lt {a b E : Polynomial F} {L : ℕ}
    (hE : E.Monic) (hcop : IsCoprime a E) (hLE : L < E.natDegree) :
    ((polyDegLt F L).filter (fun w => E ∣ a * w + b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  rw [Finset.mem_filter] at hw₁ hw₂
  obtain ⟨w₀, _, huniq⟩ := existsUnique_affine_dvd_polyDegLt (b := b) hE hcop
  have hw₁E : w₁ ∈ polyDegLt F E.natDegree := by
    rw [mem_polyDegLt]
    exact lt_trans ((mem_polyDegLt w₁).mp hw₁.1) (Nat.cast_lt.mpr hLE)
  have hw₂E : w₂ ∈ polyDegLt F E.natDegree := by
    rw [mem_polyDegLt]
    exact lt_trans ((mem_polyDegLt w₂).mp hw₂.1) (Nat.cast_lt.mpr hLE)
  rw [huniq w₁ ⟨hw₁E, hw₁.2⟩, huniq w₂ ⟨hw₂E, hw₂.2⟩]


end AffineCongruence





section MultivariateDiscriminant


variable {F : Type} [Field F]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def genericAffinePoly (a b : Polynomial F) (L : ℕ) : Polynomial (MvPolynomial (Fin L) F) :=
  a.map MvPolynomial.C * (∑ i : Fin L, Polynomial.monomial i.val (MvPolynomial.X i)) +
    b.map MvPolynomial.C



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affineDiscrMvPoly (a b : Polynomial F) (L : ℕ) : MvPolynomial (Fin L) F :=
  (genericAffinePoly a b L).discr


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem degree_genericW_lt (L : ℕ) :
    (∑ i : Fin L, Polynomial.monomial i.val (MvPolynomial.X i : MvPolynomial (Fin L) F)).degree <
      (L : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial]
  have hne : i.val ≠ j := ne_of_lt (lt_of_lt_of_le i.isLt hj)
  simp [hne]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem monic_and_natDegree_genericAffinePoly {a b : Polynomial F} {L : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + L ≤ b.natDegree) :
    (genericAffinePoly a b L).Monic ∧ (genericAffinePoly a b L).natDegree = b.natDegree := by
  have hbC : (b.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F)).Monic :=
    hb.map MvPolynomial.C
  have hbC_deg : (b.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F)).natDegree = b.natDegree :=
    natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin L) F) b
  have hmul_lt :
      (a.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F) *
        ∑ i : Fin L, Polynomial.monomial i.val (MvPolynomial.X i)).degree <
      (b.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F)).degree := by
    rw [degree_eq_natDegree hbC.ne_zero, hbC_deg]
    by_cases ha : a = 0
    · simp [ha]
    · have haC_deg : (a.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F)).degree =
          (a.natDegree : WithBot ℕ) := by
        rw [degree_map_eq_of_injective (MvPolynomial.C_injective (Fin L) F), degree_eq_natDegree ha]
      calc (a.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F) *
              ∑ i : Fin L, Polynomial.monomial i.val (MvPolynomial.X i)).degree
          ≤ (a.map (MvPolynomial.C : F →+* MvPolynomial (Fin L) F)).degree +
              (∑ i : Fin L, Polynomial.monomial i.val
                (MvPolynomial.X i : MvPolynomial (Fin L) F)).degree := degree_mul_le _ _
        _ < (a.natDegree : WithBot ℕ) + (L : WithBot ℕ) := by
            rw [haC_deg]
            exact WithBot.add_lt_add_left WithBot.coe_ne_bot (degree_genericW_lt L)
        _ = ((a.natDegree + L : ℕ) : WithBot ℕ) := by simp
        _ ≤ (b.natDegree : WithBot ℕ) := Nat.cast_le.mpr hdeg
  have hmon : (genericAffinePoly a b L).Monic := by
    unfold genericAffinePoly
    rw [add_comm]
    exact hbC.add_of_left hmul_lt
  have hnd : (genericAffinePoly a b L).natDegree = b.natDegree := by
    unfold genericAffinePoly
    rw [add_comm, natDegree_add_eq_left_of_degree_lt hmul_lt, hbC_deg]
  exact ⟨hmon, hnd⟩


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem map_eval_genericAffinePoly (a b : Polynomial F) (L : ℕ) (c : Fin L → F) :
    (genericAffinePoly a b L).map (MvPolynomial.eval c) =
      a * (∑ i : Fin L, Polynomial.monomial i.val (c i)) + b := by
  unfold genericAffinePoly
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map]
  have hcomp : (MvPolynomial.eval c).comp (MvPolynomial.C : F →+* MvPolynomial (Fin L) F) =
      RingHom.id F := by
    ext x
    simp
  rw [hcomp, Polynomial.map_id, Polynomial.map_id, Polynomial.map_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Polynomial.map_monomial]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eval_affineDiscrMvPoly {a b : Polynomial F} {L : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + L ≤ b.natDegree) (c : Fin L → F) :
    MvPolynomial.eval c (affineDiscrMvPoly a b L) =
      (a * (∑ i : Fin L, Polynomial.monomial i.val (c i)) + b).discr := by
  let P := genericAffinePoly a b L
  let ev := MvPolynomial.eval c
  let w := ∑ i : Fin L, Polynomial.monomial i.val (c i)
  have hPmap : P.map ev = a * w + b := map_eval_genericAffinePoly a b L c
  obtain ⟨hPmon, hPdeg⟩ := monic_and_natDegree_genericAffinePoly hb hdeg
  have hfw_mon : (a * w + b).Monic := by
    rw [← hPmap]
    exact hPmon.map ev
  have hfw_deg : (a * w + b).natDegree = b.natDegree := by
    rw [← hPmap, hPmon.natDegree_map ev, hPdeg]
  by_cases h0 : b.natDegree = 0
  · have hP0 : P = 1 := eq_one_of_monic_natDegree_zero hPmon (hPdeg.trans h0)
    have hfw0 : a * w + b = 1 := eq_one_of_monic_natDegree_zero hfw_mon (hfw_deg.trans h0)
    have hd1 : (1 : Polynomial (MvPolynomial (Fin L) F)).discr = 1 := by
      rw [← C_1, discr_C]
    have hd2 : (1 : Polynomial F).discr = 1 := by
      rw [← C_1, discr_C]
    change ev P.discr = (a * w + b).discr
    rw [hP0, hfw0, hd1, hd2, map_one]
  · have hbpos : 0 < b.natDegree := Nat.pos_of_ne_zero h0
    have hPpos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (hPdeg ▸ hbpos)
    have hfwpos : 0 < (a * w + b).degree := natDegree_pos_iff_degree_pos.mp (hfw_deg ▸ hbpos)
    have hresP := resultant_deriv hPpos
    have hresfw := resultant_deriv hfwpos
    rw [hPmon.leadingCoeff, mul_one, hPdeg] at hresP
    rw [hfw_mon.leadingCoeff, mul_one, hfw_deg] at hresfw
    have hmap_res : ev (resultant P P.derivative b.natDegree (b.natDegree - 1)) =
        resultant (a * w + b) (a * w + b).derivative b.natDegree (b.natDegree - 1) := by
      rw [← resultant_map_map, ← Polynomial.derivative_map, hPmap]
    rw [hresP, hresfw, map_mul, map_pow, map_neg, map_one] at hmap_res
    let s : F := (-1 : F) ^ (b.natDegree * (b.natDegree - 1) / 2)
    have hs2 : s * s = 1 := by
      dsimp only [s]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    change ev P.discr = (a * w + b).discr
    calc ev P.discr
        = s * (s * ev P.discr) := by rw [← mul_assoc, hs2, one_mul]
      _ = s * (s * (a * w + b).discr) := by rw [hmap_res]
      _ = (a * w + b).discr := by rw [← mul_assoc, hs2, one_mul]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eval_affineDiscrMvPoly_of_mem_polyDegLt [Fintype F] {a b : Polynomial F} {L : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + L ≤ b.natDegree)
    {w : Polynomial F} (hw : w ∈ polyDegLt F L) :
    MvPolynomial.eval (fun i : Fin L => w.coeff i.val) (affineDiscrMvPoly a b L) =
      (a * w + b).discr := by
  have hw_eq : (∑ i : Fin L, Polynomial.monomial i.val (w.coeff i.val)) = w := by
    ext j
    rw [finsetSum_coeff]
    by_cases hj : j < L
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin L)]
      · simp
      · intro i _ hi
        have hne : i.val ≠ j := fun h => hi (Fin.ext h)
        simp [coeff_monomial, hne]
      · simp
    · rw [(Polynomial.degree_lt_iff_coeff_zero w L).mp ((mem_polyDegLt w).mp hw) j (Nat.le_of_not_lt hj)]
      apply Finset.sum_eq_zero
      intro i _
      have hne : i.val ≠ j := fun h => hj (h ▸ i.isLt)
      simp [coeff_monomial, hne]
  rw [eval_affineDiscrMvPoly hb hdeg, hw_eq]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem totalDegree_finset_sum_le {ι σ : Type*} {s : Finset ι}
    {f : ι → MvPolynomial σ F} {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem totalDegree_finset_prod_le {ι σ : Type*} {s : Finset ι}
    (f : ι → MvPolynomial σ F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem totalDegree_coeff_genericAffinePoly_le (a b : Polynomial F) (L k : ℕ) :
    ((genericAffinePoly a b L).coeff k).totalDegree ≤ 1 := by
  unfold genericAffinePoly
  rw [coeff_add, coeff_map]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · rw [Finset.mul_sum, finsetSum_coeff]
    apply totalDegree_finset_sum_le
    intro i _
    rw [Polynomial.coeff_mul]
    apply totalDegree_finset_sum_le
    intro x _
    rw [coeff_map, coeff_monomial, Finsupp.single_apply]
    split_ifs
    · calc (MvPolynomial.C (a.coeff x.1) * (MvPolynomial.X i : MvPolynomial (Fin L) F)).totalDegree
          ≤ (MvPolynomial.C (a.coeff x.1) : MvPolynomial (Fin L) F).totalDegree +
              (MvPolynomial.X i : MvPolynomial (Fin L) F).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by
            gcongr
            · simp
            · rw [MvPolynomial.totalDegree_X]
        _ = 1 := rfl
    · simp
  · simp


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem totalDegree_coeff_deriv_genericAffinePoly_le (a b : Polynomial F) (L k : ℕ) :
    ((genericAffinePoly a b L).derivative.coeff k).totalDegree ≤ 1 := by
  rw [coeff_derivative]
  calc ((genericAffinePoly a b L).coeff (k + 1) * (↑k + 1)).totalDegree
      ≤ ((genericAffinePoly a b L).coeff (k + 1)).totalDegree +
          ((↑k + 1 : MvPolynomial (Fin L) F)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + 0 := by
        gcongr
        · exact totalDegree_coeff_genericAffinePoly_le a b L (k + 1)
        · have hnat : (↑k + 1 : MvPolynomial (Fin L) F) = MvPolynomial.C ((k + 1 : ℕ) : F) := by
            simp
          rw [hnat, MvPolynomial.totalDegree_C]
    _ = 1 := rfl



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem totalDegree_affineDiscrMvPoly_le {a b : Polynomial F} {L : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + L ≤ b.natDegree) :
    (affineDiscrMvPoly a b L).totalDegree ≤ 2 * b.natDegree - 2 := by
  let P := genericAffinePoly a b L
  obtain ⟨hPmon, hPdeg⟩ := monic_and_natDegree_genericAffinePoly hb hdeg
  by_cases h0 : b.natDegree = 0
  · have hP0 : P = 1 := eq_one_of_monic_natDegree_zero hPmon (hPdeg.trans h0)
    change P.discr.totalDegree ≤ 2 * b.natDegree - 2
    rw [hP0, ← C_1, discr_C]
    simp
  · have hPn0 : P.natDegree ≠ 0 := by
      change (genericAffinePoly a b L).natDegree ≠ 0
      rw [hPdeg]
      exact h0
    have hsign_deg :
        ((-1 : MvPolynomial (Fin L) F) ^ (P.natDegree * (P.natDegree - 1) / 2)).totalDegree = 0 := by
      have hC : (-1 : MvPolynomial (Fin L) F) ^ (P.natDegree * (P.natDegree - 1) / 2) =
          MvPolynomial.C ((-1 : F) ^ (P.natDegree * (P.natDegree - 1) / 2)) := by
        simp
      rw [hC, MvPolynomial.totalDegree_C]
    change (P.sylvesterDeriv.det *
      (-1 : MvPolynomial (Fin L) F) ^ (P.natDegree * (P.natDegree - 1) / 2)).totalDegree ≤
      2 * b.natDegree - 2
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [hsign_deg, add_zero, Matrix.det_apply]
    apply totalDegree_finset_sum_le
    intro σ _
    have hsmul :
        (Equiv.Perm.sign σ • ∏ i : Fin (P.natDegree - 1 + P.natDegree),
          P.sylvesterDeriv (σ i) i).totalDegree ≤
        (∏ i : Fin (P.natDegree - 1 + P.natDegree), P.sylvesterDeriv (σ i) i).totalDegree := by
      rw [Units.smul_def, zsmul_eq_mul]
      have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin L) F) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [hC, MvPolynomial.totalDegree_C, zero_add]
    refine le_trans hsmul (le_trans (totalDegree_finset_prod_le _) ?_)
    let lastRow : Fin (P.natDegree - 1 + P.natDegree) := ⟨2 * P.natDegree - 2, by omega⟩
    let i₀ : Fin (P.natDegree - 1 + P.natDegree) := σ.symm lastRow
    have hlast_deg : (P.sylvesterDeriv (σ i₀) i₀).totalDegree = 0 := by
      have hσi₀ : σ i₀ = lastRow := σ.apply_symm_apply lastRow
      rw [hσi₀]
      unfold sylvesterDeriv
      simp only [hPn0, ↓reduceDIte, lastRow, Matrix.updateRow_self]
      split_ifs
      · simp
      · have hC : (P.natDegree : MvPolynomial (Fin L) F) = MvPolynomial.C (P.natDegree : F) := by
          simp
        rw [hC, MvPolynomial.totalDegree_C]
      · simp
    have hother_deg : ∀ i : Fin (P.natDegree - 1 + P.natDegree),
        (P.sylvesterDeriv (σ i) i).totalDegree ≤ 1 := by
      intro i
      unfold sylvesterDeriv
      simp only [hPn0, ↓reduceDIte]
      by_cases hrow : σ i = lastRow
      · rw [hrow]; simp only [lastRow, Matrix.updateRow_self]
        split_ifs
        · simp
        · have hC : (P.natDegree : MvPolynomial (Fin L) F) = MvPolynomial.C (P.natDegree : F) := by
            simp
          rw [hC, MvPolynomial.totalDegree_C]
          exact Nat.zero_le 1
        · simp
      · rw [Matrix.updateRow_ne (show σ i ≠ ⟨2 * P.natDegree - 2, by omega⟩ from hrow)]
        unfold sylvester
        rw [Matrix.of_apply]
        induction i using Fin.addCases with
        | left j₁ =>
          rw [Fin.addCases_left]
          split_ifs
          · exact totalDegree_coeff_genericAffinePoly_le a b L _
          · simp
        | right j₁ =>
          rw [Fin.addCases_right]
          split_ifs
          · exact totalDegree_coeff_deriv_genericAffinePoly_le a b L _
          · simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlast_deg, zero_add]
    calc (∑ i ∈ Finset.univ.erase i₀, (P.sylvesterDeriv (σ i) i).totalDegree)
        ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum (fun i _ => hother_deg i)
      _ = (Finset.univ.erase i₀).card := by simp
      _ = 2 * b.natDegree - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, hPdeg]
          omega



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem totalDegree_affineDiscrMvPoly_le_two_mul {a b : Polynomial F} {L : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + L ≤ b.natDegree) :
    (affineDiscrMvPoly a b L).totalDegree ≤ 2 * b.natDegree :=
  (totalDegree_affineDiscrMvPoly_le hb hdeg).trans (Nat.sub_le _ _)


end MultivariateDiscriminant





section Reduction





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def UnrestrictedAffineDiscrCharSumBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (m : ℕ) (a₁ b₁ : Polynomial F),
    13 ≤ m → a₁ ≠ 0 → b₁.Monic →
    a₁.natDegree + m ≤ b₁.natDegree →
    (|∑ u ∈ polyDegLt F m, (quadraticChar F (a₁ * u + b₁).discr : ℝ)| ≤
      (10 : ℝ) ^ (m + 2 * b₁.natDegree + 1) * (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3)) ∧
    (∀ (a₂ b₂ : Polynomial F),
      a₂ ≠ 0 → b₂.Monic →
      a₁ * b₂ - a₂ * b₁ ≠ 0 →
      a₂.natDegree + m ≤ b₂.natDegree →
      |∑ u ∈ polyDegLt F m,
        (quadraticChar F ((a₁ * u + b₁).discr * (a₂ * u + b₂).discr) : ℝ)| ≤
      (10 : ℝ) ^ (m + 2 * (b₁.natDegree + b₂.natDegree) + 1) *
        (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3))


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem abs_quadraticChar_le_one {F : Type} [Field F] [Fintype F] (x : F) :
    |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hsq : ((quadraticChar F x : ℝ)) ^ 2 = 1 := by
      have h1 : (quadraticChar F x) ^ 2 = 1 := quadraticChar_sq_one hx
      exact_mod_cast h1
    have habs : |(quadraticChar F x : ℝ)| ^ 2 = 1 := by
      rw [sq_abs, hsq]
    nlinarith [abs_nonneg (quadraticChar F x : ℝ)]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem abs_sum_quadraticChar_le_pow {F : Type} [Field F] [Fintype F]
    (m : ℕ) (g : Polynomial F → F) :
    |∑ u ∈ polyDegLt F m, (quadraticChar F (g u) : ℝ)| ≤ (Fintype.card F : ℝ) ^ m := by
  calc |∑ u ∈ polyDegLt F m, (quadraticChar F (g u) : ℝ)|
      ≤ ∑ u ∈ polyDegLt F m, |(quadraticChar F (g u) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ polyDegLt F m, (1 : ℝ) :=
        Finset.sum_le_sum (fun u _ => abs_quadraticChar_le_one (g u))
    _ = (Fintype.card F : ℝ) ^ m := by simp [card_polyDegLt]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem discriminantCharSumEstimate_of_unrestricted
    (hU : UnrestrictedAffineDiscrCharSumBound) :
    DiscriminantCharSumEstimate := by
  intro F _ _ q hodd hq D L a₁ b₁ hL hD ha₁ hb₁ hcop₁ hdeg₁
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hpow_le_rpow : ∀ m : ℕ, m ≤ 12 → m ≤ L →
      (q : ℝ) ^ m ≤ (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
    intro m hm12 hmL
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have hmR : (m : ℝ) ≤ 12 := by exact_mod_cast hm12
    have hmLR : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
    linarith
  have h1_le_rpow : (1 : ℝ) ≤ (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
    calc (1 : ℝ) = (q : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by positivity)
  constructor
  ·                            
    let B₁ : ℝ := (10 : ℝ) ^ (L + 2 * b₁.natDegree + 1) * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3)
    have hB₁_nonneg : 0 ≤ B₁ := by positivity
    have hperE : ∀ E ∈ squarefreeMonicDivisors D,
        |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁),
          (quadraticChar F (a₁ * w + b₁).discr : ℝ)| ≤ B₁ := by
      intro E hE
      obtain ⟨hEm, _hED, _hEsq⟩ := (mem_squarefreeMonicDivisors hD).mp hE
      by_cases hcopE : IsCoprime a₁ E
      · by_cases hEL : E.natDegree ≤ L
        · obtain ⟨w₀, ⟨hw₀_mem, hw₀_dvd⟩, _⟩ := existsUnique_affine_dvd_polyDegLt (b := b₁) hEm hcopE
          rw [sum_filter_affine_dvd_eq_sum_polyDegLt hEm hcopE hEL hw₀_mem hw₀_dvd]
          let m := L - E.natDegree
          have hmL : m ≤ L := Nat.sub_le L E.natDegree
          by_cases hm12 : m ≤ 12
          · calc |∑ u ∈ polyDegLt F m,
                    (quadraticChar F (a₁ * (w₀ + E * u) + b₁).discr : ℝ)|
                ≤ (q : ℝ) ^ m := abs_sum_quadraticChar_le_pow m _
              _ ≤ (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := hpow_le_rpow m hm12 hmL
              _ = 1 * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := (one_mul _).symm
              _ ≤ B₁ := by
                  dsimp only [B₁]
                  gcongr
                  exact one_le_pow₀ (by norm_num)
          · have hm13 : 13 ≤ m := by omega
            have hw₀_L : w₀ ∈ polyDegLt F L := by
              rw [mem_polyDegLt]
              exact lt_of_lt_of_le ((mem_polyDegLt w₀).mp hw₀_mem) (Nat.cast_le.mpr hEL)
            have ha₁' : a₁ * E ≠ 0 := mul_ne_zero ha₁ hEm.ne_zero
            have hb₁' : (a₁ * w₀ + b₁).Monic := (monic_affine_iff hdeg₁ hw₀_L).mpr hb₁
            have hb₁'_deg : (a₁ * w₀ + b₁).natDegree = b₁.natDegree :=
              natDegree_affine_eq hdeg₁ hw₀_L
            have hdeg₁' : (a₁ * E).natDegree + m ≤ (a₁ * w₀ + b₁).natDegree := by
              rw [natDegree_mul ha₁ hEm.ne_zero, hb₁'_deg]
              omega
            have heq_sum :
                (∑ u ∈ polyDegLt F m, (quadraticChar F (a₁ * (w₀ + E * u) + b₁).discr : ℝ)) =
                ∑ u ∈ polyDegLt F m, (quadraticChar F ((a₁ * E) * u + (a₁ * w₀ + b₁)).discr : ℝ) := by
              apply Finset.sum_congr rfl
              intro u _
              congr 3
              ring
            rw [heq_sum]
            have hU1 := (hU F hodd hq m (a₁ * E) (a₁ * w₀ + b₁) hm13 ha₁' hb₁' hdeg₁').1
            calc |∑ u ∈ polyDegLt F m,
                    (quadraticChar F ((a₁ * E) * u + (a₁ * w₀ + b₁)).discr : ℝ)|
                ≤ (10 : ℝ) ^ (m + 2 * (a₁ * w₀ + b₁).natDegree + 1) *
                    (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3) := hU1
              _ ≤ B₁ := by
                  dsimp only [B₁]
                  rw [hb₁'_deg]
                  apply mul_le_mul
                  · exact pow_le_pow_right₀ (by norm_num) (by omega)
                  · exact Real.rpow_le_rpow_of_exponent_le hq1 (by
                      have hmLR : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
                      linarith)
                  · positivity
                  · positivity
        · have hLE : L < E.natDegree := Nat.lt_of_not_ge hEL
          have hcard := card_filter_affine_dvd_le_one_of_lt (a := a₁) (b := b₁) hEm hcopE hLE
          calc |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁),
                  (quadraticChar F (a₁ * w + b₁).discr : ℝ)|
              ≤ ∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁),
                  |(quadraticChar F (a₁ * w + b₁).discr : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁), (1 : ℝ) :=
                Finset.sum_le_sum (fun w _ => abs_quadraticChar_le_one _)
            _ = (((polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁)).card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hcard
            _ ≤ 1 * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by rw [one_mul]; exact h1_le_rpow
            _ ≤ B₁ := by
                dsimp only [B₁]
                gcongr
                exact one_le_pow₀ (by norm_num)
      · have hempty : (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _ hdvd
          exact hcopE (isCoprime_of_dvd_affine hcop₁ hdvd)
        rw [hempty, Finset.sum_empty, abs_zero]
        exact hB₁_nonneg
    calc |∑ w ∈ polyDegLt F L,
            if IsCoprime (a₁ * w + b₁) D then
              (quadraticChar F (a₁ * w + b₁).discr : ℝ) else 0|
        ≤ (2 : ℝ) ^ D.natDegree * B₁ :=
          abs_sum_coprime_le_two_pow_mul hD L _ hB₁_nonneg hperE
      _ ≤ (10 : ℝ) ^ D.natDegree * B₁ := by gcongr; norm_num
      _ = (10 : ℝ) ^ (L + 2 * b₁.natDegree + D.natDegree + 1) *
            (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
          dsimp only [B₁]
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
  ·                            
    intro a₂ b₂ ha₂ hb₂ _hcop12 _hcopD hdet hdeg₂
    let B₂ : ℝ := (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + 1) *
      (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3)
    have hB₂_nonneg : 0 ≤ B₂ := by positivity
    have hperE : ∀ E ∈ squarefreeMonicDivisors D,
        |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁),
          (quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ)| ≤ B₂ := by
      intro E hE
      obtain ⟨hEm, _hED, _hEsq⟩ := (mem_squarefreeMonicDivisors hD).mp hE
      by_cases hcopE : IsCoprime a₁ E
      · by_cases hEL : E.natDegree ≤ L
        · obtain ⟨w₀, ⟨hw₀_mem, hw₀_dvd⟩, _⟩ := existsUnique_affine_dvd_polyDegLt (b := b₁) hEm hcopE
          rw [sum_filter_affine_dvd_eq_sum_polyDegLt hEm hcopE hEL hw₀_mem hw₀_dvd]
          let m := L - E.natDegree
          have hmL : m ≤ L := Nat.sub_le L E.natDegree
          by_cases hm12 : m ≤ 12
          · calc |∑ u ∈ polyDegLt F m,
                    (quadraticChar F ((a₁ * (w₀ + E * u) + b₁).discr *
                      (a₂ * (w₀ + E * u) + b₂).discr) : ℝ)|
                ≤ (q : ℝ) ^ m := abs_sum_quadraticChar_le_pow m _
              _ ≤ (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := hpow_le_rpow m hm12 hmL
              _ = 1 * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := (one_mul _).symm
              _ ≤ B₂ := by
                  dsimp only [B₂]
                  gcongr
                  exact one_le_pow₀ (by norm_num)
          · have hm13 : 13 ≤ m := by omega
            have hw₀_L : w₀ ∈ polyDegLt F L := by
              rw [mem_polyDegLt]
              exact lt_of_lt_of_le ((mem_polyDegLt w₀).mp hw₀_mem) (Nat.cast_le.mpr hEL)
            have ha₁' : a₁ * E ≠ 0 := mul_ne_zero ha₁ hEm.ne_zero
            have ha₂' : a₂ * E ≠ 0 := mul_ne_zero ha₂ hEm.ne_zero
            have hb₁' : (a₁ * w₀ + b₁).Monic := (monic_affine_iff hdeg₁ hw₀_L).mpr hb₁
            have hb₂' : (a₂ * w₀ + b₂).Monic := (monic_affine_iff hdeg₂ hw₀_L).mpr hb₂
            have hb₁'_deg : (a₁ * w₀ + b₁).natDegree = b₁.natDegree :=
              natDegree_affine_eq hdeg₁ hw₀_L
            have hb₂'_deg : (a₂ * w₀ + b₂).natDegree = b₂.natDegree :=
              natDegree_affine_eq hdeg₂ hw₀_L
            have hdeg₁' : (a₁ * E).natDegree + m ≤ (a₁ * w₀ + b₁).natDegree := by
              rw [natDegree_mul ha₁ hEm.ne_zero, hb₁'_deg]
              omega
            have hdeg₂' : (a₂ * E).natDegree + m ≤ (a₂ * w₀ + b₂).natDegree := by
              rw [natDegree_mul ha₂ hEm.ne_zero, hb₂'_deg]
              omega
            have hdet' : (a₁ * E) * (a₂ * w₀ + b₂) - (a₂ * E) * (a₁ * w₀ + b₁) ≠ 0 := by
              have hident : (a₁ * E) * (a₂ * w₀ + b₂) - (a₂ * E) * (a₁ * w₀ + b₁) = E * D := by
                linear_combination E * hdet
              rw [hident]
              exact mul_ne_zero hEm.ne_zero hD
            have heq_sum :
                (∑ u ∈ polyDegLt F m,
                  (quadraticChar F ((a₁ * (w₀ + E * u) + b₁).discr *
                    (a₂ * (w₀ + E * u) + b₂).discr) : ℝ)) =
                ∑ u ∈ polyDegLt F m,
                  (quadraticChar F (((a₁ * E) * u + (a₁ * w₀ + b₁)).discr *
                    ((a₂ * E) * u + (a₂ * w₀ + b₂)).discr) : ℝ) := by
              apply Finset.sum_congr rfl
              intro u _
              have h1 : a₁ * (w₀ + E * u) + b₁ = (a₁ * E) * u + (a₁ * w₀ + b₁) := by ring
              have h2 : a₂ * (w₀ + E * u) + b₂ = (a₂ * E) * u + (a₂ * w₀ + b₂) := by ring
              rw [h1, h2]
            rw [heq_sum]
            have hU2 := (hU F hodd hq m (a₁ * E) (a₁ * w₀ + b₁) hm13 ha₁' hb₁' hdeg₁').2
              (a₂ * E) (a₂ * w₀ + b₂) ha₂' hb₂' hdet' hdeg₂'
            calc |∑ u ∈ polyDegLt F m,
                    (quadraticChar F (((a₁ * E) * u + (a₁ * w₀ + b₁)).discr *
                      ((a₂ * E) * u + (a₂ * w₀ + b₂)).discr) : ℝ)|
                ≤ (10 : ℝ) ^ (m + 2 * ((a₁ * w₀ + b₁).natDegree + (a₂ * w₀ + b₂).natDegree) + 1) *
                    (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3) := hU2
              _ ≤ B₂ := by
                  dsimp only [B₂]
                  rw [hb₁'_deg, hb₂'_deg]
                  apply mul_le_mul
                  · exact pow_le_pow_right₀ (by norm_num) (by omega)
                  · exact Real.rpow_le_rpow_of_exponent_le hq1 (by
                      have hmLR : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
                      linarith)
                  · positivity
                  · positivity
        · have hLE : L < E.natDegree := Nat.lt_of_not_ge hEL
          have hcard := card_filter_affine_dvd_le_one_of_lt (a := a₁) (b := b₁) hEm hcopE hLE
          calc |∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁),
                  (quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ)|
              ≤ ∑ w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁),
                  |(quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _w ∈ (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁), (1 : ℝ) :=
                Finset.sum_le_sum (fun w _ => abs_quadraticChar_le_one _)
            _ = (((polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁)).card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hcard
            _ ≤ 1 * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by rw [one_mul]; exact h1_le_rpow
            _ ≤ B₂ := by
                dsimp only [B₂]
                gcongr
                exact one_le_pow₀ (by norm_num)
      · have hempty : (polyDegLt F L).filter (fun w => E ∣ a₁ * w + b₁) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _ hdvd
          exact hcopE (isCoprime_of_dvd_affine hcop₁ hdvd)
        rw [hempty, Finset.sum_empty, abs_zero]
        exact hB₂_nonneg
    calc |∑ w ∈ polyDegLt F L,
            if IsCoprime (a₁ * w + b₁) D then
              (quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ) else 0|
        ≤ (2 : ℝ) ^ D.natDegree * B₂ :=
          abs_sum_coprime_le_two_pow_mul hD L _ hB₂_nonneg hperE
      _ ≤ (10 : ℝ) ^ D.natDegree * B₂ := by gcongr; norm_num
      _ = (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
            (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
          dsimp only [B₂]
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega


end Reduction


end


end PolynomialGoldbach

end
end
