import Mathlib

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset

def win (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n

def rough (n x : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ x

def Rset (n : ℕ) : Finset ℕ :=
  (win n).filter fun q => Nat.Prime q ∧ rough n (n - q)

def hit (n q : ℕ) : Prop :=
  ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2 ∧ p ∣ n - q

def Aset (n : ℕ) : Finset ℕ :=
  (Rset n).filter (hit n)

def Dset (n : ℕ) : Finset ℕ :=
  (Rset n).filter fun q => ¬ Nat.Prime (n - q)

def Gset (n : ℕ) : Finset ℕ :=
  (Rset n).filter fun q => Nat.Prime (n - q)

def scale (n : ℕ) : ℝ :=
  (n : ℝ) / (Real.log n) ^ 2

/-- Semiprime predicate with distinct prime factors and smaller factor `> Y^(1/3)`. -/
def isD (Y x : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Y < p₁ ^ 3 ∧ p₁ < p₂ ∧ x = p₁ * p₂

/-- Hit semiprime predicate: `isD` with `p₁^5 ≤ Y^2`. -/
def isA (Y x : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Y < p₁ ^ 3 ∧ p₁ ^ 5 ≤ Y ^ 2 ∧ p₁ < p₂ ∧ x = p₁ * p₂

/-- Frozen box endpoints for micro-interval `[Y, Y + s)`. -/
def boxA (Y s : ℕ) : ℕ := (Y + s) / 2 + 1
def boxB (Y : ℕ) : ℕ := 3 * Y / 4
def boxC (Y : ℕ) : ℕ := Y / 4 - 1
def boxD (Y s : ℕ) : ℕ := (Y + s) / 2

/-- Prime factor sets for weighted semiprime sums. -/
def PsetD (Y d : ℕ) : Finset ℕ :=
  (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ d).filter (fun p => p.Prime ∧ p ^ 2 < d)

def PsetA (Y d : ℕ) : Finset ℕ :=
  (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ d).filter (fun p => p.Prime ∧ p ^ 5 ≤ Y ^ 2 ∧ p ^ 2 < d)

/-- Weighted right-hand-side functions supported on `Ioc c d`. -/
def fG (Y x : ℕ) : ℝ :=
  Λ x / Real.log (Y : ℝ)

def fSemi (Y c d : ℕ) (P : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ p₁ ∈ P,
    if p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁
    then Λ (x / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ))
    else 0

def fD (Y c d : ℕ) (x : ℕ) : ℝ := fSemi Y c d (PsetD Y d) x
def fA (Y c d : ℕ) (x : ℕ) : ℝ := fSemi Y c d (PsetA Y d) x

/-- Smooth (main-term) right-hand-side functions supported on `Ioc c d`. -/
def gG (Y : ℕ) (_x : ℕ) : ℝ :=
  1 / Real.log (Y : ℝ)

def gSemi (Y c d : ℕ) (P : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ p₁ ∈ P,
    if p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁
    then 1 / Real.log ((Y : ℝ) / (p₁ : ℝ))
    else 0

def gD (Y c d : ℕ) (x : ℕ) : ℝ := gSemi Y c d (PsetD Y d) x
def gA (Y c d : ℕ) (x : ℕ) : ℝ := gSemi Y c d (PsetA Y d) x

/-- Weighted binary convolution `(1 / log Y) * ∑_{q ∈ (a, b]} Λ(q) f(n - q)`. -/
def wConv (Y a b c d : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.log (Y : ℝ)) *
    ∑ q ∈ Ioc a b, Λ q * (if n - q ∈ Ioc c d then f (n - q) else 0)

lemma card_Rset_eq_Gset_add_Dset (n : ℕ) :
    (Rset n).card = (Gset n).card + (Dset n).card := by
  unfold Gset Dset
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
    Finset.filter_union_filter_not_eq]

lemma mem_box_implies_win {Y s n q : ℕ} (h100s : 100 * s ≤ Y) (_hY : 1025 ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s) (hq : q ∈ Ioc (boxA Y s) (boxB Y)) :
    n < 2 * q ∧ 4 * q ≤ 3 * n ∧ n - q ∈ Ioc (boxC Y) (boxD Y s) := by
  obtain ⟨hq1, hq2⟩ := mem_Ioc.mp hq
  unfold boxA boxB boxC boxD at *
  refine ⟨by omega, by omega, mem_Ioc.mpr ⟨by omega, by omega⟩⟩

lemma gt_cube_iff_floor_lt {Y p : ℕ} :
    ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ↔ Y < p ^ 3 := by
  have hY : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  rw [Nat.floor_lt (Real.rpow_nonneg hY _)]
  constructor
  · intro h
    have hr : ((Y : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (p : ℝ) ^ 3 := by gcongr
    rw [← Real.rpow_natCast ((Y : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hY] at hr
    norm_num at hr
    exact_mod_cast hr
  · intro h
    calc (Y : ℝ) ^ (1 / 3 : ℝ) < ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_lt_rpow hY (by exact_mod_cast h) (by norm_num)
      _ = (p : ℝ) := by
          rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)]
          norm_num

lemma unique_semiprime_eq {p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hp : p₁ < p₂) (hq : q₁ < q₂) (he : p₁ * p₂ = q₁ * q₂) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  have hc1 : p₁ = q₁ ∨ p₁ = q₂ :=
    (hp₁.dvd_mul.mp ⟨p₂, he.symm⟩).imp
      (Nat.prime_dvd_prime_iff_eq hp₁ hq₁).mp (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp
  have hc2 : q₁ = p₁ ∨ q₁ = p₂ :=
    (hq₁.dvd_mul.mp ⟨q₂, he⟩).imp
      (Nat.prime_dvd_prime_iff_eq hq₁ hp₁).mp (Nat.prime_dvd_prime_iff_eq hq₁ hp₂).mp
  have hp1q1 : p₁ = q₁ := by
    rcases hc1 with h | h
    · exact h
    · rcases hc2 with h' | h'
      · exact h'.symm
      · omega
  exact ⟨hp1q1, Nat.eq_of_mul_eq_mul_left hp₁.pos (by simpa [hp1q1] using he)⟩

lemma card_prime_divisors_gt_cbrt_le_two {Y x : ℕ} (hY : 1 ≤ Y) (hx : 1 ≤ x) (hxY : x ≤ Y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Y < p ^ 3 ∧ p ∣ x) :
    S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hprod_dvd : (∏ p ∈ S, p) ∣ x := by
    refine Finset.prod_primes_dvd x (fun p hp => (hS p hp).1.prime) (fun p hp => (hS p hp).2.2)
  have hprod_le : (∏ p ∈ S, p) ≤ x := Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_cube : (Y + 1) ^ S.card ≤ (∏ p ∈ S, p) ^ 3 := by
    rw [← Finset.prod_pow]
    calc (Y + 1) ^ S.card = ∏ _p ∈ S, (Y + 1) := by simp
      _ ≤ ∏ p ∈ S, p ^ 3 := Finset.prod_le_prod fun p hp => (hS p hp).2.1
  have hY3 : Y ^ 3 < (Y + 1) ^ S.card := by
    calc Y ^ 3 < (Y + 1) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_succ_self Y) (by norm_num)
      _ ≤ (Y + 1) ^ S.card := Nat.pow_le_pow_right (by omega) hgt
  have hx3 : (∏ p ∈ S, p) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left (hprod_le.trans hxY) 3
  omega

lemma log_div_p1_ge_half {Y p₁ : ℕ} (hY : 16 ≤ Y) (hp1_pos : 1 ≤ p₁) (hp1_sq : p₁ ^ 2 ≤ Y) :
    Real.log (Y : ℝ) / 2 ≤ Real.log ((Y : ℝ) / (p₁ : ℝ)) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hp1_rpos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pos
  have hp1_le : (p₁ : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) hY_pos.le]
    exact_mod_cast hp1_sq
  have hdiv : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
    rw [le_div_iff₀ hp1_rpos]
    calc Real.sqrt (Y : ℝ) * (p₁ : ℝ) ≤ Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) := by gcongr
      _ = (Y : ℝ) := Real.mul_self_sqrt hY_pos.le
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr hY_pos) hdiv
  rw [Real.log_sqrt hY_pos.le] at hlog
  exact hlog

lemma fSemi_nonneg {Y c d : ℕ} (hY : 16 ≤ Y) (hd : d ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d) (x : ℕ) :
    0 ≤ fSemi Y c d P x := by
  refine Finset.sum_nonneg fun p₁ hp₁ => ?_
  split_ifs
  · have hp := hP p₁ hp₁
    have hlog_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by
      have h1 := log_div_p1_ge_half hY hp.1.pos (le_of_lt (hp.2.2.trans_le hd))
      have h2 : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      linarith
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
  · exact le_rfl

lemma gSemi_nonneg {Y c d : ℕ} (hY : 16 ≤ Y) (hd : d ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d) (x : ℕ) :
    0 ≤ gSemi Y c d P x := by
  refine Finset.sum_nonneg fun p₁ hp₁ => ?_
  split_ifs
  · have hp := hP p₁ hp₁
    have hlog_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by
      have h1 := log_div_p1_ge_half hY hp.1.pos (le_of_lt (hp.2.2.trans_le hd))
      have h2 : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      linarith
    positivity
  · exact le_rfl

lemma gSemi_le_four_div_log {Y c d : ℕ} (hY : 16 ≤ Y) (hd : d ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d) {x : ℕ} (hx1 : 1 ≤ x) (hxY : x ≤ Y) :
    gSemi Y c d P x ≤ 4 / Real.log (Y : ℝ) := by
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  unfold gSemi
  rw [← Finset.sum_filter]
  set S := P.filter (fun p₁ => p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁)
  have hScard : S.card ≤ 2 := by
    refine card_prime_divisors_gt_cbrt_le_two (by omega) hx1 hxY S fun p hp => ?_
    have h1 := Finset.mem_filter.mp hp
    exact ⟨(hP p h1.1).1, (hP p h1.1).2.1, h1.2.1⟩
  calc ∑ p₁ ∈ S, (1 : ℝ) / Real.log ((Y : ℝ) / (p₁ : ℝ))
      ≤ ∑ _p₁ ∈ S, 2 / Real.log (Y : ℝ) := by
        refine Finset.sum_le_sum fun p₁ hp₁ => ?_
        have h1 := hP p₁ (Finset.mem_filter.mp hp₁).1
        have hhalf := log_div_p1_ge_half hY h1.1.pos (le_of_lt (h1.2.2.trans_le hd))
        calc (1 : ℝ) / Real.log ((Y : ℝ) / (p₁ : ℝ))
            ≤ 1 / (Real.log (Y : ℝ) / 2) :=
              one_div_le_one_div_of_le (by positivity) hhalf
          _ = 2 / Real.log (Y : ℝ) := by ring
    _ = (S.card : ℝ) * (2 / Real.log (Y : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ 2 * (2 / Real.log (Y : ℝ)) := by
        gcongr; exact_mod_cast hScard
    _ = 4 / Real.log (Y : ℝ) := by ring

lemma fSemi_le_four {Y c d : ℕ} (hY : 16 ≤ Y) (hd : d ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d) {x : ℕ} (hx1 : 1 ≤ x) (hxY : x ≤ Y) :
    fSemi Y c d P x ≤ 4 := by
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  unfold fSemi
  rw [← Finset.sum_filter]
  set S := P.filter (fun p₁ => p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁)
  have hScard : S.card ≤ 2 := by
    refine card_prime_divisors_gt_cbrt_le_two (by omega) hx1 hxY S fun p hp => ?_
    have h1 := Finset.mem_filter.mp hp
    exact ⟨(hP p h1.1).1, (hP p h1.1).2.1, h1.2.1⟩
  calc ∑ p₁ ∈ S, Λ (x / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ))
      ≤ ∑ _p₁ ∈ S, (2 : ℝ) := by
        refine Finset.sum_le_sum fun p₁ hp₁ => ?_
        have hmem := Finset.mem_filter.mp hp₁
        have h1 := hP p₁ hmem.1
        have hhalf := log_div_p1_ge_half hY h1.1.pos (le_of_lt (h1.2.2.trans_le hd))
        have hxdiv_pos : 0 < x / p₁ := by have := hmem.2.2.1; omega
        have hxdiv_le : ((x / p₁ : ℕ) : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast (Nat.div_le_self x p₁).trans hxY
        have hlam : Λ (x / p₁) ≤ Real.log (Y : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hxdiv_pos) hxdiv_le)
        calc Λ (x / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ))
            ≤ Real.log (Y : ℝ) / (Real.log (Y : ℝ) / 2) :=
              div_le_div₀ hlogY_pos.le hlam (by positivity) hhalf
          _ = 2 := by field_simp [hlogY_pos.ne']
    _ = (S.card : ℝ) * 2 := by simp [nsmul_eq_mul]
    _ ≤ 2 * 2 := by gcongr; exact_mod_cast hScard
    _ = 4 := by norm_num

end
end Fb10
