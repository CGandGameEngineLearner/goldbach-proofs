import Mathlib
import Conjectures.SunTwentyFour.LargeProjectionSignedElimination.Stepanov
import Conjectures.SunTwentyFour.LargeProjectionSignedElimination.TwistedMoebius

/-!
# Multiplicative convolution, finite Euler bound, and Abel summation

Establishes:
1. Exact CRT multiplicativity `rhoCount (a * b) N = rhoCount a N * rhoCount b N` for coprime a, b.
2. Dirichlet convolution decomposition `hFun m N = (chi4 * mu) * gFun m N` with prime-power bounds
   on `gFun m N (p ^ k)` from `stepanov_rho_bound` and `rhoCount_le_four_mul`.
3. Finite Euler-product bound `sum_{d=1}^X |gFun m N d| / d^{1 - eta} <= C_g * (log P)^128`.
4. Hyperbola truncation + `twisted_moebius_chi4_bound` + Abel summation giving arbitrary
   polylogarithmic saving `(log P)^{-E}` for `sum_{v=V1}^{V2} hFun m N v / v`.
-/

noncomputable section

open Finset
open scoped ArithmeticFunction.Moebius

namespace SunLargeProj

def LConst : ℕ := 16 * 3 * 577

/-! ### Part 1: Exact CRT multiplicativity of rhoCount -/

lemma rhoCount_one (N : ℕ) : rhoCount 1 N = 1 := by
  unfold rhoCount
  have h : ((Finset.range 1 ×ˢ Finset.range 1).filter (fun z => F0Nat z.1 z.2 % 1 = N % 1)) =
      {(0, 0)} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Nat.mod_one]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; exact Prod.ext (by omega) (by omega)
    · rintro rfl; simp
  rw [h, Finset.card_singleton]

lemma rhoCount_zero (N : ℕ) : rhoCount 0 N = 0 := by
  simp [rhoCount]

lemma F0Nat_modEq_congr {a₁ a₂ t₁ t₂ d : ℕ}
    (ha : a₁ ≡ a₂ [MOD d]) (ht : t₁ ≡ t₂ [MOD d]) :
    F0Nat a₁ t₁ ≡ F0Nat a₂ t₂ [MOD d] := by
  unfold F0Nat
  exact (ha.pow 4).add ((ht.mul (ha.add (ht.mul_left 6))).pow 2)

lemma rhoCount_mul_coprime {a b N : ℕ} (hab : Nat.Coprime a b) :
    rhoCount (a * b) N = rhoCount a N * rhoCount b N := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [rhoCount_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [rhoCount_zero]
  unfold rhoCount
  let Sab := (Finset.range (a * b) ×ˢ Finset.range (a * b)).filter
    (fun z => F0Nat z.1 z.2 % (a * b) = N % (a * b))
  let Sa := (Finset.range a ×ˢ Finset.range a).filter (fun z => F0Nat z.1 z.2 % a = N % a)
  let Sb := (Finset.range b ×ˢ Finset.range b).filter (fun z => F0Nat z.1 z.2 % b = N % b)
  change Sab.card = Sa.card * Sb.card
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ => ((z.1 % a, z.2 % a), (z.1 % b, z.2 % b))) ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hz
    have hmodeq : F0Nat z.1 z.2 ≡ N [MOD a * b] := hmod
    have hmod_a : F0Nat (z.1 % a) (z.2 % a) % a = N % a := by
      have h1 : F0Nat (z.1 % a) (z.2 % a) ≡ F0Nat z.1 z.2 [MOD a] :=
        F0Nat_modEq_congr (Nat.mod_modEq z.1 a) (Nat.mod_modEq z.2 a)
      exact h1.trans (hmodeq.of_dvd (dvd_mul_right a b))
    have hmod_b : F0Nat (z.1 % b) (z.2 % b) % b = N % b := by
      have h1 : F0Nat (z.1 % b) (z.2 % b) ≡ F0Nat z.1 z.2 [MOD b] :=
        F0Nat_modEq_congr (Nat.mod_modEq z.1 b) (Nat.mod_modEq z.2 b)
      exact h1.trans (hmodeq.of_dvd (dvd_mul_left b a))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ ha), Finset.mem_range.mpr (Nat.mod_lt _ ha)⟩, hmod_a⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb), Finset.mem_range.mpr (Nat.mod_lt _ hb)⟩, hmod_b⟩⟩
  · intro z hz w hw heq
    have hz1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    have hz2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
    have hw1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
    have hw2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2
    have h1a : z.1 ≡ w.1 [MOD a] := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) heq
    have h2a : z.2 ≡ w.2 [MOD a] := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) heq
    have h1b : z.1 ≡ w.1 [MOD b] := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) heq
    have h2b : z.2 ≡ w.2 [MOD b] := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) heq
    have h1ab : z.1 ≡ w.1 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1a, h1b⟩
    have h2ab : z.2 ≡ w.2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h2a, h2b⟩
    exact Prod.ext (h1ab.eq_of_lt_of_lt hz1 hw1) (h2ab.eq_of_lt_of_lt hz2 hw2)
  · intro w hw
    obtain ⟨hwa, hwb⟩ := Finset.mem_product.mp hw
    obtain ⟨hwa_r, hmod_a⟩ := Finset.mem_filter.mp hwa
    obtain ⟨hwb_r, hmod_b⟩ := Finset.mem_filter.mp hwb
    have hwa1 := Finset.mem_range.mp (Finset.mem_product.mp hwa_r).1
    have hwa2 := Finset.mem_range.mp (Finset.mem_product.mp hwa_r).2
    have hwb1 := Finset.mem_range.mp (Finset.mem_product.mp hwb_r).1
    have hwb2 := Finset.mem_range.mp (Finset.mem_product.mp hwb_r).2
    let c1 := Nat.chineseRemainder hab w.1.1 w.2.1
    let c2 := Nat.chineseRemainder hab w.1.2 w.2.2
    let z1 := c1.val % (a * b)
    let z2 := c2.val % (a * b)
    have hz1a : z1 ≡ w.1.1 [MOD a] :=
      ((Nat.mod_modEq c1.val (a * b)).of_dvd (dvd_mul_right a b)).trans c1.property.1
    have hz1b : z1 ≡ w.2.1 [MOD b] :=
      ((Nat.mod_modEq c1.val (a * b)).of_dvd (dvd_mul_left b a)).trans c1.property.2
    have hz2a : z2 ≡ w.1.2 [MOD a] :=
      ((Nat.mod_modEq c2.val (a * b)).of_dvd (dvd_mul_right a b)).trans c2.property.1
    have hz2b : z2 ≡ w.2.2 [MOD b] :=
      ((Nat.mod_modEq c2.val (a * b)).of_dvd (dvd_mul_left b a)).trans c2.property.2
    refine ⟨(z1, z2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)),
         Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb))⟩, ?_⟩
      have hfa : F0Nat z1 z2 ≡ N [MOD a] :=
        (F0Nat_modEq_congr hz1a hz2a).trans hmod_a
      have hfb : F0Nat z1 z2 ≡ N [MOD b] :=
        (F0Nat_modEq_congr hz1b hz2b).trans hmod_b
      exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hfa, hfb⟩
    · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact Eq.trans hz1a (Nat.mod_eq_of_lt hwa1)
      · exact Eq.trans hz2a (Nat.mod_eq_of_lt hwa2)
      · exact Eq.trans hz1b (Nat.mod_eq_of_lt hwb1)
      · exact Eq.trans hz2b (Nat.mod_eq_of_lt hwb2)

/-! ### Part 2: Multiplicative convolution h = (chi4 * mu) * g -/

def hFun (m N v : ℕ) : ℝ :=
  if v ≠ 0 ∧ Nat.Coprime v (m * LConst) ∧ Squarefree v then
    (chi4Int v : ℝ) * ((μ v : ℤ) : ℝ) * ((rhoCount v N : ℝ) / (v : ℝ))
  else 0

def hAF (m N : ℕ) : ArithmeticFunction ℝ where
  toFun := hFun m N
  map_zero' := by simp [hFun]

def chi4AF : ArithmeticFunction ℝ where
  toFun := fun n => if n = 0 then 0 else (chi4Int n : ℝ)
  map_zero' := by simp

def chi4MuAF : ArithmeticFunction ℝ where
  toFun := fun n => (chi4Int n : ℝ) * ((μ n : ℤ) : ℝ)
  map_zero' := by simp [chi4Int_zero]

def gAF (m N : ℕ) : ArithmeticFunction ℝ := hAF m N * chi4AF

lemma hAF_isMultiplicative (m N : ℕ) : (hAF m N).IsMultiplicative := by
  constructor
  · change hFun m N 1 = 1
    simp [hFun, chi4Int_one, rhoCount_one]
  · intro a b hab
    change hFun m N (a * b) = hFun m N a * hFun m N b
    unfold hFun
    have hcond : (a * b ≠ 0 ∧ Nat.Coprime (a * b) (m * LConst) ∧ Squarefree (a * b)) ↔
        (a ≠ 0 ∧ Nat.Coprime a (m * LConst) ∧ Squarefree a) ∧
        (b ≠ 0 ∧ Nat.Coprime b (m * LConst) ∧ Squarefree b) := by
      rw [mul_ne_zero_iff, Nat.coprime_mul_iff_left, Nat.squarefree_mul hab]
      tauto
    by_cases hA : a ≠ 0 ∧ Nat.Coprime a (m * LConst) ∧ Squarefree a
    · by_cases hB : b ≠ 0 ∧ Nat.Coprime b (m * LConst) ∧ Squarefree b
      · have hAB := hcond.mpr ⟨hA, hB⟩
        rw [if_pos hAB, if_pos hA, if_pos hB]
        rw [chi4Int_mul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
          rhoCount_mul_coprime hab]
        push_cast
        ring
      · have hAB : ¬ (a * b ≠ 0 ∧ Nat.Coprime (a * b) (m * LConst) ∧ Squarefree (a * b)) :=
          fun h => hB (hcond.mp h).2
        simp only [hAB, hA, hB, ↓reduceIte, mul_zero]
    · have hAB : ¬ (a * b ≠ 0 ∧ Nat.Coprime (a * b) (m * LConst) ∧ Squarefree (a * b)) :=
        fun h => hA (hcond.mp h).1
      simp only [hAB, hA, ↓reduceIte, zero_mul]

lemma chi4AF_isMultiplicative : chi4AF.IsMultiplicative := by
  constructor
  · change (if (1 : ℕ) = 0 then (0 : ℝ) else (chi4Int 1 : ℝ)) = 1
    simp [chi4Int_one]
  · intro a b _
    change (if a * b = 0 then (0 : ℝ) else (chi4Int (a * b) : ℝ)) =
      (if a = 0 then (0 : ℝ) else (chi4Int a : ℝ)) *
      (if b = 0 then (0 : ℝ) else (chi4Int b : ℝ))
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb, chi4Int_mul]

lemma gAF_isMultiplicative (m N : ℕ) : (gAF m N).IsMultiplicative :=
  (hAF_isMultiplicative m N).mul chi4AF_isMultiplicative

lemma chi4AF_mul_chi4MuAF : chi4AF * chi4MuAF = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n' =>
    let k := n' + 1
    change (chi4AF * chi4MuAF) k = (1 : ArithmeticFunction ℝ) k
    rw [ArithmeticFunction.mul_apply]
    have hsum : ∑ x ∈ Nat.divisorsAntidiagonal k, chi4AF x.1 * chi4MuAF x.2 =
        (chi4Int k : ℝ) * ∑ d ∈ k.divisors, ((μ d : ℤ) : ℝ) := by
      have h1 : ∑ x ∈ Nat.divisorsAntidiagonal k, chi4AF x.1 * chi4MuAF x.2 =
          ∑ x ∈ Nat.divisorsAntidiagonal k, (chi4Int k : ℝ) * ((μ x.2 : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hmul : x.1 * x.2 = k := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx1 : x.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
        change (if x.1 = 0 then (0 : ℝ) else (chi4Int x.1 : ℝ)) *
            ((chi4Int x.2 : ℝ) * ((μ x.2 : ℤ) : ℝ)) =
          (chi4Int k : ℝ) * ((μ x.2 : ℤ) : ℝ)
        rw [if_neg hx1, ← mul_assoc, ← Int.cast_mul, ← chi4Int_mul, hmul]
      rw [h1, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij' (fun x => x.2) (fun d => (k / d, d)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hmul := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [mul_comm]; exact hmul.1.symm⟩, hmul.2⟩
      · intro d hd
        have hdm := Nat.mem_divisors.mp hd
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hdm.1, hdm.2⟩
      · intro x hx
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx2 : 0 < x.2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hmul; omega)
        exact Prod.ext (by rw [← hmul, Nat.mul_div_cancel x.1 hx2]) rfl
      · intro d _; rfl
      · intro x _; rfl
    rw [hsum]
    have hmoeb : (∑ d ∈ k.divisors, ((μ d : ℤ) : ℝ)) = if k = 1 then 1 else 0 := by
      have hZ : (∑ d ∈ k.divisors, (μ d : ℤ)) = if k = 1 then 1 else 0 := by
        have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
        rw [← h]
        refine Finset.sum_nbij' (fun d => (d, k / d)) (fun x => x.1) ?_ ?_ ?_ ?_ ?_
        · intro d hd
          have hdm := Nat.mem_divisors.mp hd
          exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdm.1, hdm.2⟩
        · intro x hx
          have hxm := Nat.mem_divisorsAntidiagonal.mp hx
          exact Nat.mem_divisors.mpr ⟨⟨x.2, hxm.1.symm⟩, hxm.2⟩
        · intro d _; rfl
        · intro x hx
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have hx1 : 0 < x.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hmul; omega)
          exact Prod.ext rfl (by rw [← hmul, Nat.mul_div_cancel_left x.2 hx1])
        · intro d hd
          have hdm := Nat.mem_divisors.mp hd
          have hq : k / d ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hdm.1; rw [h0, mul_zero] at this; omega
          simp [ArithmeticFunction.zeta_apply, hq]
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using hR
    rw [hmoeb, ArithmeticFunction.one_apply]
    split_ifs with hk1
    · rw [hk1, chi4Int_one]; norm_num
    · rw [mul_zero]

lemma gAF_mul_chi4MuAF (m N : ℕ) : gAF m N * chi4MuAF = hAF m N := by
  rw [gAF, mul_assoc, chi4AF_mul_chi4MuAF, mul_one]

/-- Explicit formula for g(p^k) at prime powers k >= 1. -/
lemma gAF_prime_pow (m N : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    gAF m N (p ^ k) = (chi4Int (p ^ (k - 1)) : ℝ) * ((chi4Int p : ℝ) + hFun m N p) := by
  rw [gAF, ArithmeticFunction.mul_apply]
  have hsum : ∑ x ∈ Nat.divisorsAntidiagonal (p ^ k), hAF m N x.1 * chi4AF x.2 =
      ∑ j ∈ Finset.range (k + 1), hAF m N (p ^ j) * chi4AF (p ^ (k - j)) := by
    refine Finset.sum_nbij' (fun x => x.1.factorization p) (fun j => (p ^ j, p ^ (k - j))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hdvd : x.1 ∣ p ^ k := ⟨x.2, hmul.symm⟩
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      rw [hj, hp.factorization_pow, Finsupp.single_eq_same]
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, pow_ne_zero k hp.ne_zero⟩
      rw [← pow_add, Nat.add_sub_of_le hjle]
    · intro x hx
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hdvd : x.1 ∣ p ^ k := ⟨x.2, hmul.symm⟩
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hfac : x.1.factorization p = j := by rw [hj, hp.factorization_pow, Finsupp.single_eq_same]
      rw [hfac]
      have hx2 : x.2 = p ^ (k - j) := by
        have h1 : p ^ j * x.2 = p ^ j * p ^ (k - j) := by
          calc
            p ^ j * x.2 = x.1 * x.2 := by rw [hj]
            _ = p ^ k := hmul
            _ = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjle]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) h1
      exact Prod.ext hj.symm hx2.symm
    · intro j _
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    · intro x hx
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hdvd : x.1 ∣ p ^ k := ⟨x.2, hmul.symm⟩
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hfac : x.1.factorization p = j := by rw [hj, hp.factorization_pow, Finsupp.single_eq_same]
      have hx2 : x.2 = p ^ (k - j) := by
        have h1 : p ^ j * x.2 = p ^ j * p ^ (k - j) := by
          calc
            p ^ j * x.2 = x.1 * x.2 := by rw [hj]
            _ = p ^ k := hmul
            _ = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjle]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) h1
      rw [hfac, hj, hx2]
  rw [hsum]
  have hge2 : ∀ j ∈ Finset.range (k + 1), j ≠ 0 → j ≠ 1 → hAF m N (p ^ j) * chi4AF (p ^ (k - j)) = 0 := by
    intro j _ hj0 hj1
    have hnsqf : ¬ Squarefree (p ^ j) := by
      intro hsq
      have h2 : p * p ∣ p ^ j := by
        have : 2 ≤ j := by omega
        have hdvd := pow_dvd_pow p this
        simpa [sq] using hdvd
      exact hp.not_isUnit (hsq p h2)
    change hFun m N (p ^ j) * chi4AF (p ^ (k - j)) = 0
    simp [hFun, hnsqf]
  have hpair : ∑ j ∈ Finset.range (k + 1), hAF m N (p ^ j) * chi4AF (p ^ (k - j)) =
      hAF m N (p ^ 0) * chi4AF (p ^ (k - 0)) + hAF m N (p ^ 1) * chi4AF (p ^ (k - 1)) := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    · intro j hj hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hge2 j hj hnot.1 hnot.2
  rw [hpair]
  have hp0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hp1 : p ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hp.ne_zero
  have h0val : hAF m N 1 = 1 := (hAF_isMultiplicative m N).1
  simp only [pow_zero, pow_one, Nat.sub_zero, h0val, one_mul]
  change (if p ^ k = 0 then (0 : ℝ) else (chi4Int (p ^ k) : ℝ)) +
      hFun m N p * (if p ^ (k - 1) = 0 then (0 : ℝ) else (chi4Int (p ^ (k - 1)) : ℝ)) = _
  rw [if_neg hp0, if_neg hp1]
  have hpk : p ^ k = p ^ (k - 1) * p := by
    cases k with | zero => omega | succ k' => simp [pow_succ]
  rw [hpk, chi4Int_mul]
  push_cast
  ring

lemma abs_gAF_two_pow (m N k : ℕ) (hk : 1 ≤ k) : |gAF m N (2 ^ k)| = 0 := by
  rw [gAF_prime_pow m N Nat.prime_two hk]
  have h2chi : chi4Int 2 = 0 := by simp [chi4Int]
  have h2h : hFun m N 2 = 0 := by
    unfold hFun
    have hnot : ¬ Nat.Coprime 2 (m * LConst) := by
      intro hc
      have h2L : 2 ∣ m * LConst := dvd_mul_of_dvd_right (by decide : 2 ∣ LConst) m
      exact Nat.prime_two.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl 2) h2L)
    simp [hnot]
  rw [h2chi, h2h]
  simp

lemma abs_gAF_prime_pow_le_four (m N : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    |gAF m N (p ^ k)| ≤ 4 := by
  rw [gAF_prime_pow m N hp hk, abs_mul]
  have h1 : |(chi4Int (p ^ (k - 1)) : ℝ)| ≤ 1 := abs_chi4Int_le_one _
  have h2 : |(chi4Int p : ℝ) + hFun m N p| ≤ 4 := by
    unfold hFun
    by_cases hcond : p ≠ 0 ∧ Nat.Coprime p (m * LConst) ∧ Squarefree p
    · rw [if_pos hcond, ArithmeticFunction.moebius_apply_prime hp]
      have hrho : (rhoCount p N : ℝ) / (p : ℝ) ≤ 4 := by
        rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
        exact_mod_cast rhoCount_le_four_mul hp N
      have hrho_nn : 0 ≤ (rhoCount p N : ℝ) / (p : ℝ) := by positivity
      have hfac : (chi4Int p : ℝ) + (chi4Int p : ℝ) * (-1) * ((rhoCount p N : ℝ) / (p : ℝ)) =
          (chi4Int p : ℝ) * (1 - (rhoCount p N : ℝ) / (p : ℝ)) := by ring
      rw [Int.cast_neg, Int.cast_one, hfac, abs_mul]
      have habs : |1 - (rhoCount p N : ℝ) / (p : ℝ)| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_chi4Int_le_one p, abs_nonneg (chi4Int p : ℝ),
        abs_nonneg (1 - (rhoCount p N : ℝ) / (p : ℝ))]
    · simp only [hcond, ↓reduceIte, add_zero]
      exact (abs_chi4Int_le_one p).trans (by norm_num)
  nlinarith [abs_nonneg (chi4Int (p ^ (k - 1)) : ℝ), abs_nonneg ((chi4Int p : ℝ) + hFun m N p)]

lemma abs_gAF_prime_pow_good (m N : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcop : Nat.Coprime p (m * LConst * N)) :
    |gAF m N (p ^ k)| ≤ 1000 / Real.sqrt (p : ℝ) := by
  rw [gAF_prime_pow m N hp hk, abs_mul]
  have hcop_mL : Nat.Coprime p (m * LConst) := hcop.coprime_mul_right_right
  have hcop_N : Nat.Coprime p N := hcop.coprime_mul_left_right
  have hcop_L : Nat.Coprime p LConst := hcop_mL.coprime_mul_left_right
  have hcop_6577 : Nat.Coprime p (6 * 577) :=
    hcop_L.coprime_dvd_right (by decide : 6 * 577 ∣ LConst)
  have hcop_step : Nat.Coprime p (6 * 577 * N) := hcop_6577.mul_right hcop_N
  have hcond : p ≠ 0 ∧ Nat.Coprime p (m * LConst) ∧ Squarefree p :=
    ⟨hp.ne_zero, hcop_mL, hp.squarefree⟩
  have h2 : |(chi4Int p : ℝ) + hFun m N p| ≤ 1000 / Real.sqrt (p : ℝ) := by
    unfold hFun
    rw [if_pos hcond, ArithmeticFunction.moebius_apply_prime hp]
    have hfac : (chi4Int p : ℝ) + (chi4Int p : ℝ) * (-1) * ((rhoCount p N : ℝ) / (p : ℝ)) =
        (chi4Int p : ℝ) * (1 - (rhoCount p N : ℝ) / (p : ℝ)) := by ring
    rw [Int.cast_neg, Int.cast_one, hfac, abs_mul]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hstep := stepanov_rho_bound hp hcop_step
    have hdiff : |1 - (rhoCount p N : ℝ) / (p : ℝ)| ≤ 1000 / Real.sqrt (p : ℝ) := by
      have heq : 1 - (rhoCount p N : ℝ) / (p : ℝ) = -(((rhoCount p N : ℝ) - (p : ℝ)) / (p : ℝ)) := by
        field_simp [hp_pos.ne']
        ring
      rw [heq, abs_neg, abs_div, abs_of_pos hp_pos, div_le_div_iff₀ hp_pos hsqrt_pos]
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      calc
        |(rhoCount p N : ℝ) - (p : ℝ)| * Real.sqrt (p : ℝ)
          ≤ (1000 * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right hstep hsqrt_pos.le
        _ = 1000 * (p : ℝ) := by nlinarith [hsq]
    calc
      |(chi4Int p : ℝ)| * |1 - (rhoCount p N : ℝ) / (p : ℝ)|
        ≤ 1 * (1000 / Real.sqrt (p : ℝ)) :=
          mul_le_mul (abs_chi4Int_le_one p) hdiff (abs_nonneg _) zero_le_one
      _ = 1000 / Real.sqrt (p : ℝ) := one_mul _
  calc
    |(chi4Int (p ^ (k - 1)) : ℝ)| * |(chi4Int p : ℝ) + hFun m N p|
      ≤ 1 * (1000 / Real.sqrt (p : ℝ)) :=
        mul_le_mul (abs_chi4Int_le_one _) h2 (abs_nonneg _) zero_le_one
    _ = 1000 / Real.sqrt (p : ℝ) := one_mul _

/-! ### Part 3: Finite Euler-product bound -/

private lemma geom_sum_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (X : ℕ) :
    ∑ k ∈ Finset.Icc 1 X, r ^ k ≤ 2 * r := by
  induction X with
  | zero => simp; linarith
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert 1 ((Finset.Icc 1 n).image (· + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk
        by_cases h1 : k = 1
        · exact Or.inl h1
        · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have hpow : ∑ j ∈ Finset.Icc 1 n, r ^ (j + 1) = r * ∑ j ∈ Finset.Icc 1 n, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hpow, pow_one]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 n, r ^ j := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
    nlinarith

private lemma prime_rpow_ge_two {p : ℕ} (hp : 3 ≤ p) {η : ℝ} (hη : η ≤ 1 / 4) :
    2 ≤ (p : ℝ) ^ (1 - η) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (3 : ℝ) ^ ((3 : ℝ) / 4) ≤ (p : ℝ) ^ (1 - η) := by
    calc
      (3 : ℝ) ^ ((3 : ℝ) / 4) ≤ (3 : ℝ) ^ (1 - η) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (p : ℝ) ^ (1 - η) := Real.rpow_le_rpow (by norm_num) hp3 (by linarith)
  have h2 : (2 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) := by
    have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn : (0 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    have hsq : (2 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 :=
      le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (by rw [← pow_mul, ← pow_mul]; exact hpow)
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hnn hsq
  linarith

private lemma finite_euler_product_le {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (X : ℕ) (σ : ℝ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ S), |f d| / (d : ℝ) ^ σ ≤
        ∏ p ∈ S, (1 + ∑ k ∈ Finset.Icc 1 X, |f (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ σ) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ ∅) ⊆ {1} := by
      intro d hd
      obtain ⟨hdIcc, hpf⟩ := Finset.mem_filter.mp hd
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hdIcc).1; omega
      have hempty : d.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hd1 : d = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
        have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty p hmem
      exact Finset.mem_singleton.mpr hd1
    calc
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ ∅), |f d| / (d : ℝ) ^ σ
        ≤ ∑ d ∈ ({1} : Finset ℕ), |f d| / (d : ℝ) ^ σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp [hf.1]
  | insert p S hpS ih =>
    intro hprimes
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let A := (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ insert p S)
    let B := (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ S)
    let φ : ℕ → ℕ × ℕ := fun d => (d.factorization p, d / p ^ (d.factorization p))
    have hφ_prop : ∀ d ∈ A,
        d = p ^ (φ d).1 * (φ d).2 ∧ Nat.Coprime (p ^ (φ d).1) (φ d).2 ∧
        (φ d).1 ∈ Finset.range (X + 1) ∧ (φ d).2 ∈ B := by
      intro d hd
      obtain ⟨hdIcc, hpf⟩ := Finset.mem_filter.mp hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
      have hd_le : d ≤ X := (Finset.mem_Icc.mp hdIcc).2
      let k := d.factorization p
      have hpk_dvd : p ^ k ∣ d := Nat.ordProj_dvd d p
      have heq : d = p ^ k * (d / p ^ k) := (Nat.mul_div_cancel' hpk_dvd).symm
      have hq_pos : 0 < d / p ^ k := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hpk_dvd) hd_pos
      have hq_le : d / p ^ k ≤ X := (Nat.div_le_self d _).trans hd_le
      have hp_ndvd : ¬ p ∣ (d / p ^ k) := by
        intro hpd
        have : p ^ (k + 1) ∣ d := by
          obtain ⟨t, ht⟩ := hpd
          refine ⟨t, ?_⟩
          rw [pow_succ, mul_assoc, ← ht]
          exact heq
        have hle := (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp this
        omega
      have hcop : Nat.Coprime (p ^ k) (d / p ^ k) :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow_left k
      have hk_le : k ≤ X := by
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have hpk_le : p ^ k ≤ d := Nat.le_of_dvd hd_pos hpk_dvd
        have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      have hq_pf : (d / p ^ k).primeFactors ⊆ S := by
        intro q hq
        have hqm := Nat.mem_primeFactors.mp hq
        have hqd : q ∣ d := hqm.2.1.trans (Nat.div_dvd_of_dvd hpk_dvd)
        have hqmem : q ∈ insert p S := hpf (Nat.mem_primeFactors.mpr ⟨hqm.1, hqd, hd_pos.ne'⟩)
        rcases Finset.mem_insert.mp hqmem with rfl | hqS
        · exact False.elim (hp_ndvd hqm.2.1)
        · exact hqS
      exact ⟨heq, hcop, Finset.mem_range.mpr (by change k < X + 1; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_pf⟩⟩
    have hstep : ∑ d ∈ A, |f d| / (d : ℝ) ^ σ ≤
        (∑ k ∈ Finset.range (X + 1), |f (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ σ) *
        (∑ d' ∈ B, |f d'| / (d' : ℝ) ^ σ) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_le_sum_of_injOn φ ?_ ?_ ?_ (fun _ _ _ => by positivity)
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := (hφ_prop d₁ hd₁).1
        have h2 := (hφ_prop d₂ hd₂).1
        rw [h1, h2, heq]
      · intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_product.mpr ⟨(hφ_prop d hd).2.2.1, (hφ_prop d hd).2.2.2⟩
      · intro d hd
        obtain ⟨heq, hcop, _, _⟩ := hφ_prop d hd
        have hfm : f d = f (p ^ (φ d).1) * f (φ d).2 := by
          conv_lhs => rw [heq]
          exact hf.map_mul_of_coprime hcop
        have hd_cast : (d : ℝ) ^ σ = ((p ^ (φ d).1 : ℕ) : ℝ) ^ σ * ((φ d).2 : ℝ) ^ σ := by
          conv_lhs => rw [heq]
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        rw [hfm, abs_mul, hd_cast, mul_div_mul_comm]
    have hrange : ∑ k ∈ Finset.range (X + 1), |f (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ σ =
        1 + ∑ k ∈ Finset.Icc 1 X, |f (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ σ := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, hf.1, abs_one, Nat.cast_one, Real.one_rpow, div_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k _; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro k _; rfl
    rw [hrange] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (ih hS) (by positivity))

private lemma sum_inv_five_fourths_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ ≤ 5 := by
  have h1 : ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ ≤
      ∑ n ∈ Finset.range (X + 1), if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_add]
    have heq : ∑ k ∈ Finset.range X, (if k + 1 = 0 then (0 : ℝ) else (((k + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹) =
        ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · intro k _; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro k _; simp
    rw [heq, add_zero]
  have hsumm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn])
  have hle_tsum := hsumm.sum_le_tsum (Finset.range (X + 1)) (fun n _ => by split_ifs <;> positivity)
  have htsum_bound : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) ≤ 5 := by
    have hstep : ∀ k : ℕ, (((k + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹ ≤
        4 * (((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
      intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      have hint_val : ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-(5 : ℝ) / 4) =
          4 * (((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
        rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
          rw [Set.uIcc_of_le hle] at h0; linarith [h0.1]⟩)]
        norm_num
        ring
      have hint_cont : ContinuousOn (fun t : ℝ => t ^ (-(5 : ℝ) / 4))
          (Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
        rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
      have hmono : ∀ t ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
          ((k + 2 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) ≤ t ^ (-(5 : ℝ) / 4) := by
        intro t ht
        have ht_pos : 0 < t := hk1.trans_le ht.1
        rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg hk2.le, Real.rpow_neg ht_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
          (Real.rpow_le_rpow ht_pos.le ht.2 (by norm_num))
      have hbound :
          (∫ _t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4)) ≤
          (∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-(5 : ℝ) / 4)) :=
        intervalIntegral.integral_mono_on hle
          continuousOn_const.intervalIntegrable
          hint_cont.intervalIntegrable hmono
      rw [intervalIntegral.integral_const, smul_eq_mul, hint_val] at hbound
      have hlen : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [hlen, one_mul, show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg hk2.le] at hbound
      exact hbound
    refine hsumm.tsum_le_of_sum_range_le fun M => ?_
    cases M with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_add]
      cases m with
      | zero => simp
      | succ m' =>
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.cast_one, Real.one_rpow, inv_one]
        have hsum_le : ∑ k ∈ Finset.range m', (((k + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹ ≤
            4 * (1 - ((m' + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
          calc
            _ ≤ ∑ k ∈ Finset.range m',
                  4 * (((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) :=
                Finset.sum_le_sum fun k _ => hstep k
            _ = 4 * ∑ k ∈ Finset.range m',
                  (((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) - ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
                rw [Finset.mul_sum]
            _ = 4 * (1 - ((m' + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
                have htel := Finset.sum_range_sub'
                  (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) m'
                simp only [zero_add, Nat.cast_one, Real.one_rpow] at htel
                rw [htel]
        have hpos : 0 ≤ ((m' + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
        linarith
  exact h1.trans (hle_tsum.trans htsum_bound)

private lemma sum_inv_nat_le_one_add_log' (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (1 / (n : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      have hsplit : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hlog_step : 1 / ((m' + 2 : ℕ) : ℝ) ≤
          Real.log ((m' + 2 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        rw [inv_div, Real.log_div (by positivity) (by positivity)] at h1
        have heq : 1 - ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) = 1 / ((m' + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

/-- Key Euler bound: sum_{d=1}^X |g(d)| / d^{1 - eta} <= C_g * (log P)^128
at eta = 1 / (2 * log(log P)). -/
lemma euler_g_sum_bound {P m N X : ℕ}
    (hP : 4 ≤ Real.log (Real.log (P : ℝ)))
    (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * P ^ 2)
    (hN1 : 1 ≤ N) (hN2 : N ≤ 2 * P ^ 4) :
    let η : ℝ := 1 / (2 * Real.log (Real.log (P : ℝ)))
    ∑ d ∈ Finset.Icc 1 X, |gAF m N d| / (d : ℝ) ^ (1 - η) ≤
      Real.exp 11000 * (Real.log (P : ℝ)) ^ (128 : ℝ) := by
  intro η
  have hL2_pos : 0 < Real.log (Real.log (P : ℝ)) := by linarith
  have hL1_ge : Real.exp 4 ≤ Real.log (P : ℝ) := by
    have := Real.exp_le_exp.mpr hP
    have hlog_pos : 0 < Real.log (P : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : Real.log (Real.log (P : ℝ)) ≤ 0 := by
        by_cases h0' : Real.log (P : ℝ) = 0
        · simp [h0']
        · have : Real.log (P : ℝ) < 0 := lt_of_le_of_ne hle h0'
          rw [← Real.log_abs]
          by_cases h1 : |Real.log (P : ℝ)| ≤ 1
          · exact Real.log_nonpos (abs_nonneg _) h1
          · exfalso
            have hP1 : (1 : ℝ) ≤ (P : ℝ) := by
              by_cases hP0 : P = 0
              · subst hP0; simp at h0'
              · exact_mod_cast Nat.pos_of_ne_zero hP0
            linarith [Real.log_nonneg hP1]
      linarith
    rwa [Real.exp_log hlog_pos] at this
  have hL1_ge_20 : 20 ≤ Real.log (P : ℝ) := by
    have h4 : (20 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h3 : ((5 : ℝ) / 2) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      linarith
    linarith
  have hL1_pos : 0 < Real.log (P : ℝ) := by linarith
  have hP_ge_32 : 32 ≤ P := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by
      by_contra h0
      have : P = 0 := by
        by_contra hne; exact h0 (by exact_mod_cast Nat.pos_of_ne_zero hne)
      subst this; simp at hL1_pos
    have h20 : Real.exp 20 ≤ (P : ℝ) := by
      rw [← Real.exp_log hP_pos]
      exact Real.exp_le_exp.mpr hL1_ge_20
    have h32 : (32 : ℝ) ≤ Real.exp 20 := by
      have := Real.add_one_le_exp (20 : ℝ)
      have h2 : (21 : ℝ) ≤ Real.exp 20 := by linarith
      have h1 : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
      have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      nlinarith
    have : (32 : ℝ) ≤ (P : ℝ) := h32.trans h20
    exact_mod_cast this
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 8 := by
    dsimp [η]; rw [div_le_iff₀ (by positivity)]; linarith
  let Primes := (Finset.Icc 1 X).filter Nat.Prime
  have hsub_all : (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ Primes) = Finset.Icc 1 X := by
    ext d
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hd p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hdIcc := Finset.mem_Icc.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpm.1.pos, (Nat.le_of_dvd hdIcc.1 hpm.2.1).trans hdIcc.2⟩, hpm.1⟩
  have heuler := finite_euler_product_le (gAF_isMultiplicative m N) X (1 - η) Primes
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hsub_all] at heuler
  let S_bad := (m * LConst * N).primeFactors
  let Bfun : ℕ → ℝ := fun p =>
    if p = 2 then 0
    else if p ∈ S_bad then 8 / (p : ℝ) ^ (1 - η)
    else 2000 / (p : ℝ) ^ ((5 : ℝ) / 4)
  have hfactor_le : ∀ p ∈ Primes,
      1 + ∑ k ∈ Finset.Icc 1 X, |gAF m N (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ (1 - η) ≤
        Real.exp (Bfun p) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    refine le_trans ?_ (Real.add_one_le_exp (Bfun p))
    rw [add_comm (Bfun p) 1]
    refine add_le_add_right ?_ 1
    by_cases hp2 : p = 2
    · subst hp2
      simp only [Bfun, ↓reduceIte]
      have hz : ∑ k ∈ Finset.Icc 1 X, |gAF m N (2 ^ k)| / ((2 ^ k : ℕ) : ℝ) ^ (1 - η) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [abs_gAF_two_pow m N k (Finset.mem_Icc.mp hk).1, zero_div]
      rw [hz]
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      let r : ℝ := ((p : ℝ) ^ (1 - η))⁻¹
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 1 / 2 := by
        dsimp only [r]
        have hge2 := prime_rpow_ge_two hp3 (by linarith : η ≤ 1 / 4)
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hpow_eq : ∀ k : ℕ, (((p ^ k : ℕ) : ℝ) ^ (1 - η))⁻¹ = r ^ k := by
        intro k
        dsimp only [r]
        rw [Nat.cast_pow, inv_pow, ← Real.rpow_natCast_mul (by positivity),
          mul_comm (k : ℝ), Real.rpow_mul_natCast (by positivity)]
      by_cases hbad : p ∈ S_bad
      · simp only [Bfun, hp2, hbad, ↓reduceIte]
        calc
          ∑ k ∈ Finset.Icc 1 X, |gAF m N (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ (1 - η)
            ≤ ∑ k ∈ Finset.Icc 1 X, 4 * r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [div_eq_mul_inv, hpow_eq k]
              exact mul_le_mul_of_nonneg_right
                (abs_gAF_prime_pow_le_four m N hp (Finset.mem_Icc.mp hk).1) (pow_nonneg hr0 k)
          _ = 4 * ∑ k ∈ Finset.Icc 1 X, r ^ k := by rw [← Finset.mul_sum]
          _ ≤ 4 * (2 * r) := mul_le_mul_of_nonneg_left (geom_sum_le_two_mul hr0 hr1 X) (by norm_num)
          _ = 8 / (p : ℝ) ^ (1 - η) := by dsimp only [r]; ring
      · simp only [Bfun, hp2, hbad, ↓reduceIte]
        have hcop : Nat.Coprime p (m * LConst * N) := by
          refine hp.coprime_iff_not_dvd.mpr fun hdvd => hbad ?_
          exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, by
            have : LConst ≠ 0 := by decide
            positivity⟩
        calc
          ∑ k ∈ Finset.Icc 1 X, |gAF m N (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ (1 - η)
            ≤ ∑ k ∈ Finset.Icc 1 X, (1000 / Real.sqrt (p : ℝ)) * r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [div_eq_mul_inv, hpow_eq k]
              exact mul_le_mul_of_nonneg_right
                (abs_gAF_prime_pow_good m N hp (Finset.mem_Icc.mp hk).1 hcop) (pow_nonneg hr0 k)
          _ = (1000 / Real.sqrt (p : ℝ)) * ∑ k ∈ Finset.Icc 1 X, r ^ k := by rw [← Finset.mul_sum]
          _ ≤ (1000 / Real.sqrt (p : ℝ)) * (2 * r) :=
              mul_le_mul_of_nonneg_left (geom_sum_le_two_mul hr0 hr1 X) (by positivity)
          _ ≤ 2000 / (p : ℝ) ^ ((5 : ℝ) / 4) := by
              dsimp only [r]
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
              have h1 : (1000 / Real.sqrt (p : ℝ)) * (2 * ((p : ℝ) ^ (1 - η))⁻¹) =
                  2000 / (p : ℝ) ^ (3 / 2 - η) := by
                rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 - η = (1 / 2 : ℝ) + (1 - η) by ring,
                  Real.rpow_add hp_pos]
                ring
              rw [h1]
              refine div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hp_pos _) ?_
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
  have hprod_le : ∏ p ∈ Primes, (1 + ∑ k ∈ Finset.Icc 1 X, |gAF m N (p ^ k)| / ((p ^ k : ℕ) : ℝ) ^ (1 - η)) ≤
      Real.exp (∑ p ∈ Primes, Bfun p) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p _ => by positivity) hfactor_le
  -- Bound sum_{p in Primes} Bfun p <= 11000 + 128 * log(log P)
  have hB_sum : ∑ p ∈ Primes, Bfun p ≤ 11000 + 128 * Real.log (Real.log (P : ℝ)) := by
    let P_bad := Primes.filter (fun p => p ≠ 2 ∧ p ∈ S_bad)
    let P_good := Primes.filter (fun p => p ≠ 2 ∧ p ∉ S_bad)
    have hsplit : ∑ p ∈ Primes, Bfun p ≤
        (∑ p ∈ P_bad, 8 / (p : ℝ) ^ (1 - η)) +
        (∑ p ∈ P_good, 2000 / (p : ℝ) ^ ((5 : ℝ) / 4)) := by
      have h1 : ∑ p ∈ Primes, Bfun p =
          ∑ p ∈ Primes, ((if p ≠ 2 ∧ p ∈ S_bad then 8 / (p : ℝ) ^ (1 - η) else 0) +
            (if p ≠ 2 ∧ p ∉ S_bad then 2000 / (p : ℝ) ^ ((5 : ℝ) / 4) else 0)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [Bfun]
        by_cases h2 : p = 2
        · simp [h2]
        · by_cases hb : p ∈ S_bad <;> simp [h2, hb]
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    -- Good sum <= 2000 * 5 = 10000
    have hgood : ∑ p ∈ P_good, 2000 / (p : ℝ) ^ ((5 : ℝ) / 4) ≤ 10000 := by
      have hsub : P_good ⊆ Finset.Icc 1 X :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc
        ∑ p ∈ P_good, 2000 / (p : ℝ) ^ ((5 : ℝ) / 4)
          = 2000 * ∑ p ∈ P_good, ((p : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2000 * ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
              (by norm_num)
        _ ≤ 2000 * 5 := mul_le_mul_of_nonneg_left (sum_inv_five_fourths_le X) (by norm_num)
        _ = 10000 := by norm_num
    -- Bad primes cardinality K <= 16 * log P
    have hK_le : (S_bad.card : ℝ) ≤ 16 * Real.log (P : ℝ) := by
      have hprod_le_nat : 2 ^ S_bad.card ≤ m * LConst * N := by
        have h1 : 2 ^ S_bad.card ≤ ∏ p ∈ S_bad, p := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod fun p hp =>
            (Nat.mem_primeFactors.mp hp).1.two_le
        have hprod_dvd : (∏ p ∈ S_bad, p) ∣ m * LConst * N := Nat.prod_primeFactors_dvd _
        have hpos : 0 < m * LConst * N := by
          have : 0 < LConst := by decide
          positivity
        exact h1.trans (Nat.le_of_dvd hpos hprod_dvd)
      have hL_le : LConst ≤ P ^ 4 := by
        have h1 : 32 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hP_ge_32 4
        have h2 : LConst ≤ 32 ^ 4 := by decide
        omega
      have htot_nat : m * LConst * N ≤ P ^ 11 := by
        have h1 : m * LConst * N ≤ (4 * P ^ 2) * P ^ 4 * (2 * P ^ 4) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul hm2 hL_le) hN2
        have h2 : (4 * P ^ 2) * P ^ 4 * (2 * P ^ 4) = 8 * P ^ 10 := by ring
        have h3 : 8 * P ^ 10 ≤ P * P ^ 10 := Nat.mul_le_mul_right _ (by omega)
        have h4 : P * P ^ 10 = P ^ 11 := by ring
        omega
      have h2K : ((2 : ℝ) ^ S_bad.card) ≤ (P : ℝ) ^ (11 : ℕ) := by
        exact_mod_cast hprod_le_nat.trans htot_nat
      have hlog := Real.log_le_log (by positivity) h2K
      rw [Real.log_pow, Real.log_pow] at hlog
      have hlog2 : (11 : ℝ) / 16 ≤ Real.log 2 := by
        have h2e : (Real.exp ((11 : ℝ) / 16)) ≤ 2 := by
          have h1 : (11 : ℝ) / 16 ≤ 1 := by norm_num
          have hb := Real.exp_bound (x := (11 : ℝ) / 16) (n := 4)
            (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
          rw [abs_le] at hb
          simp [Finset.sum_range_succ, Nat.factorial] at hb
          norm_num at hb
          linarith
        have := Real.log_le_log (Real.exp_pos _) h2e
        rwa [Real.log_exp] at this
      push_cast at hlog
      nlinarith [show (0 : ℝ) ≤ S_bad.card by positivity]
    -- Split P_bad at M_bad = Nat.ceil (16 * log P)
    let M_bad : ℕ := Nat.ceil (16 * Real.log (P : ℝ))
    have hM_ge : 16 * Real.log (P : ℝ) ≤ (M_bad : ℝ) := Nat.le_ceil _
    have hM_le : (M_bad : ℝ) ≤ 17 * Real.log (P : ℝ) := by
      have h1 : (M_bad : ℝ) < 16 * Real.log (P : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hM_pos : 1 ≤ M_bad := by
      have : (1 : ℝ) ≤ (M_bad : ℝ) := by linarith
      exact_mod_cast this
    have hM_pow_η : (M_bad : ℝ) ^ η ≤ 8 := by
      have hlogM : Real.log (M_bad : ℝ) ≤ Real.log 17 + Real.log (Real.log (P : ℝ)) := by
        have h := Real.log_le_log (by exact_mod_cast hM_pos) hM_le
        rwa [Real.log_mul (by norm_num) hL1_pos.ne'] at h
      have hlog17 : Real.log 17 ≤ 4 := by
        have h1 : (17 : ℝ) ≤ Real.exp 4 := by
          have h2 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          have h3 : ((5 : ℝ) / 2) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
        have := Real.log_le_log (by norm_num) h1
        rwa [Real.log_exp] at this
      have hexp_le : η * Real.log (M_bad : ℝ) ≤ 1 := by
        dsimp only [η]
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        linarith
      rw [Real.rpow_def_of_pos (by exact_mod_cast hM_pos), mul_comm]
      calc
        Real.exp (η * Real.log (M_bad : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_le
        _ ≤ 8 := by
          have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
          rw [abs_le] at hb
          simp [Finset.sum_range_succ, Nat.factorial] at hb
          norm_num at hb
          linarith
    let P_bad_lo := P_bad.filter (fun p => p ≤ M_bad)
    let P_bad_hi := P_bad.filter (fun p => M_bad < p)
    have hbad_split : ∑ p ∈ P_bad, 8 / (p : ℝ) ^ (1 - η) =
        (∑ p ∈ P_bad_lo, 8 / (p : ℝ) ^ (1 - η)) + (∑ p ∈ P_bad_hi, 8 / (p : ℝ) ^ (1 - η)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not P_bad (fun p => p ≤ M_bad)
        (fun p => 8 / (p : ℝ) ^ (1 - η))
      rw [← h1]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp [P_bad_hi, not_le]
    have hbad_lo : ∑ p ∈ P_bad_lo, 8 / (p : ℝ) ^ (1 - η) ≤
        64 * (1 + Real.log 17 + Real.log (Real.log (P : ℝ))) := by
      have hsub : P_bad_lo ⊆ Finset.Icc 1 M_bad := by
        intro p hp
        obtain ⟨hp_bad, hle⟩ := Finset.mem_filter.mp hp
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_bad).1).2
        exact Finset.mem_Icc.mpr ⟨hp_pr.pos, hle⟩
      have hterm : ∀ p ∈ P_bad_lo, 8 / (p : ℝ) ^ (1 - η) ≤ 64 * (1 / (p : ℝ)) := by
        intro p hp
        have hpIcc := Finset.mem_Icc.mp (hsub hp)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpIcc.1
        have hp_eta : (p : ℝ) ^ η ≤ 8 :=
          (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hpIcc.2) hη_pos.le).trans hM_pow_η
        rw [Real.rpow_sub hp_pos, Real.rpow_one, div_div_eq_mul_div]
        have : 8 * (p : ℝ) ^ η / (p : ℝ) = (8 * (p : ℝ) ^ η) * (1 / (p : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hlogM : Real.log (M_bad : ℝ) ≤ Real.log 17 + Real.log (Real.log (P : ℝ)) := by
        have h := Real.log_le_log (by exact_mod_cast hM_pos) hM_le
        rwa [Real.log_mul (by norm_num) hL1_pos.ne'] at h
      calc
        ∑ p ∈ P_bad_lo, 8 / (p : ℝ) ^ (1 - η)
          ≤ ∑ p ∈ P_bad_lo, 64 * (1 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = 64 * ∑ p ∈ P_bad_lo, (1 / (p : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 64 * ∑ n ∈ Finset.Icc 1 M_bad, (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 64 * (1 + Real.log (M_bad : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_nat_le_one_add_log' M_bad hM_pos) (by norm_num)
        _ ≤ 64 * (1 + Real.log 17 + Real.log (Real.log (P : ℝ))) := by linarith
    have hbad_hi : ∑ p ∈ P_bad_hi, 8 / (p : ℝ) ^ (1 - η) ≤ 64 := by
      have hsub_S : P_bad_hi ⊆ S_bad := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have hcard_le : (P_bad_hi.card : ℝ) ≤ (M_bad : ℝ) :=
        ((by exact_mod_cast Finset.card_le_card hsub_S : (P_bad_hi.card : ℝ) ≤ S_bad.card).trans
          hK_le).trans hM_ge
      have hM_posR : (0 : ℝ) < (M_bad : ℝ) := by exact_mod_cast hM_pos
      calc
        ∑ p ∈ P_bad_hi, 8 / (p : ℝ) ^ (1 - η)
          ≤ ∑ _p ∈ P_bad_hi, 8 / (M_bad : ℝ) ^ (1 - η) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hgt : M_bad < p := (Finset.mem_filter.mp hp).2
            exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hM_posR _)
              (Real.rpow_le_rpow hM_posR.le (by exact_mod_cast hgt.le) (by linarith))
        _ = (P_bad_hi.card : ℝ) * (8 / (M_bad : ℝ) ^ (1 - η)) := by simp
        _ ≤ (M_bad : ℝ) * (8 / (M_bad : ℝ) ^ (1 - η)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 8 * (M_bad : ℝ) ^ η := by
            rw [Real.rpow_sub hM_posR, Real.rpow_one]
            field_simp [hM_posR.ne', (Real.rpow_pos_of_pos hM_posR η).ne']
        _ ≤ 64 := by linarith [hM_pow_η]
    have hlog17 : Real.log 17 ≤ 4 := by
      have h1 : (17 : ℝ) ≤ Real.exp 4 := by
        have h2 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h3 : ((5 : ℝ) / 2) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
        rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
      have := Real.log_le_log (by norm_num) h1
      rwa [Real.log_exp] at this
    linarith
  have hexp_eq : Real.exp (11000 + 128 * Real.log (Real.log (P : ℝ))) =
      Real.exp 11000 * (Real.log (P : ℝ)) ^ (128 : ℝ) := by
    rw [Real.exp_add, mul_comm (128 : ℝ), ← Real.rpow_def_of_pos hL1_pos]
  exact heuler.trans (hprod_le.trans ((Real.exp_le_exp.mpr hB_sum).trans_eq hexp_eq))

/-! ### Part 4: Convolution truncation and Abel summation -/

lemma sum_hFun_eq_conv (m N X : ℕ) :
    ∑ v ∈ Finset.Icc 1 X, hFun m N v =
      ∑ d ∈ Finset.Icc 1 X, gAF m N d *
        ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ) := by
  have hconv : ∀ v ∈ Finset.Icc 1 X,
      hFun m N v = ∑ x ∈ Nat.divisorsAntidiagonal v, gAF m N x.1 * chi4MuAF x.2 := by
    intro v _
    have h := congrArg (fun f : ArithmeticFunction ℝ => f v) (gAF_mul_chi4MuAF m N).symm
    simpa only [hAF, ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply] using h
  rw [Finset.sum_congr rfl hconv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => ⟨s.2.1, s.2.2⟩)
    (fun s => ⟨s.1 * s.2, (s.1, s.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hv, hdiv⟩ := Finset.mem_sigma.mp hs
    obtain ⟨hmul, hv0⟩ := Nat.mem_divisorsAntidiagonal.mp hdiv
    have hvIcc := Finset.mem_Icc.mp hv
    have hd_pos : 0 < s.2.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hmul; omega)
    have hq_pos : 0 < s.2.2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hmul; omega)
    have hd_le : s.2.1 ≤ X := by
      have : s.2.1 ≤ s.1 := Nat.le_of_dvd hvIcc.1 ⟨s.2.2, hmul.symm⟩
      omega
    have hq_le : s.2.2 ≤ X / s.2.1 := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hvIcc.2)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
  · intro s hs
    obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp hs
    have hdIcc := Finset.mem_Icc.mp hd
    have hqIcc := Finset.mem_Icc.mp hq
    have hprod_pos : 0 < s.1 * s.2 := Nat.mul_pos hdIcc.1 hqIcc.1
    have hprod_le : s.1 * s.2 ≤ X := by
      have := (Nat.le_div_iff_mul_le hdIcc.1).mp hqIcc.2
      rwa [mul_comm] at this
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod_pos.ne'⟩⟩
  · intro s hs
    obtain ⟨_, hdiv⟩ := Finset.mem_sigma.mp hs
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hdiv).1
    exact Sigma.ext hmul (heq_of_eq (by cases s.2; rfl))
  · intro s _; rfl
  · intro s _; rfl

private lemma abel_summation_inv (f : ℕ → ℝ) (V1 V2 : ℕ) (hV1 : 1 ≤ V1) (hV12 : V1 ≤ V2) :
    let S : ℕ → ℝ := fun n => ∑ v ∈ Finset.Icc 1 n, f v
    ∑ v ∈ Finset.Icc V1 V2, f v / (v : ℝ) =
      S V2 / (V2 : ℝ) - S (V1 - 1) / (V1 : ℝ) +
      ∑ v ∈ Finset.Icc V1 (V2 - 1), S v * (1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ)) := by
  intro S
  have hS_step : ∀ v : ℕ, 1 ≤ v → f v = S v - S (v - 1) := by
    intro v hv
    dsimp only [S]
    have hsplit : Finset.Icc 1 v = insert v (Finset.Icc 1 (v - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    ring
  induction V2 with
  | zero => omega
  | succ m ih =>
    by_cases heq : V1 = m + 1
    · subst heq
      have hemp : Finset.Icc (m + 1) m = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, hemp, Finset.sum_empty, add_zero,
        hS_step (m + 1) (by omega), Nat.add_sub_cancel]
      ring
    · have hle : V1 ≤ m := by omega
      have hsplit1 : Finset.Icc V1 (m + 1) = insert (m + 1) (Finset.Icc V1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc V1 m = insert m (Finset.Icc V1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), ih hle, Nat.add_sub_cancel,
        hsplit2, Finset.sum_insert (by simp; omega), hS_step (m + 1) (by omega), Nat.add_sub_cancel]
      ring

set_option maxHeartbeats 800000 in
/-- Main inner-sum cancellation bound: for any target exponent E > 0, choosing B large enough
gives |sum_{v=V1}^{V2} hFun m N v / v| <= C_in / (log P)^E whenever V1 >= exp(B * (log log P)^2). -/
theorem euler_inner_sum_bound (E : ℝ) (hE : 0 < E) :
    ∃ B C_in : ℝ, 0 < B ∧ 0 < C_in ∧ ∃ P0 : ℕ, 32 ≤ P0 ∧
      ∀ (P m N V1 V2 : ℕ),
        P0 ≤ P →
        1 ≤ m → m ≤ 4 * P ^ 2 →
        1 ≤ N → N ≤ 2 * P ^ 4 →
        1 ≤ V1 → V2 ≤ 4 * P ^ 2 →
        Real.exp (B * (Real.log (Real.log (P : ℝ))) ^ 2) ≤ (V1 : ℝ) →
          |∑ v ∈ Finset.Icc V1 V2, hFun m N v / (v : ℝ)| ≤
            C_in / (Real.log (P : ℝ)) ^ E := by
  obtain ⟨Cμ, hCμ, cμ, hcμ, hmoeb⟩ := twisted_moebius_chi4_bound
  let E' : ℝ := E + 132
  let B : ℝ := max (max 16 (8 * E')) (8 * (E' / cμ) ^ 2)
  have hB16 : 16 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_pos : 0 < B := by linarith
  have hB_E1 : E' ≤ B / 8 := by
    have : 8 * E' ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hB_E2 : E' ≤ cμ * Real.sqrt (B / 8) := by
    have h1 : 8 * (E' / cμ) ^ 2 ≤ B := le_max_right _ _
    have h2 : (E' / cμ) ^ 2 ≤ B / 8 := by linarith
    have h3 : E' / cμ ≤ Real.sqrt (B / 8) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact h2
    have h4 := mul_le_mul_of_nonneg_left h3 hcμ.le
    rwa [mul_div_cancel₀ _ hcμ.ne'] at h4
  let C_H : ℝ := (Cμ + 1) * Real.exp 11000
  let C_in : ℝ := 10 * C_H
  have hCH_pos : 0 < C_H := by positivity
  have hCin_pos : 0 < C_in := by positivity
  -- Pick P0 so that log(log P) >= 4 (i.e. P >= ceil(exp(exp 4)) + 32)
  let P0 : ℕ := Nat.ceil (Real.exp (Real.exp 4)) + 32
  refine ⟨B, C_in, hB_pos, hCin_pos, P0, by dsimp [P0]; omega, ?_⟩
  intro P m N V1 V2 hP hm1 hm2 hN1 hN2 hV1 hV2 hV1_lb
  have hP_ge : Real.exp (Real.exp 4) ≤ (P : ℝ) := by
    have h1 : Real.exp (Real.exp 4) ≤ (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) ≤ (P0 : ℝ) := by dsimp [P0]; push_cast; linarith
    exact h1.trans (h2.trans (by exact_mod_cast hP))
  have hP_pos : (0 : ℝ) < (P : ℝ) := (Real.exp_pos _).trans_le hP_ge
  have hL1_ge : Real.exp 4 ≤ Real.log (P : ℝ) := by
    rw [← Real.log_exp (Real.exp 4)]
    exact Real.log_le_log (Real.exp_pos _) hP_ge
  have hL1_pos : 0 < Real.log (P : ℝ) := (Real.exp_pos _).trans_le hL1_ge
  have hL2_ge : 4 ≤ Real.log (Real.log (P : ℝ)) := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos _) hL1_ge
  have hL2_pos : 0 < Real.log (Real.log (P : ℝ)) := by linarith
  have hL1_ge_4 : 4 ≤ Real.log (P : ℝ) := by
    have : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  -- Step A: bound for the sum |H(X)| <= C_H * X / (log P)^{E + 4} for X >= exp(B/2 * L2^2)
  have hH_bound : ∀ X : ℕ, Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) ≤ (X : ℝ) →
      |∑ v ∈ Finset.Icc 1 X, hFun m N v| ≤ C_H * (X : ℝ) / (Real.log (P : ℝ)) ^ (E + 4) := by
    intro X hX_lb
    have hX_ge_16 : (16 : ℝ) ≤ (X : ℝ) := by
      have h1 : (64 : ℝ) ≤ (B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2 := by nlinarith
      have h2 : (16 : ℝ) ≤ Real.exp 64 := by linarith [Real.add_one_le_exp (64 : ℝ)]
      exact h2.trans ((Real.exp_le_exp.mpr h1).trans hX_lb)
    have hX_nat_16 : 16 ≤ X := by exact_mod_cast hX_ge_16
    have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlogX_lb : (B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2 ≤ Real.log (X : ℝ) := by
      rw [← Real.log_exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hX_lb
    let η : ℝ := 1 / (2 * Real.log (Real.log (P : ℝ)))
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 8 := by dsimp [η]; rw [div_le_iff₀ (by positivity)]; linarith
    have heuler := euler_g_sum_bound (X := X) hL2_ge hm1 hm2 hN1 hN2
    rw [sum_hFun_eq_conv]
    let Dcut := Nat.sqrt X
    have hDcut_ge : 4 ≤ Dcut := by
      dsimp only [Dcut]; rw [Nat.le_sqrt]; omega
    have hDcut_le : Dcut ≤ X := Nat.sqrt_le_self X
    have hsplit_d : Finset.Icc 1 X = Finset.Icc 1 Dcut ∪ Finset.Icc (Dcut + 1) X := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_d : Disjoint (Finset.Icc 1 Dcut) (Finset.Icc (Dcut + 1) X) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_d, Finset.sum_union hdisj_d]
    have htri := abs_add_le
      (∑ d ∈ Finset.Icc 1 Dcut, gAF m N d *
        ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ))
      (∑ d ∈ Finset.Icc (Dcut + 1) X, gAF m N d *
        ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ))
    -- Head: d <= Dcut => X / d >= Dcut >= 4, log(X / d) >= (1/2) * log X
    have hhead :
        |∑ d ∈ Finset.Icc 1 Dcut, gAF m N d *
          ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| ≤
        Cμ * (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
          ∑ d ∈ Finset.Icc 1 X, |gAF m N d| / (d : ℝ) ^ (1 - η) := by
      have hdecay : ∀ d ∈ Finset.Icc 1 Dcut,
          |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| ≤
          Cμ * ((X : ℝ) / (d : ℝ) ^ (1 - η)) * (Real.log (P : ℝ)) ^ (-E') := by
        intro d hd
        have hdIcc := Finset.mem_Icc.mp hd
        have hqd_ge : Dcut ≤ X / d := by
          rw [Nat.le_div_iff_mul_le hdIcc.1]
          exact (Nat.mul_le_mul_left Dcut hdIcc.2).trans (Nat.sqrt_le X)
        have hqd2 : 2 ≤ X / d := by omega
        have hmb := hmoeb (X / d) hqd2
        have hXd_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hdIcc.1 : (0 : ℝ) < d)]
          exact_mod_cast Nat.div_mul_le_self X d
        have hd_pow : (d : ℝ) ^ (1 - η) ≤ (d : ℝ) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdIcc.1
          calc
            (d : ℝ) ^ (1 - η) ≤ (d : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
            _ = (d : ℝ) := Real.rpow_one _
        have hXd_eta : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) ^ (1 - η) :=
          hXd_le.trans (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos (by exact_mod_cast hdIcc.1) _) hd_pow)
        -- log(X / d) >= (1/2) * log X - log 2 >= (1/2) * (B/2) * L2^2 = (B/4) * L2^2? Wait: X/d >= sqrt(X)/2
        have hqd_sq : Real.sqrt (X : ℝ) / 2 ≤ ((X / d : ℕ) : ℝ) := by
          have h1 : Real.sqrt (X : ℝ) ≤ (Dcut : ℝ) + 1 := by
            have hlt : (X : ℝ) < ((Dcut + 1 : ℕ) : ℝ) ^ 2 := by
              have : X < (Dcut + 1) ^ 2 := by
                simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt X
              exact_mod_cast this
            have hsq := Real.sqrt_lt_sqrt hX_pos.le hlt
            rw [Real.sqrt_sq (by positivity)] at hsq
            push_cast at hsq; linarith
          have hDcutR : (4 : ℝ) ≤ (Dcut : ℝ) := by exact_mod_cast hDcut_ge
          have h2 : (Dcut : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hqd_ge
          linarith
        have hlog_qd : (B / 8) * (Real.log (Real.log (P : ℝ))) ^ 2 ≤ Real.log ((X / d : ℕ) : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hqd_sq
          rw [Real.log_div (Real.sqrt_pos.mpr hX_pos).ne' (by norm_num), Real.log_sqrt hX_pos.le] at h1
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
            rwa [Real.log_exp] at this
          have hmargin : 1 ≤ (B / 8) * (Real.log (Real.log (P : ℝ))) ^ 2 := by nlinarith
          linarith
        have hsqrt_qd : E' * Real.log (Real.log (P : ℝ)) ≤ cμ * Real.sqrt (Real.log ((X / d : ℕ) : ℝ)) := by
          have h1 := Real.sqrt_le_sqrt hlog_qd
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL2_pos.le] at h1
          calc
            E' * Real.log (Real.log (P : ℝ))
              ≤ (cμ * Real.sqrt (B / 8)) * Real.log (Real.log (P : ℝ)) :=
                mul_le_mul_of_nonneg_right hB_E2 hL2_pos.le
            _ = cμ * (Real.sqrt (B / 8) * Real.log (Real.log (P : ℝ))) := by ring
            _ ≤ cμ * Real.sqrt (Real.log ((X / d : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hcμ.le
        have hexp_qd : Real.exp (-cμ * Real.sqrt (Real.log ((X / d : ℕ) : ℝ))) ≤
            (Real.log (P : ℝ)) ^ (-E') := by
          rw [Real.rpow_def_of_pos hL1_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        calc
          |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)|
            ≤ Cμ * ((X / d : ℕ) : ℝ) * Real.exp (-cμ * Real.sqrt (Real.log ((X / d : ℕ) : ℝ))) := hmb
          _ ≤ Cμ * ((X : ℝ) / (d : ℝ) ^ (1 - η)) * (Real.log (P : ℝ)) ^ (-E') := by gcongr
      calc
        |∑ d ∈ Finset.Icc 1 Dcut, gAF m N d *
            ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)|
          ≤ ∑ d ∈ Finset.Icc 1 Dcut, |gAF m N d| *
              |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => by rw [abs_mul])
        _ ≤ ∑ d ∈ Finset.Icc 1 Dcut, |gAF m N d| *
              (Cμ * ((X : ℝ) / (d : ℝ) ^ (1 - η)) * (Real.log (P : ℝ)) ^ (-E')) :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hdecay d hd) (abs_nonneg _)
        _ = Cμ * (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
              ∑ d ∈ Finset.Icc 1 Dcut, |gAF m N d| / (d : ℝ) ^ (1 - η) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Cμ * (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
              ∑ d ∈ Finset.Icc 1 X, |gAF m N d| / (d : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega)
                (fun _ _ _ => by positivity)) (by positivity)
    -- Tail: d > Dcut => d >= sqrt X => d^(-eta) <= X^(-eta/2) <= (log P)^{-B/8} <= (log P)^{-E'}
    have htail :
        |∑ d ∈ Finset.Icc (Dcut + 1) X, gAF m N d *
          ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| ≤
        (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
          ∑ d ∈ Finset.Icc 1 X, |gAF m N d| / (d : ℝ) ^ (1 - η) := by
      have hX_eta : (X : ℝ) ^ (-η / 2) ≤ (Real.log (P : ℝ)) ^ (-E') := by
        rw [Real.rpow_def_of_pos hX_pos, Real.rpow_def_of_pos hL1_pos]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (B / 8) * Real.log (Real.log (P : ℝ)) ≤ (η / 2) * Real.log (X : ℝ) := by
          dsimp only [η]
          have h2 : (1 / (4 * Real.log (Real.log (P : ℝ)))) *
              ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) =
              (B / 8) * Real.log (Real.log (P : ℝ)) := by
            field_simp [hL2_pos.ne']
            ring
          calc
            (B / 8) * Real.log (Real.log (P : ℝ))
              = (1 / (4 * Real.log (Real.log (P : ℝ)))) *
                  ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) := h2.symm
            _ ≤ (1 / (4 * Real.log (Real.log (P : ℝ)))) * Real.log (X : ℝ) :=
                mul_le_mul_of_nonneg_left hlogX_lb (by positivity)
            _ = (1 / (2 * Real.log (Real.log (P : ℝ))) / 2) * Real.log (X : ℝ) := by ring
        have h2 : E' * Real.log (Real.log (P : ℝ)) ≤ (B / 8) * Real.log (Real.log (P : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_E1 hL2_pos.le
        linarith
      have hterm_tail : ∀ d ∈ Finset.Icc (Dcut + 1) X,
          |gAF m N d| * |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| ≤
          (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') * (|gAF m N d| / (d : ℝ) ^ (1 - η)) := by
        intro d hd
        have hdIcc := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have htriv : |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| ≤
            (X : ℝ) / (d : ℝ) := by
          have h1 : |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| ≤
              ((X / d : ℕ) : ℝ) := by
            calc
              _ ≤ ∑ q ∈ Finset.Icc 1 (X / d), |(chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _q ∈ Finset.Icc 1 (X / d), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun q _ => ?_
                  rw [abs_mul]
                  have hμ : |((μ q : ℤ) : ℝ)| ≤ 1 := by
                    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
                  nlinarith [abs_chi4Int_le_one q, abs_nonneg (chi4Int q : ℝ), abs_nonneg ((μ q : ℤ) : ℝ)]
              _ = ((X / d : ℕ) : ℝ) := by simp
          have h2 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self X d
          exact h1.trans h2
        have hd_ge_sq : Real.sqrt (X : ℝ) ≤ (d : ℝ) := by
          have hlt : X < d ^ 2 := by
            have h1 : Dcut + 1 ≤ d := hdIcc.1
            have h2 : X < (Dcut + 1) ^ 2 := by
              simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt X
            exact h2.trans_le (Nat.pow_le_pow_left h1 2)
          have hltR : (X : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hlt
          rw [Real.sqrt_le_left hd_pos.le]
          exact hltR.le
        have hd_neg_eta : (d : ℝ) ^ (-η) ≤ (X : ℝ) ^ (-η / 2) := by
          rw [Real.rpow_neg hd_pos.le, show -η / 2 = -(η / 2) by ring, Real.rpow_neg hX_pos.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) ?_
          calc
            (X : ℝ) ^ (η / 2) = (Real.sqrt (X : ℝ)) ^ η := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 1; ring
            _ ≤ (d : ℝ) ^ η := Real.rpow_le_rpow (Real.sqrt_nonneg _) hd_ge_sq hη_pos.le
        have hdiv_eq : (X : ℝ) / (d : ℝ) = (X : ℝ) * (d : ℝ) ^ (-η) / (d : ℝ) ^ (1 - η) := by
          rw [Real.rpow_sub hd_pos, Real.rpow_one, Real.rpow_neg hd_pos.le]
          field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos η).ne']
        calc
          |gAF m N d| * |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)|
            ≤ |gAF m N d| * ((X : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left htriv (abs_nonneg _)
          _ = |gAF m N d| * ((X : ℝ) * (d : ℝ) ^ (-η) / (d : ℝ) ^ (1 - η)) := by rw [hdiv_eq]
          _ ≤ |gAF m N d| * ((X : ℝ) * (Real.log (P : ℝ)) ^ (-E') / (d : ℝ) ^ (1 - η)) := by
              gcongr
              exact hd_neg_eta.trans hX_eta
          _ = (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') * (|gAF m N d| / (d : ℝ) ^ (1 - η)) := by ring
      calc
        |∑ d ∈ Finset.Icc (Dcut + 1) X, gAF m N d *
            ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)|
          ≤ ∑ d ∈ Finset.Icc (Dcut + 1) X, |gAF m N d| *
              |∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => by rw [abs_mul])
        _ ≤ ∑ d ∈ Finset.Icc (Dcut + 1) X,
              (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') * (|gAF m N d| / (d : ℝ) ^ (1 - η)) :=
            Finset.sum_le_sum hterm_tail
        _ = (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
              ∑ d ∈ Finset.Icc (Dcut + 1) X, |gAF m N d| / (d : ℝ) ^ (1 - η) := by
            rw [Finset.mul_sum]
        _ ≤ (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
              ∑ d ∈ Finset.Icc 1 X, |gAF m N d| / (d : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega)
                (fun _ _ _ => by positivity)) (by positivity)
    -- Combine head + tail with Euler bound
    have hpow_comb : (Real.log (P : ℝ)) ^ (-E') * (Real.log (P : ℝ)) ^ (128 : ℝ) =
        1 / (Real.log (P : ℝ)) ^ (E + 4) := by
      rw [← Real.rpow_add hL1_pos, show -E' + 128 = -(E + 4) by dsimp only [E']; ring,
        Real.rpow_neg hL1_pos.le, one_div]
    calc
      |∑ d ∈ Finset.Icc 1 Dcut, gAF m N d *
            ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ) +
          ∑ d ∈ Finset.Icc (Dcut + 1) X, gAF m N d *
            ∑ q ∈ Finset.Icc 1 (X / d), (chi4Int q : ℝ) * ((μ q : ℤ) : ℝ)|
        ≤ (Cμ + 1) * (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
            ∑ d ∈ Finset.Icc 1 X, |gAF m N d| / (d : ℝ) ^ (1 - η) := by linarith
      _ ≤ (Cμ + 1) * (X : ℝ) * (Real.log (P : ℝ)) ^ (-E') *
            (Real.exp 11000 * (Real.log (P : ℝ)) ^ (128 : ℝ)) := by gcongr
      _ = C_H * (X : ℝ) * ((Real.log (P : ℝ)) ^ (-E') * (Real.log (P : ℝ)) ^ (128 : ℝ)) := by
          dsimp only [C_H]; ring
      _ = C_H * (X : ℝ) / (Real.log (P : ℝ)) ^ (E + 4) := by rw [hpow_comb]; ring
  -- Step B: Abel summation on [V1, V2]
  by_cases hV12 : V1 ≤ V2
  · have hV1_ge_exp2 : Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) ≤ ((V1 - 1 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) * Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) ≤
          Real.exp (B * (Real.log (Real.log (P : ℝ))) ^ 2) := by
        have hgap : (2 : ℝ) ≤ Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) := by
          have : (64 : ℝ) ≤ (B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2 := by nlinarith
          linarith [Real.add_one_le_exp (64 : ℝ), Real.exp_le_exp.mpr this]
        calc
          (2 : ℝ) * Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2)
            ≤ Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) *
                Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le
          _ = Real.exp (B * (Real.log (Real.log (P : ℝ))) ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) :=
        Real.one_le_exp (by positivity)
      rw [Nat.cast_sub hV1, Nat.cast_one]
      linarith
    have hV_ge : ∀ v : ℕ, V1 - 1 ≤ v →
        Real.exp ((B / 2) * (Real.log (Real.log (P : ℝ))) ^ 2) ≤ (v : ℝ) :=
      fun v hv => hV1_ge_exp2.trans (by exact_mod_cast hv)
    let S : ℕ → ℝ := fun n => ∑ v ∈ Finset.Icc 1 n, hFun m N v
    have habel := abel_summation_inv (hFun m N) V1 V2 hV1 hV12
    rw [habel]
    have hT1 : |S V2 / (V2 : ℝ)| ≤ C_H / (Real.log (P : ℝ)) ^ (E + 4) := by
      have hV2_pos : (0 : ℝ) < (V2 : ℝ) := by exact_mod_cast (by omega : 0 < V2)
      rw [abs_div, abs_of_pos hV2_pos, div_le_iff₀ hV2_pos]
      calc
        |S V2| ≤ C_H * (V2 : ℝ) / (Real.log (P : ℝ)) ^ (E + 4) := hH_bound V2 (hV_ge V2 (by omega))
        _ = C_H / (Real.log (P : ℝ)) ^ (E + 4) * (V2 : ℝ) := by ring
    have hT2 : |S (V1 - 1) / (V1 : ℝ)| ≤ C_H / (Real.log (P : ℝ)) ^ (E + 4) := by
      have hV1_pos : (0 : ℝ) < (V1 : ℝ) := by exact_mod_cast hV1
      have hV1m_le : ((V1 - 1 : ℕ) : ℝ) ≤ (V1 : ℝ) := by exact_mod_cast Nat.sub_le V1 1
      rw [abs_div, abs_of_pos hV1_pos, div_le_iff₀ hV1_pos]
      calc
        |S (V1 - 1)| ≤ C_H * ((V1 - 1 : ℕ) : ℝ) / (Real.log (P : ℝ)) ^ (E + 4) :=
          hH_bound (V1 - 1) (hV_ge (V1 - 1) le_rfl)
        _ ≤ C_H * (V1 : ℝ) / (Real.log (P : ℝ)) ^ (E + 4) := by gcongr
        _ = C_H / (Real.log (P : ℝ)) ^ (E + 4) * (V1 : ℝ) := by ring
    have hT3 : |∑ v ∈ Finset.Icc V1 (V2 - 1), S v * (1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ))| ≤
        (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (1 + Real.log ((4 * P ^ 2 : ℕ) : ℝ)) := by
      have h4P2_pos : 1 ≤ 4 * P ^ 2 := by
        have hP1 : 1 ≤ P := by omega
        nlinarith
      calc
        |∑ v ∈ Finset.Icc V1 (V2 - 1), S v * (1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ))|
          ≤ ∑ v ∈ Finset.Icc V1 (V2 - 1), |S v * (1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ Finset.Icc V1 (V2 - 1),
              (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (1 / (v : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvIcc := Finset.mem_Icc.mp hv
            have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
            have hv1_pos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
            have hdiff_eq : 1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ) =
                1 / ((v : ℝ) * ((v + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hv_pos.ne', (show (v : ℝ) + 1 ≠ 0 by linarith)]; ring
            rw [abs_mul, hdiff_eq, abs_of_pos (one_div_pos.mpr (mul_pos hv_pos hv1_pos))]
            have hSv := hH_bound v (hV_ge v (by omega))
            calc
              |S v| * (1 / ((v : ℝ) * ((v + 1 : ℕ) : ℝ)))
                ≤ (C_H * (v : ℝ) / (Real.log (P : ℝ)) ^ (E + 4)) *
                    (1 / ((v : ℝ) * ((v + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hSv (by positivity)
              _ = (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (1 / ((v + 1 : ℕ) : ℝ)) := by
                  field_simp [hv_pos.ne', hv1_pos.ne']
              _ ≤ (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (1 / (v : ℝ)) := by
                  gcongr
                  exact_mod_cast Nat.le_succ v
        _ = (C_H / (Real.log (P : ℝ)) ^ (E + 4)) *
              ∑ v ∈ Finset.Icc V1 (V2 - 1), (1 / (v : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (C_H / (Real.log (P : ℝ)) ^ (E + 4)) *
              ∑ v ∈ Finset.Icc (1 : ℕ) (4 * P ^ 2), (1 / (v : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun v hv => by simp only [Finset.mem_Icc] at hv ⊢; omega)
              (fun _ _ _ => by positivity)
        _ ≤ (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (1 + Real.log ((4 * P ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_nat_le_one_add_log' (4 * P ^ 2) h4P2_pos) (by positivity)
    have hlog_4P2 : 1 + Real.log ((4 * P ^ 2 : ℕ) : ℝ) ≤ 4 * Real.log (P : ℝ) := by
      have hcast : ((4 * P ^ 2 : ℕ) : ℝ) = 4 * (P : ℝ) ^ 2 := by push_cast; ring
      rw [hcast, Real.log_mul (by norm_num) (pow_ne_zero 2 hP_pos.ne'), Real.log_pow]
      have hlog4 : Real.log 4 ≤ 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
          rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
        have h := Real.log_le_log (by norm_num) h4e
        rwa [Real.log_exp] at h
      push_cast
      linarith
    have hL1_pow : (Real.log (P : ℝ)) ^ (E + 4) =
        (Real.log (P : ℝ)) ^ E * (Real.log (P : ℝ)) ^ (4 : ℝ) := Real.rpow_add hL1_pos E 4
    have hL1_4 : 4 * Real.log (P : ℝ) ≤ (Real.log (P : ℝ)) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast
      exact le_trans (show 4 * Real.log (P : ℝ) ≤ Real.log (P : ℝ) ^ 2 by nlinarith)
        (pow_le_pow_right₀ (by linarith) (by decide))
    have h1_le_L1_4 : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ (4 : ℝ) := by linarith
    have htot_abs : |S V2 / (V2 : ℝ) - S (V1 - 1) / (V1 : ℝ) +
          ∑ v ∈ Finset.Icc V1 (V2 - 1), S v * (1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ))| ≤
        (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (2 + 4 * Real.log (P : ℝ)) := by
      have h1 := abs_add_le (S V2 / (V2 : ℝ) - S (V1 - 1) / (V1 : ℝ))
        (∑ v ∈ Finset.Icc V1 (V2 - 1), S v * (1 / (v : ℝ) - 1 / ((v + 1 : ℕ) : ℝ)))
      have h2 := abs_sub (S V2 / (V2 : ℝ)) (S (V1 - 1) / (V1 : ℝ))
      have h3 : (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (1 + Real.log ((4 * P ^ 2 : ℕ) : ℝ)) ≤
          (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (4 * Real.log (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_4P2 (by positivity)
      linarith
    calc
      _ ≤ (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (2 + 4 * Real.log (P : ℝ)) := htot_abs
      _ ≤ (C_H / (Real.log (P : ℝ)) ^ (E + 4)) * (10 * (Real.log (P : ℝ)) ^ (4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C_in / (Real.log (P : ℝ)) ^ E := by
          dsimp only [C_in]
          rw [hL1_pow]
          field_simp [(Real.rpow_pos_of_pos hL1_pos E).ne', (Real.rpow_pos_of_pos hL1_pos 4).ne']
  · have hemp : Finset.Icc V1 V2 = ∅ := by
      ext v; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity

end SunLargeProj
