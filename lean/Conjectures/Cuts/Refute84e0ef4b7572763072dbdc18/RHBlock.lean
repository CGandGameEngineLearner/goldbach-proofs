import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SmoothPrime4
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ElemSym
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron2

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

/-- Block width parameter for the fourth-order boxcar kernel. -/
def aBox (K : ℕ) : ℝ :=
  ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 5

/-- Lower endpoint of the removed prime window. -/
def L1Blk (K : ℕ) : ℕ := ⌊2 * ((K ^ 2 : ℕ) : ℝ) * Real.exp (-8 * aBox K)⌋₊

/-- Upper endpoint of the removed prime window. -/
def U1Blk (K : ℕ) : ℕ := ⌈8 * ((K ^ 2 : ℕ) : ℝ) * Real.exp (8 * aBox K)⌉₊

/-- First prime factor set in `[K, 2K)`. -/
def QaSet (K : ℕ) : Finset ℕ := (Finset.Ico K (2 * K)).filter Nat.Prime

/-- Second prime factor set in `[2K, 4K)`. -/
def QbSet (K : ℕ) : Finset ℕ := (Finset.Ico (2 * K) (4 * K)).filter Nat.Prime

/-- Removed prime set in `[L1Blk K, U1Blk K)`. -/
def Q1Set (K : ℕ) : Finset ℕ := (Finset.Ico (L1Blk K) (U1Blk K)).filter Nat.Prime

/-- Index type for a single balanced RH block. -/
abbrev BlkIdx (K : ℕ) : Type := ↥(QaSet K ×ˢ QbSet K) ⊕ ↥(Q1Set K)

/-- Element integer `m e`: `a * b` for added semiprimes, `p` for removed primes. -/
def mBlk (K : ℕ) : BlkIdx K → ℕ
  | Sum.inl ab => ab.1.1 * ab.1.2
  | Sum.inr p => p.1

/-- Element sign `sgn e`: `+1` for added semiprimes, `-1` for removed primes. -/
def sgnBlk (K : ℕ) : BlkIdx K → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- Target count `M = ⌊(k + 1) * N^(1/50) / log N⌋₊`. -/
def MBlk (K k : ℕ) : ℕ :=
  ⌊((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) / Real.log ((K ^ 2 : ℕ) : ℝ)⌋₊

/-- Base inclusion intensity `q00 = M / (2N)`. -/
def q00Blk (K k : ℕ) : ℝ := (MBlk K k : ℝ) / (2 * ((K ^ 2 : ℕ) : ℝ))

/-- Upper bound `q00UB = (k + 1) * N^(-49/50) / log N` on `q00Blk K k`. -/
def q00UB (K k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(49:ℝ)/50) / Real.log ((K ^ 2 : ℕ) : ℝ)

/-- Inclusion probability `q e` for each element of the block. -/
def qBlk (K k : ℕ) : BlkIdx K → ℝ
  | Sum.inl ab => q00Blk K k * Real.log (ab.1.1 : ℝ) * Real.log (ab.1.2 : ℝ)
  | Sum.inr p =>
      q00Blk K k * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) *
        ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
          Real.log (a : ℝ) * Real.log (b : ℝ) *
            boxcar4 (aBox K) (Real.log (p.1 : ℝ) - Real.log ((a * b : ℕ) : ℝ))

/-- Linear expectation of `∑_e sgn_e m_e^{-s}` over the block. -/
def E1Sum (K k : ℕ) (s : ℂ) : ℂ :=
  ∑ e : BlkIdx K, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)

private lemma ten_pow_four_le_exp_ten : (10 : ℝ) ^ 4 ≤ Real.exp 10 := by
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (10 : ℝ) ^ 4 ≤ (2.7 : ℝ) ^ 10 := by norm_num
    _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h27 10
    _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num

private lemma ten_pow_80_le_exp_20000 : (10 : ℝ) ^ 80 ≤ Real.exp 20000 := by
  calc (10 : ℝ) ^ 80 = ((10 : ℝ) ^ 4) ^ 20 := by rw [← pow_mul]
    _ ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by positivity) ten_pow_four_le_exp_ten 20
    _ = Real.exp 200 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)

lemma log_pow_le_rpow {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    (Real.log x) ^ k ≤ ((k : ℝ) / α) ^ k * x ^ α := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x = ((k : ℝ) / α) * Real.log (x ^ (α / (k : ℝ))) := by
    rw [Real.log_rpow hx0]; field_simp
  have h2 : Real.log (x ^ (α / (k : ℝ))) ≤ x ^ (α / (k : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (α / (k : ℝ)))]
  have h3 : Real.log x ≤ ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (Real.log x) ^ k ≤ (((k : ℝ) / α) * x ^ (α / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hx) h3 k
    _ = ((k : ℝ) / α) ^ k * (x ^ (α / (k : ℝ))) ^ k := mul_pow _ _ _
    _ = ((k : ℝ) / α) ^ k * x ^ α := by
        congr 1; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hx0.le]; congr 1; field_simp

structure ABoxProps (K : ℕ) : Prop where
  hK_ge : (10000 : ℝ) ≤ (K : ℝ)
  hK_pos : (0 : ℝ) < (K : ℝ)
  hK_80 : 10 ^ 80 ≤ K
  hK_10k : 10000 ≤ K
  hN_exp : Real.exp 40000 ≤ ((K ^ 2 : ℕ) : ℝ)
  hN_pos : (0 : ℝ) < ((K ^ 2 : ℕ) : ℝ)
  hN_ge1 : (1 : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ)
  hN_eq : ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) ^ 2
  hlogN : (40000 : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ)
  ha0 : 0 < aBox K
  ha_rpow : aBox K ≤ ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/8)
  ha_small : aBox K ≤ 1 / 10000
  hL1_ge_N : ((K ^ 2 : ℕ) : ℝ) ≤ (L1Blk K : ℝ)
  hL1_lt_U1 : (L1Blk K : ℝ) < (U1Blk K : ℝ)
  hU1_hi : (U1Blk K : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ)
  hU1_8L1 : (U1Blk K : ℝ) ≤ 8 * (L1Blk K : ℝ)
  hL1_exp : (L1Blk K : ℝ) * Real.exp (4 * aBox K) ≤ 2 * ((K ^ 2 : ℕ) : ℝ)
  hU1_exp : 8 * ((K ^ 2 : ℕ) : ℝ) ≤ (U1Blk K : ℝ) * Real.exp (-4 * aBox K)
  hL1_10k : 10000 ≤ L1Blk K
  hL1_lt_U1_nat : L1Blk K < U1Blk K

lemma aBox_bounds {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) : ABoxProps K := by
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hK
  have hK_80R : (10 : ℝ) ^ 80 ≤ (K : ℝ) := ten_pow_80_le_exp_20000.trans hK
  have hK_80 : 10 ^ 80 ≤ K := by exact_mod_cast hK_80R
  have hK_ge : (10000 : ℝ) ≤ (K : ℝ) := (by linarith [Real.add_one_le_exp (20000 : ℝ)] : (10000:ℝ) ≤ Real.exp 20000).trans hK
  have hK_10k : 10000 ≤ K := by exact_mod_cast hK_ge
  have hN_eq : N = (K : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
  have hN_exp : Real.exp 40000 ≤ N := by
    rw [hN_eq]
    calc Real.exp 40000 = (Real.exp 20000) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hK 2
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN_exp
  have hN_ge1 : 1 ≤ N := by linarith [hN_exp, Real.add_one_le_exp (40000 : ℝ)]
  have hlogN : 40000 ≤ Real.log N :=
    (show (40000 : ℝ) = Real.log (Real.exp 40000) from (Real.log_exp 40000).symm).trans_le
      (Real.log_le_log (Real.exp_pos _) hN_exp)
  have ha0 : 0 < aBox K := by unfold aBox; positivity
  have hlog5 : (Real.log N) ^ 5 ≤ N ^ ((1:ℝ)/8) := by
    have h1 := log_pow_le_rpow (x := N) hN_ge1 (k := 5) (by norm_num) (α := 1 / 16) (by norm_num)
    have hN16 : Real.exp 2500 ≤ N ^ ((1:ℝ)/16) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rwa [← Real.exp_mul, show (40000 : ℝ) * (1 / 16) = 2500 by norm_num] at this
    have hc : ((5 : ℝ) / (1 / 16)) ^ 5 ≤ N ^ ((1:ℝ)/16) := by
      have h10 : ((5 : ℝ) / (1 / 16)) ^ 5 ≤ (10 : ℝ) ^ 12 := by norm_num
      have hex : (10 : ℝ) ^ 12 ≤ Real.exp 30 := by
        calc (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 4) ^ 3 := by rw [← pow_mul]
          _ ≤ (Real.exp 10) ^ 3 := pow_le_pow_left₀ (by positivity) ten_pow_four_le_exp_ten 3
          _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
      exact h10.trans (hex.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hN16))
    calc (Real.log N) ^ 5 ≤ ((5 : ℝ) / (1 / 16)) ^ 5 * N ^ ((1:ℝ)/16) := h1
      _ ≤ N ^ ((1:ℝ)/16) * N ^ ((1:ℝ)/16) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = N ^ ((1:ℝ)/8) := by rw [← Real.rpow_add hN_pos]; norm_num
  have ha_rpow : aBox K ≤ N ^ (-(1:ℝ)/8) := by
    unfold aBox
    calc N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5 ≤ N ^ (-(1:ℝ)/4) * N ^ ((1:ℝ)/8) :=
          mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ = N ^ (-(1:ℝ)/8) := by rw [← Real.rpow_add hN_pos]; norm_num
  have ha_small : aBox K ≤ 1 / 10000 := by
    have h1 : Real.exp 5000 ≤ N ^ ((1:ℝ)/8) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.exp_mul, show (40000 : ℝ) * (1 / 8) = 5000 by norm_num] at this
    have h2 : (10000 : ℝ) ≤ Real.exp 5000 :=
      (show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num).trans_le
        (ten_pow_four_le_exp_ten.trans (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 5000)))
    have h3 : (10000 : ℝ) ≤ N ^ ((1:ℝ)/8) := h2.trans h1
    refine ha_rpow.trans ?_
    rw [show (-(1:ℝ)/8 : ℝ) = -((1:ℝ)/8) by ring, Real.rpow_neg hN_pos.le, one_div (10000 : ℝ)]
    exact inv_anti₀ (by norm_num) h3
  have hexp_pos : Real.exp (8 * aBox K) ≤ 1 + 16 * aBox K := by
    have h1 := Real.exp_bound (x := 8 * aBox K) (by rw [abs_of_pos (by linarith)]; linarith) (n := 1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))), abs_of_pos (by linarith)] at h1
    push_cast at h1; linarith
  have hexp_neg : 1 - 8 * aBox K ≤ Real.exp (-8 * aBox K) := by
    linarith [Real.add_one_le_exp (-8 * aBox K)]
  have hN_big : (100000 : ℝ) ≤ N := by
    have : (10 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hK_pow : (10 : ℝ) ^ 80 ≤ N := by
      rw [hN_eq]; calc (10 : ℝ) ^ 80 ≤ (10 : ℝ) ^ 80 * 1 := by ring_nf; rfl
        _ ≤ (K : ℝ) * (K : ℝ) := mul_le_mul hK_80R (by linarith) (by norm_num) hK_pos.le
        _ = (K : ℝ) ^ 2 := by ring
    exact (by norm_num : (100000 : ℝ) ≤ (10 : ℝ) ^ 5).trans (this.trans hK_pow)
  have hL1_lo : (3 / 2 : ℝ) * N ≤ (L1Blk K : ℝ) := by
    unfold L1Blk
    have hlt := Nat.lt_floor_add_one (2 * N * Real.exp (-8 * aBox K))
    change 2 * N * Real.exp (-8 * aBox K) < (⌊2 * N * Real.exp (-8 * aBox K)⌋₊ : ℝ) + 1 at hlt
    have hmul : 2 * N * (1 - 8 * aBox K) ≤ 2 * N * Real.exp (-8 * aBox K) :=
      mul_le_mul_of_nonneg_left hexp_neg (by linarith)
    have haN : 16 * N * aBox K ≤ 16 * N * (1 / 10000) :=
      mul_le_mul_of_nonneg_left ha_small (by linarith)
    linarith
  have hL1_ge_N : N ≤ (L1Blk K : ℝ) := by linarith
  have hU1_hi : (U1Blk K : ℝ) ≤ 9 * N := by
    unfold U1Blk
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 8 * N * Real.exp (8 * aBox K) by positivity)
    change (⌈8 * N * Real.exp (8 * aBox K)⌉₊ : ℝ) < 8 * N * Real.exp (8 * aBox K) + 1 at hlt
    have hmul : 8 * N * Real.exp (8 * aBox K) ≤ 8 * N * (1 + 16 * aBox K) :=
      mul_le_mul_of_nonneg_left hexp_pos (by linarith)
    have haN : 128 * N * aBox K ≤ 128 * N * (1 / 10000) :=
      mul_le_mul_of_nonneg_left ha_small (by linarith)
    linarith
  have hL1_lt_U1 : (L1Blk K : ℝ) < (U1Blk K : ℝ) := by
    have h1 : (L1Blk K : ℝ) ≤ 2 * N * Real.exp (-8 * aBox K) := Nat.floor_le (by positivity)
    have h2 : 8 * N * Real.exp (8 * aBox K) ≤ (U1Blk K : ℝ) := Nat.le_ceil _
    have h3 : Real.exp (-8 * aBox K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 : 1 ≤ Real.exp (8 * aBox K) := Real.one_le_exp (by linarith)
    have h1' : (L1Blk K : ℝ) ≤ 2 * N := h1.trans (by
      calc 2 * N * Real.exp (-8 * aBox K) ≤ 2 * N * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = 2 * N := mul_one _)
    have h2' : 8 * N ≤ (U1Blk K : ℝ) :=
      (calc 8 * N = 8 * N * 1 := (mul_one _).symm
        _ ≤ 8 * N * Real.exp (8 * aBox K) := mul_le_mul_of_nonneg_left h4 (by linarith)).trans h2
    linarith
  have hL1_exp : (L1Blk K : ℝ) * Real.exp (4 * aBox K) ≤ 2 * N := by
    have h1 : (L1Blk K : ℝ) ≤ 2 * N * Real.exp (-8 * aBox K) := Nat.floor_le (by positivity)
    calc (L1Blk K : ℝ) * Real.exp (4 * aBox K)
        ≤ 2 * N * Real.exp (-8 * aBox K) * Real.exp (4 * aBox K) := by gcongr
      _ = 2 * N * Real.exp (-4 * aBox K) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 2 * N * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
      _ = 2 * N := mul_one _
  have hU1_exp : 8 * N ≤ (U1Blk K : ℝ) * Real.exp (-4 * aBox K) := by
    have h1 : 8 * N * Real.exp (8 * aBox K) ≤ (U1Blk K : ℝ) := Nat.le_ceil _
    calc 8 * N = 8 * N * 1 := (mul_one _).symm
      _ ≤ 8 * N * Real.exp (4 * aBox K) := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by positivity)
      _ = (8 * N * Real.exp (8 * aBox K)) * Real.exp (-4 * aBox K) := by
          rw [mul_assoc (8 * N), ← Real.exp_add]; congr 2; ring
      _ ≤ (U1Blk K : ℝ) * Real.exp (-4 * aBox K) := by gcongr
  have hL1_10k : 10000 ≤ L1Blk K := by
    have : (10000 : ℝ) ≤ (L1Blk K : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hK_ge, hK_pos, hK_80, hK_10k, hN_exp, hN_pos, hN_ge1, hN_eq, hlogN, ha0, ha_rpow,
    ha_small, hL1_ge_N, hL1_lt_U1, hU1_hi, by linarith, hL1_exp, hU1_exp, hL1_10k,
    by exact_mod_cast hL1_lt_U1⟩

lemma blk_basic_bounds {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    (∀ e : BlkIdx K, ((K ^ 2 : ℕ) : ℝ) ≤ (mBlk K e : ℝ) ∧ (mBlk K e : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ)) ∧
    (∀ e : BlkIdx K, |sgnBlk K e| = 1) ∧
    Function.Injective (mBlk K) := by
  have hb := aBox_bounds hK
  refine ⟨?_, ?_, ?_⟩
  · intro e; cases e with
    | inl ab =>
      have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).1
      have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).1
      dsimp only [mBlk]; push_cast
      have h1 : (K : ℝ) ≤ ab.1.1 := by exact_mod_cast ha.1
      have h2 : (ab.1.1 : ℝ) ≤ 2 * K := by exact_mod_cast ha.2.le
      have h3 : 2 * (K : ℝ) ≤ ab.1.2 := by exact_mod_cast hb'.1
      have h4 : (ab.1.2 : ℝ) ≤ 4 * K := by exact_mod_cast hb'.2.le
      constructor <;> nlinarith
    | inr p =>
      have hp := Finset.mem_Ico.mp (Finset.mem_filter.mp p.2).1
      dsimp only [mBlk]
      exact ⟨hb.hL1_ge_N.trans (by exact_mod_cast hp.1),
        (show (p.1 : ℝ) ≤ U1Blk K by exact_mod_cast hp.2.le).trans hb.hU1_hi⟩
  · intro e; cases e <;> simp [sgnBlk]
  · intro e1 e2 heq
    cases e1 with
    | inl ab1 =>
      cases e2 with
      | inl ab2 =>
        dsimp only [mBlk] at heq
        have ha1 := Finset.mem_filter.mp (Finset.mem_product.mp ab1.2).1
        have ha2 := Finset.mem_filter.mp (Finset.mem_product.mp ab2.2).1
        have hb2 := Finset.mem_filter.mp (Finset.mem_product.mp ab2.2).2
        have hdvd : ab1.1.1 ∣ ab2.1.1 * ab2.1.2 := ⟨ab1.1.2, heq.symm⟩
        rcases ha1.2.dvd_mul.mp hdvd with hda | hdb
        · have heqa : ab1.1.1 = ab2.1.1 := (ha2.2.eq_one_or_self_of_dvd _ hda).resolve_left ha1.2.ne_one
          have heqb : ab1.1.2 = ab2.1.2 := Nat.eq_of_mul_eq_mul_left ha1.2.pos (by rw [heq, heqa])
          exact congrArg Sum.inl (Subtype.ext (Prod.ext heqa heqb))
        · have heqab : ab1.1.1 = ab2.1.2 := (hb2.2.eq_one_or_self_of_dvd _ hdb).resolve_left ha1.2.ne_one
          have hlt := (Finset.mem_Ico.mp ha1.1).2
          have hge := (Finset.mem_Ico.mp hb2.1).1
          omega
      | inr p =>
        dsimp only [mBlk] at heq
        have ha1 := Finset.mem_filter.mp (Finset.mem_product.mp ab1.2).1
        have hb1 := Finset.mem_filter.mp (Finset.mem_product.mp ab1.2).2
        have hp := (Finset.mem_filter.mp p.2).2
        exfalso
        rcases hp.eq_one_or_self_of_dvd ab1.1.1 ⟨ab1.1.2, heq.symm⟩ with h1 | h2
        · exact ha1.2.ne_one h1
        · exact hb1.2.ne_one (Nat.eq_of_mul_eq_mul_left ha1.2.pos (by rw [heq, h2, mul_one]))
    | inr p =>
      cases e2 with
      | inl ab2 =>
        dsimp only [mBlk] at heq
        have ha2 := Finset.mem_filter.mp (Finset.mem_product.mp ab2.2).1
        have hb2 := Finset.mem_filter.mp (Finset.mem_product.mp ab2.2).2
        have hp := (Finset.mem_filter.mp p.2).2
        exfalso
        rcases hp.eq_one_or_self_of_dvd ab2.1.1 ⟨ab2.1.2, heq⟩ with h1 | h2
        · exact ha2.2.ne_one h1
        · exact hb2.2.ne_one (Nat.eq_of_mul_eq_mul_left ha2.2.pos (by rw [← heq, h2, mul_one]))
      | inr p2 =>
        dsimp only [mBlk] at heq
        exact congrArg Sum.inr (Subtype.ext heq)

private lemma hN_inv4_le {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) ≤ (10 : ℝ) ^ (-(10 : ℤ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have h1 : Real.exp 10000 ≤ N ^ ((1:ℝ)/4) := by
    have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.exp_mul, show (40000 : ℝ) * (1/4) = 10000 by norm_num] at this
  have h2 : (10 : ℝ) ^ 10 ≤ Real.exp 10000 := by
    calc (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 12 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((10 : ℝ) ^ 4) ^ 3 := by rw [← pow_mul]
      _ ≤ (Real.exp 10) ^ 3 := pow_le_pow_left₀ (by positivity) ten_pow_four_le_exp_ten 3
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 10000 := Real.exp_le_exp.mpr (by norm_num)
  rw [show (-(1:ℝ)/4 : ℝ) = -((1:ℝ)/4) by ring, Real.rpow_neg hb.hN_pos.le,
    show (10 : ℝ) ^ (-(10 : ℤ)) = ((10 : ℝ) ^ (10 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast]
  exact inv_anti₀ (by positivity) (h2.trans h1)

lemma hsmall_L1_decay {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    ∀ u : ℝ, 2 * ((K ^ 2 : ℕ) : ℝ) ≤ u → u ≤ 8 * ((K ^ 2 : ℕ) : ℝ) →
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (aBox K)⁻¹) * u ^ (-(1:ℝ)/2) / aBox K +
        512 * (L1Blk K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L1Blk K : ℝ))) ^ 2 / (3 * aBox K) ≤
      3 * 10 ^ 7 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) := by
  intro u hu_lo hu_hi
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hb := aBox_bounds hK
  have h1_le_logN : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hlog_u : Real.log u ≤ 2 * Real.log N := by
    have : u ≤ N ^ 2 := by
      have hN8 : (8 : ℝ) ≤ N := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
      nlinarith [hb.hN_ge1]
    have := Real.log_le_log (by linarith [hb.hN_pos]) this
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog_inv : Real.log (2 + (aBox K)⁻¹) ≤ Real.log N := by
    have hinv : (aBox K)⁻¹ ≤ N ^ ((1:ℝ)/4) := by
      unfold aBox
      rw [mul_inv, show (N ^ (-(1:ℝ)/4))⁻¹ = N ^ ((1:ℝ)/4) by
        rw [show (-(1:ℝ)/4 : ℝ) = -((1:ℝ)/4) by ring, Real.rpow_neg hb.hN_pos.le, inv_inv]]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1_le_logN))
    have hN14 : N ^ ((1:ℝ)/4) ≤ N / 2 := by
      have hN34 : (2 : ℝ) ≤ N ^ ((3:ℝ)/4) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 3/4)
        rw [← Real.exp_mul] at this
        exact (by linarith [Real.add_one_le_exp (30000 : ℝ)] : (2:ℝ) ≤ Real.exp (40000 * (3/4))).trans this
      have : N = N ^ ((1:ℝ)/4) * N ^ ((3:ℝ)/4) := by
        have hp : N ^ ((1:ℝ)/4) * N ^ ((3:ℝ)/4) = N ^ ((1:ℝ)/4 + 3/4) := (Real.rpow_add hb.hN_pos _ _).symm
        rw [hp, show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one]
      nlinarith [Real.rpow_nonneg hb.hN_pos.le ((1:ℝ)/4)]
    have h4 : (4 : ℝ) ≤ N := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    exact Real.log_le_log (by linarith [inv_pos.mpr hb.ha0]) (by linarith)
  have hu_pow : u ^ (-(1:ℝ)/2) ≤ N ^ (-(1:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hb.hN_pos (by linarith) (by norm_num)
  have hL1_pow : (L1Blk K : ℝ) ^ (-(1:ℝ)/2) ≤ N ^ (-(1:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hb.hN_pos hb.hL1_ge_N (by norm_num)
  have hlog_8L1 : Real.log (8 * (L1Blk K : ℝ)) ≤ 2 * Real.log N := by
    have : 8 * (L1Blk K : ℝ) ≤ N ^ 2 := by
      nlinarith [hb.hU1_hi, hb.hL1_lt_U1, hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have := Real.log_le_log (by linarith [hb.hL1_ge_N, hb.hN_pos]) this
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hrat : N ^ (-(1:ℝ)/2) / aBox K = N ^ (-(1:ℝ)/4) / (Real.log N) ^ 5 := by
    have ha_eq : aBox K = N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5 := rfl
    rw [ha_eq]
    have hpow : N ^ (-(1:ℝ)/2) / N ^ (-(1:ℝ)/4) = N ^ (-(1:ℝ)/4) := by
      have h := (Real.rpow_sub hb.hN_pos (-(1:ℝ)/2) (-(1:ℝ)/4)).symm
      rw [h]; congr 1; norm_num
    rw [div_mul_eq_div_div, hpow]
  have ha0 := hb.ha0
  have ht1 : (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (aBox K)⁻¹) * u ^ (-(1:ℝ)/2) / aBox K ≤
      28 * 10 ^ 6 * N ^ (-(1:ℝ)/4) := by
    calc _ ≤ (7 * 10 ^ 6 : ℝ) * (2 * Real.log N) ^ 2 * Real.log N * (N ^ (-(1:ℝ)/2) / aBox K) := by
          have : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hb.hN_ge1])
          have : 0 ≤ Real.log (2 + (aBox K)⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr ha0])
          have : 0 ≤ u ^ (-(1:ℝ)/2) := Real.rpow_nonneg (by linarith [hb.hN_pos]) _
          rw [mul_div_assoc]; gcongr
      _ = 28 * 10 ^ 6 * (N ^ (-(1:ℝ)/4) / (Real.log N) ^ 2) := by
          rw [hrat]; have hlp : Real.log N ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 28 * 10 ^ 6 * N ^ (-(1:ℝ)/4) := by
          gcongr; exact div_le_self (by positivity) (one_le_pow₀ h1_le_logN)
  have ht2 : 512 * (L1Blk K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L1Blk K : ℝ))) ^ 2 / (3 * aBox K) ≤
      1000 * N ^ (-(1:ℝ)/4) := by
    calc _ ≤ 512 / 3 * (2 * Real.log N) ^ 2 * (N ^ (-(1:ℝ)/2) / aBox K) := by
          have : 0 ≤ Real.log (8 * (L1Blk K : ℝ)) := Real.log_nonneg (by linarith [hb.hL1_ge_N, hb.hN_ge1])
          have heq : 512 * (L1Blk K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L1Blk K : ℝ))) ^ 2 / (3 * aBox K) =
              512 / 3 * (Real.log (8 * (L1Blk K : ℝ))) ^ 2 * ((L1Blk K : ℝ) ^ (-(1:ℝ)/2) / aBox K) := by ring
          rw [heq]; gcongr
      _ = (2048 / 3) * (N ^ (-(1:ℝ)/4) / (Real.log N) ^ 3) := by
          rw [hrat]; have hlp : Real.log N ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 1000 * N ^ (-(1:ℝ)/4) := by
          have h1 : N ^ (-(1:ℝ)/4) / (Real.log N) ^ 3 ≤ N ^ (-(1:ℝ)/4) :=
            div_le_self (by positivity) (one_le_pow₀ h1_le_logN)
          have h2 : 0 ≤ N ^ (-(1:ℝ)/4) := by positivity
          linarith
  have hnn : 0 ≤ N ^ (-(1:ℝ)/4) := by positivity
  linarith

lemma hsmall_L1 {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    ∀ u : ℝ, 2 * ((K ^ 2 : ℕ) : ℝ) ≤ u → u ≤ 8 * ((K ^ 2 : ℕ) : ℝ) →
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (aBox K)⁻¹) * u ^ (-(1:ℝ)/2) / aBox K +
        512 * (L1Blk K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L1Blk K : ℝ))) ^ 2 / (3 * aBox K) ≤ 1 / 20 := by
  intro u hu_lo hu_hi
  calc _ ≤ 3 * 10 ^ 7 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) := hsmall_L1_decay hK u hu_lo hu_hi
    _ ≤ 3 * 10 ^ 7 * (10 : ℝ) ^ (-(10 : ℤ)) := mul_le_mul_of_nonneg_left (hN_inv4_le hK) (by norm_num)
    _ ≤ 1 / 20 := by norm_num

private lemma hsmall_Kb {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    ∀ u : ℝ, 2 * (K : ℝ) * Real.exp (-4 * aBox K) ≤ u → u ≤ 4 * (K : ℝ) * Real.exp (4 * aBox K) →
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (2 * aBox K)⁻¹) * u ^ (-(1:ℝ)/2) / (2 * aBox K) +
        512 * (K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (K : ℝ))) ^ 2 / (3 * (2 * aBox K)) ≤ 1 / 20 := by
  intro u hu_lo hu_hi
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hb := aBox_bounds hK
  have h1_le_logN : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hK_inv : (K : ℝ) ^ (-(1:ℝ)/2) = N ^ (-(1:ℝ)/4) := by
    change (K : ℝ) ^ (-(1:ℝ)/2) = ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4)
    rw [hb.hN_eq, ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hb.hK_pos.le]; norm_num
  have hu_ge_K : (K : ℝ) ≤ u := by
    have : 1 / 2 ≤ Real.exp (-4 * aBox K) := by linarith [Real.add_one_le_exp (-4 * aBox K), hb.ha_small]
    nlinarith [hb.hK_pos]
  have hu_le_8K : u ≤ 8 * (K : ℝ) := by
    have he : Real.exp (4 * aBox K) ≤ 2 := by
      have h1 := Real.exp_bound (x := 4 * aBox K) (by rw [abs_of_pos (by linarith [hb.ha0])]; linarith [hb.ha_small]) (n := 1) (by norm_num)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith [hb.ha0]))),
        abs_of_pos (by linarith [hb.ha0])] at h1
      push_cast at h1; linarith [hb.ha_small]
    nlinarith [hb.hK_pos]
  have hlog_8K : Real.log (8 * (K : ℝ)) ≤ Real.log N :=
    Real.log_le_log (by linarith [hb.hK_pos]) (by
      change 8 * (K : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]; nlinarith [hb.hK_ge])
  have hlog_u : Real.log u ≤ Real.log N :=
    (Real.log_le_log (by linarith [hb.hK_pos]) hu_le_8K).trans hlog_8K
  have hlog_inv : Real.log (2 + (2 * aBox K)⁻¹) ≤ Real.log N := by
    have hinv : (2 * aBox K)⁻¹ ≤ N ^ ((1:ℝ)/4) := by
      unfold aBox
      have h1 : 1 ≤ 2 * (Real.log N) ^ 5 := by linarith [one_le_pow₀ h1_le_logN (n := 5)]
      rw [show 2 * (N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5) = N ^ (-(1:ℝ)/4) * (2 * (Real.log N) ^ 5) by ring,
        mul_inv, show (N ^ (-(1:ℝ)/4))⁻¹ = N ^ ((1:ℝ)/4) by
          rw [show (-(1:ℝ)/4 : ℝ) = -((1:ℝ)/4) by ring, Real.rpow_neg hb.hN_pos.le, inv_inv]]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1)
    have hN14 : N ^ ((1:ℝ)/4) ≤ N / 2 := by
      have hN34 : (2 : ℝ) ≤ N ^ ((3:ℝ)/4) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 3/4)
        rw [← Real.exp_mul] at this
        exact (by linarith [Real.add_one_le_exp (30000 : ℝ)] : (2:ℝ) ≤ Real.exp (40000 * (3/4))).trans this
      have : N = N ^ ((1:ℝ)/4) * N ^ ((3:ℝ)/4) := by
        have hp : N ^ ((1:ℝ)/4) * N ^ ((3:ℝ)/4) = N ^ ((1:ℝ)/4 + 3/4) := (Real.rpow_add hb.hN_pos _ _).symm
        rw [hp, show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one]
      nlinarith [Real.rpow_nonneg hb.hN_pos.le ((1:ℝ)/4)]
    have h4 : (4 : ℝ) ≤ N := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have ha0 := hb.ha0
    exact Real.log_le_log (by linarith [inv_pos.mpr (show 0 < 2 * aBox K by linarith)]) (by linarith)
  have hu_pow : u ^ (-(1:ℝ)/2) ≤ N ^ (-(1:ℝ)/4) :=
    (Real.rpow_le_rpow_of_nonpos hb.hK_pos hu_ge_K (by norm_num)).trans_eq hK_inv
  have hrat : N ^ (-(1:ℝ)/4) / (2 * aBox K) = 1 / (2 * (Real.log N) ^ 5) := by
    have ha_eq : aBox K = N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5 := rfl
    rw [ha_eq]
    have hpos : N ^ (-(1:ℝ)/4) ≠ 0 := (Real.rpow_pos_of_pos hb.hN_pos _).ne'
    have hlp : Real.log N ≠ 0 := by linarith
    field_simp; exact div_self (Real.rpow_pos_of_pos hb.hN_pos _).ne'
  have ha0 := hb.ha0
  have ht1 : (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (2 * aBox K)⁻¹) * u ^ (-(1:ℝ)/2) / (2 * aBox K) ≤
      1 / 40 := by
    calc _ ≤ (7 * 10 ^ 6 : ℝ) * (Real.log N) ^ 2 * Real.log N * (N ^ (-(1:ℝ)/4) / (2 * aBox K)) := by
          have : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hb.hK_ge])
          have : 0 ≤ Real.log (2 + (2 * aBox K)⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr (show 0 < 2 * aBox K by linarith)])
          have : 0 ≤ u ^ (-(1:ℝ)/2) := Real.rpow_nonneg (by linarith [hb.hK_pos]) _
          rw [mul_div_assoc]; gcongr
      _ = (7 * 10 ^ 6 / 2 : ℝ) / (Real.log N) ^ 2 := by
          rw [hrat]; have hlp : Real.log N ≠ 0 := by linarith
          field_simp
      _ ≤ (7 * 10 ^ 6 / 2 : ℝ) / 40000 ^ 2 := by gcongr; exact hb.hlogN
      _ ≤ 1 / 40 := by norm_num
  have ht2 : 512 * (K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (K : ℝ))) ^ 2 / (3 * (2 * aBox K)) ≤
      1 / 40 := by
    have heq : 512 * (K : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (K : ℝ))) ^ 2 / (3 * (2 * aBox K)) =
        512 / 3 * (Real.log (8 * (K : ℝ))) ^ 2 * (N ^ (-(1:ℝ)/4) / (2 * aBox K)) := by
      rw [hK_inv]; ring
    calc _ ≤ 512 / 3 * (Real.log N) ^ 2 * (N ^ (-(1:ℝ)/4) / (2 * aBox K)) := by
          rw [heq]; have : 0 ≤ Real.log (8 * (K : ℝ)) := Real.log_nonneg (by linarith [hb.hK_ge]); gcongr
      _ = (256 / 3 : ℝ) / (Real.log N) ^ 3 := by
          rw [hrat]; have hlp : Real.log N ≠ 0 := by linarith
          field_simp; ring
      _ ≤ (256 / 3 : ℝ) / 40000 ^ 3 := by gcongr; exact hb.hlogN
      _ ≤ 1 / 40 := by norm_num
  linarith

/-- Uniform pointwise bound on `∑_{a ∈ Qa, b ∈ Qb} log a log b boxcar4 aBox (log m - log(ab)) ≤ 15 m`. -/
lemma inner_boxcar4_sum_le (hRH : RiemannHypothesis) {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ))
    (m : ℕ) :
    ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
      Real.log (a : ℝ) * Real.log (b : ℝ) *
        boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ)) ≤ 15 * (m : ℝ) := by
  have hb := aBox_bounds hK
  have hexp12 : Real.exp (12 * aBox K) ≤ 2 := by
    have h1 := Real.exp_bound (x := 12 * aBox K) (by rw [abs_of_pos (by linarith [hb.ha0])]; linarith [hb.ha_small]) (n := 1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith [hb.ha0]))),
      abs_of_pos (by linarith [hb.ha0])] at h1
    push_cast at h1; linarith [hb.ha_small]
  have hexp4 : Real.exp (4 * aBox K) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [hb.ha0])).trans hexp12
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
        Real.log (a : ℝ) * Real.log (b : ℝ) *
          boxcar4 (aBox K) (Real.log (0 : ℝ) - Real.log ((a * b : ℕ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb' => ?_
      have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
      have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Finset.mem_filter.mp ha).2.pos (Finset.mem_filter.mp hb').2.pos
      have hlog_ge : 4 * aBox K ≤ Real.log ((a * b : ℕ) : ℝ) := by
        have h1 : (2 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by push_cast; nlinarith [hb.hK_ge, show (K:ℝ) ≤ a by exact_mod_cast haI.1, show 2*(K:ℝ) ≤ b by exact_mod_cast hbI.1]
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
        exact (by linarith [hb.ha_small] : 4 * aBox K ≤ 1 / 2).trans (hl2.trans (Real.log_le_log (by norm_num) h1))
      rw [Real.log_zero, zero_sub, boxcar4_eq_zero_of_le hb.ha0 (by linarith), mul_zero]
    rw [Nat.cast_zero, h0]; norm_num
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
  have hinner : ∀ a ∈ QaSet K,
      ∑ b ∈ QbSet K, Real.log (b : ℝ) * boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ)) ≤
        19 * ((m : ℝ) / (a : ℝ)) := fun a ha => by
    have ha_pr := (Finset.mem_filter.mp ha).2
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha_pr.pos
    set u : ℝ := (m : ℝ) / (a : ℝ)
    have hu_pos : 0 < u := div_pos hm_pos ha_pos
    by_cases hrange : 2 * (K : ℝ) * Real.exp (-4 * aBox K) ≤ u ∧ u ≤ 4 * (K : ℝ) * Real.exp (4 * aBox K)
    · have hsub : QbSet K ⊆ (Finset.Ico K (8 * K)).filter Nat.Prime := fun b hb' => by
        have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (Finset.mem_filter.mp hb').2⟩
      have hterm : ∀ b ∈ QbSet K,
          Real.log (b : ℝ) * boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ)) ≤
          (2 * u / (3 * aBox K)) *
            (if |Real.log (b : ℝ) - Real.log u| ≤ 4 * aBox K then Real.log (b : ℝ) / (b : ℝ) else 0) := fun b hb' => by
        have hb_pr := (Finset.mem_filter.mp hb').2
        have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb_pr.pos
        have hlog_eq : Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ) = -(Real.log (b : ℝ) - Real.log u) := by
          rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', Real.log_div hm_pos.ne' ha_pos.ne']; ring
        rw [hlog_eq, boxcar4_even]
        by_cases hclose : |Real.log (b : ℝ) - Real.log u| ≤ 4 * aBox K
        · rw [ite_eq_left hclose]
          have hb_le : (b : ℝ) ≤ 2 * u := by
            have h2 := Real.exp_le_exp.mpr (abs_le.mp hclose).2
            rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log hu_pos, div_le_iff₀ hu_pos] at h2
            nlinarith
          have hbc := boxcar4_le_inv_three_mul (a := aBox K) (w := Real.log (b : ℝ) - Real.log u) hb.ha0
          have hlb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb_pr.one_lt.le)
          calc Real.log (b : ℝ) * boxcar4 (aBox K) (Real.log (b : ℝ) - Real.log u)
              ≤ Real.log (b : ℝ) * (1 / (3 * aBox K)) := mul_le_mul_of_nonneg_left hbc hlb
            _ = ((b : ℝ) / (3 * aBox K)) * (Real.log (b : ℝ) / (b : ℝ)) := by field_simp
            _ ≤ (2 * u / (3 * aBox K)) * (Real.log (b : ℝ) / (b : ℝ)) := by
                have := hb.ha0; gcongr
        · rw [ite_eq_right hclose, mul_zero]; push Not at hclose
          rcases lt_abs.mp hclose with h | h
          · rw [boxcar4_eq_zero_of_ge hb.ha0 h.le, mul_zero]
          · rw [boxcar4_eq_zero_of_le hb.ha0 (by linarith), mul_zero]
      have hK_exp_lo : (K : ℝ) * Real.exp (2 * (4 * aBox K)) ≤ u :=
        calc (K : ℝ) * Real.exp (2 * (4 * aBox K))
            = (K : ℝ) * Real.exp (12 * aBox K) * Real.exp (-4 * aBox K) := by
              rw [mul_assoc (K : ℝ), ← Real.exp_add]; congr 2; ring
          _ ≤ 2 * (K : ℝ) * Real.exp (-4 * aBox K) := by
              have h2 : (K : ℝ) * Real.exp (12 * aBox K) ≤ 2 * (K : ℝ) := by
                have := mul_le_mul_of_nonneg_left hexp12 hb.hK_pos.le; linarith
              exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ ≤ u := hrange.1
      have hK_exp_hi : u ≤ ((8 * K : ℕ) : ℝ) * Real.exp (-2 * (4 * aBox K)) := by
        push_cast
        calc u ≤ 4 * (K : ℝ) * Real.exp (4 * aBox K) := hrange.2
          _ = 4 * (K : ℝ) * Real.exp (12 * aBox K) * Real.exp (-2 * (4 * aBox K)) := by
              rw [mul_assoc (4 * (K : ℝ)), ← Real.exp_add]; congr 2; ring
          _ ≤ 8 * (K : ℝ) * Real.exp (-2 * (4 * aBox K)) := by
              have h4 : 4 * (K : ℝ) * Real.exp (12 * aBox K) ≤ 4 * (K : ℝ) * 2 :=
                mul_le_mul_of_nonneg_left hexp12 (by linarith [hb.hK_pos])
              exact (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq (by ring)
      have hsip := short_interval_prime_bound hRH (L := K) (U := 8 * K) (σ0 := 4 * aBox K) (u := u)
        hb.hK_10k (by have := hb.hK_10k; omega) (by push_cast; linarith) (by linarith [hb.ha0]) (by linarith [hb.ha_small])
        hK_exp_lo hK_exp_hi
        (by simpa [show 4 * aBox K / 2 = 2 * aBox K by ring] using hsmall_Kb hK u hrange.1 hrange.2)
      calc ∑ b ∈ QbSet K, Real.log (b : ℝ) * boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ))
          ≤ ∑ b ∈ QbSet K, (2 * u / (3 * aBox K)) *
              (if |Real.log (b : ℝ) - Real.log u| ≤ 4 * aBox K then Real.log (b : ℝ) / (b : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = (2 * u / (3 * aBox K)) * ∑ b ∈ QbSet K,
              (if |Real.log (b : ℝ) - Real.log u| ≤ 4 * aBox K then Real.log (b : ℝ) / (b : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * u / (3 * aBox K)) * ∑ b ∈ (Finset.Ico K (8 * K)).filter Nat.Prime,
              (if |Real.log (b : ℝ) - Real.log u| ≤ 4 * aBox K then Real.log (b : ℝ) / (b : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb' _ => by
              split_ifs
              · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le)) (Nat.cast_nonneg b)
              · exact le_rfl) (div_nonneg (mul_nonneg (by norm_num) hu_pos.le) (mul_nonneg (by norm_num) hb.ha0.le))
        _ ≤ (2 * u / (3 * aBox K)) * (7 * (4 * aBox K)) :=
            mul_le_mul_of_nonneg_left hsip (div_nonneg (mul_nonneg (by norm_num) hu_pos.le) (mul_nonneg (by norm_num) hb.ha0.le))
        _ = (56 / 3 : ℝ) * u := by have : aBox K ≠ 0 := hb.ha0.ne'; field_simp; ring
        _ ≤ 19 * u := by linarith
    · have hzero : ∑ b ∈ QbSet K, Real.log (b : ℝ) *
          boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun b hb' => ?_
        have hb_I := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
        have hb_pos : (0 : ℝ) < b := by exact_mod_cast (Finset.mem_filter.mp hb').2.pos
        have hb_lo : 2 * (K : ℝ) ≤ b := by exact_mod_cast hb_I.1
        have hb_hi : (b : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast hb_I.2.le
        have hlog_eq : Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ) = Real.log u - Real.log (b : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', Real.log_div hm_pos.ne' ha_pos.ne']; ring
        rw [hlog_eq]
        rw [not_and_or] at hrange
        rcases hrange with h1 | h2
        · push Not at h1
          have hbc0 : boxcar4 (aBox K) (Real.log u - Real.log (b : ℝ)) = 0 :=
            boxcar4_eq_zero_of_le hb.ha0 (by
              have hl1 := Real.log_le_log hu_pos h1.le
              rw [Real.log_mul (by linarith [hb.hK_pos]) (Real.exp_pos _).ne', Real.log_exp] at hl1
              linarith [Real.log_le_log (by linarith [hb.hK_pos] : (0:ℝ) < 2 * K) hb_lo])
          rw [hbc0, mul_zero]
        · push Not at h2
          have hbc0 : boxcar4 (aBox K) (Real.log u - Real.log (b : ℝ)) = 0 :=
            boxcar4_eq_zero_of_ge hb.ha0 (by
              have hl1 := Real.log_le_log (mul_pos (mul_pos (by norm_num) hb.hK_pos) (Real.exp_pos _)) h2.le
              rw [Real.log_mul (by linarith [hb.hK_pos]) (Real.exp_pos _).ne', Real.log_exp] at hl1
              linarith [Real.log_le_log hb_pos hb_hi])
          rw [hbc0, mul_zero]
      rw [hzero]; positivity
  have hp1 := primeSum_one_approx hRH hb.hK_80
  have hSa_one : ∑ a ∈ QaSet K, Real.log (a : ℝ) / (a : ℝ) ≤ 3 / 4 := by
    have heq : (primeSum K (2 * K) 1).re = ∑ a ∈ QaSet K, Real.log (a : ℝ) / (a : ℝ) := by
      unfold primeSum QaSet; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.cpow_neg_one, ← div_eq_mul_inv, show ((Real.log (a : ℝ) : ℝ) : ℂ) / (a : ℂ) =
        ((Real.log (a : ℝ) / (a : ℝ) : ℝ) : ℂ) by rw [Complex.ofReal_div, Complex.ofReal_natCast],
        Complex.ofReal_re]
    rw [heq] at hp1
    have hlog2 : Real.log 2 ≤ 7 / 10 := by
      have he : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 7 :=
        (by norm_num : (2 : ℝ) ^ 10 ≤ (2.7 : ℝ) ^ 7).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7)
      rw [← Real.exp_nat_mul] at he
      have hl := Real.log_le_log (by positivity) he
      rw [Real.log_pow, Real.log_exp] at hl; push_cast at hl; linarith
    linarith [(abs_le.mp hp1).2]
  calc ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
        Real.log (a : ℝ) * Real.log (b : ℝ) *
          boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ))
      = ∑ a ∈ QaSet K, Real.log (a : ℝ) * ∑ b ∈ QbSet K,
          Real.log (b : ℝ) * boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ∑ a ∈ QaSet K, Real.log (a : ℝ) * (19 * ((m : ℝ) / (a : ℝ))) :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hinner a ha)
          (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le))
    _ = 19 * (m : ℝ) * ∑ a ∈ QaSet K, Real.log (a : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 19 * (m : ℝ) * (3 / 4) := mul_le_mul_of_nonneg_left hSa_one (by positivity)
    _ ≤ 15 * (m : ℝ) := by linarith

structure QBlkProps (K k : ℕ) : Prop where
  hq01 : ∀ e : BlkIdx K, 0 ≤ qBlk K k e ∧ qBlk K k e ≤ 1
  hq0_lo : (4 / 5 : ℝ) * (MBlk K k : ℝ) ≤ ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab)
  hq0_hi : ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) ≤ (13 / 10 : ℝ) * (MBlk K k : ℝ)
  hq1_lo : (7 / 10 : ℝ) * (MBlk K k : ℝ) ≤ ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p)
  hq1_hi : ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ (3 / 2 : ℝ) * (MBlk K k : ℝ)
  hq0_pt : ∀ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) ≤ q00Blk K k * (Real.log (9 * ((K ^ 2 : ℕ) : ℝ))) ^ 2
  hq1_pt : ∀ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ 15 * q00Blk K k * Real.log (9 * ((K ^ 2 : ℕ) : ℝ))
  hsum_all : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * (MBlk K k : ℝ)
  hq00_le : q00Blk K k ≤ q00UB K k
  hM_le : (MBlk K k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) / Real.log ((K ^ 2 : ℕ) : ℝ)
  hM_lo : ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) / (2 * Real.log ((K ^ 2 : ℕ) : ℝ)) ≤ (MBlk K k : ℝ)

set_option maxHeartbeats 600000 in
lemma q_bounds (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    QBlkProps K k := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set M : ℝ := (MBlk K k : ℝ)
  have hlogN_pos : 0 < Real.log N := by linarith [hb.hlogN]
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hM_le : M ≤ ((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N := Nat.floor_le (by positivity)
  have hlogN_le : Real.log N ≤ N ^ ((1:ℝ)/100) := by
    have h1 := log_pow_le_rpow (x := N) hb.hN_ge1 (k := 1) (by norm_num) (α := 1 / 200) (by norm_num)
    simp only [pow_one, Nat.cast_one] at h1
    have hN200 : (200 : ℝ) ≤ N ^ ((1:ℝ)/200) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.exp_mul] at h
      exact (by linarith [Real.add_one_le_exp (200 : ℝ)] : (200 : ℝ) ≤ Real.exp (40000 * (1 / 200))).trans h
    calc Real.log N ≤ 200 * N ^ ((1:ℝ)/200) := by linarith
      _ ≤ N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200) := mul_le_mul_of_nonneg_right hN200 (by positivity)
      _ = N ^ ((1:ℝ)/100) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; norm_num
  have hM_lo : ((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / (2 * Real.log N) ≤ M := by
    have hratio : 2 ≤ ((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N := by
      rw [le_div_iff₀ hlogN_pos]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hN100 : (2 : ℝ) ≤ N ^ ((1:ℝ)/100) := by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rw [← Real.exp_mul] at h
        exact (by linarith [Real.add_one_le_exp (400 : ℝ)] : (2 : ℝ) ≤ Real.exp (40000 * (1 / 100))).trans h
      have hsplit : N ^ ((1:ℝ)/50) = N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) := by
        rw [← Real.rpow_add hb.hN_pos]; congr 1; norm_num
      rw [hsplit]
      calc 2 * Real.log N ≤ N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) :=
            mul_le_mul hN100 hlogN_le hlogN_pos.le (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * (N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100)) :=
            le_mul_of_one_le_left (by positivity) hk1
    have hfl := Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N)
    change ((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N < M + 1 at hfl
    have hhalf : ((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / (2 * Real.log N) =
        (((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N) / 2 := by ring
    linarith
  have hq00_nn : 0 ≤ q00Blk K k := by unfold q00Blk; positivity
  have hq00_le : q00Blk K k ≤ q00UB K k := by
    unfold q00Blk q00UB
    calc M / (2 * N) ≤ (((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N) / N :=
          div_le_div₀ (by positivity) hM_le hb.hN_pos (by linarith [hb.hN_pos])
      _ = ((k + 1 : ℕ) : ℝ) * (N ^ ((1:ℝ)/50) / N) / Real.log N := by ring
      _ = ((k + 1 : ℕ) : ℝ) * N ^ (-(49:ℝ)/50) / Real.log N := by
          congr 2; rw [show (-(49:ℝ)/50 : ℝ) = (1:ℝ)/50 - 1 by norm_num, Real.rpow_sub hb.hN_pos, Real.rpow_one]
  have hq00_rpow : q00UB K k ≤ N ^ (-(49:ℝ)/50) := by
    unfold q00UB
    rw [show ((k + 1 : ℕ) : ℝ) * N ^ (-(49:ℝ)/50) / Real.log N =
      (((k + 1 : ℕ) : ℝ) / Real.log N) * N ^ (-(49:ℝ)/50) by ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hlogN_pos).mpr hkK)
  have hlog9_nn : 0 ≤ Real.log (9 * N) := Real.log_nonneg (by linarith [hb.hN_ge1])
  have hq0_pt : ∀ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) ≤ q00Blk K k * (Real.log (9 * N)) ^ 2 := fun ab => by
    have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).1
    have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).1
    have h1 : Real.log (ab.1.1 : ℝ) ≤ Real.log (9 * N) :=
      Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).2.pos)
        (by change (ab.1.1 : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]; nlinarith [hb.hK_ge, show (ab.1.1 : ℝ) ≤ 2 * K by exact_mod_cast ha.2.le])
    have h2 : Real.log (ab.1.2 : ℝ) ≤ Real.log (9 * N) :=
      Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).2.pos)
        (by change (ab.1.2 : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]; nlinarith [hb.hK_ge, show (ab.1.2 : ℝ) ≤ 4 * K by exact_mod_cast hb'.2.le])
    have h1n : 0 ≤ Real.log (ab.1.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).2.one_lt.le)
    have h2n : 0 ≤ Real.log (ab.1.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).2.one_lt.le)
    dsimp only [qBlk]; rw [mul_assoc, sq]; gcongr
  have hq1_pt : ∀ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ 15 * q00Blk K k * Real.log (9 * N) := fun p => by
    have hp := Finset.mem_Ico.mp (Finset.mem_filter.mp p.2).1
    have hp_pr := (Finset.mem_filter.mp p.2).2
    have hp_pos : (0 : ℝ) < p.1 := by exact_mod_cast hp_pr.pos
    have hlp_le : Real.log (p.1 : ℝ) ≤ Real.log (9 * N) :=
      Real.log_le_log hp_pos ((show (p.1 : ℝ) ≤ U1Blk K by exact_mod_cast hp.2.le).trans hb.hU1_hi)
    have hlp_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hin := inner_boxcar4_sum_le hRH hK p.1
    dsimp only [qBlk]
    calc q00Blk K k * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) * _
        ≤ q00Blk K k * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) * (15 * (p.1 : ℝ)) := by gcongr
      _ = 15 * q00Blk K k * Real.log (p.1 : ℝ) := by field_simp
      _ ≤ 15 * q00Blk K k * Real.log (9 * N) := by gcongr
  have hlog9N_sq : (Real.log (9 * N)) ^ 2 ≤ N ^ ((1:ℝ)/4) := by
    have h1 := log_pow_le_rpow (x := 9 * N) (by linarith [hb.hN_ge1]) (k := 2) (by norm_num) (α := 1 / 8) (by norm_num)
    have h9 : (9 : ℝ) ^ ((1:ℝ)/8) ≤ 2 := by
      have hr := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 9) (by norm_num : (9:ℝ) ≤ (2:ℝ)^(8:ℕ)) (by norm_num : (0:ℝ) ≤ 1/8)
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
    have hbig : 2 * ((2 : ℝ) / (1 / 8)) ^ 2 ≤ N ^ ((1:ℝ)/8) := by
      have hN8 := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/8)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1/8) = 5000 by norm_num] at hN8
      exact (by linarith [Real.add_one_le_exp (5000 : ℝ)] : 2 * ((2 : ℝ) / (1 / 8)) ^ 2 ≤ Real.exp 5000).trans hN8
    rw [Real.mul_rpow (by norm_num) hb.hN_pos.le] at h1
    have hlog9_bound : (Real.log (9 * N)) ^ 2 ≤ ((2 : ℝ) / (1 / 8)) ^ 2 * (2 * N ^ ((1:ℝ)/8)) :=
      h1.trans (by
        rw [Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (by positivity)) (by positivity))
    calc (Real.log (9 * N)) ^ 2 ≤ ((2 : ℝ) / (1 / 8)) ^ 2 * (2 * N ^ ((1:ℝ)/8)) := hlog9_bound
      _ = (2 * ((2 : ℝ) / (1 / 8)) ^ 2) * N ^ ((1:ℝ)/8) := by ring
      _ ≤ N ^ ((1:ℝ)/8) * N ^ ((1:ℝ)/8) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = N ^ ((1:ℝ)/4) := by
          have hp : N ^ ((1:ℝ)/8) * N ^ ((1:ℝ)/8) = N ^ ((1:ℝ)/8 + 1/8) := (Real.rpow_add hb.hN_pos _ _).symm
          rw [hp]; norm_num
  have hq01 : ∀ e : BlkIdx K, 0 ≤ qBlk K k e ∧ qBlk K k e ≤ 1 := fun e => by
    have hlog9_ge1 : 1 ≤ Real.log (9 * N) := by linarith [hb.hlogN, Real.log_le_log hb.hN_pos (by linarith [hb.hN_pos] : N ≤ 9 * N)]
    have hN_pow_le1 : N ^ (-(49:ℝ)/50) * N ^ ((1:ℝ)/4) ≤ 1 / 15 := by
      rw [← Real.rpow_add hb.hN_pos]
      refine (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num : -(49:ℝ)/50 + 1/4 ≤ -(1:ℝ)/4)).trans ?_
      rw [show (-(1:ℝ)/4 : ℝ) = -((1:ℝ)/4) by ring, Real.rpow_neg hb.hN_pos.le, one_div (15 : ℝ)]
      exact inv_anti₀ (by norm_num) (by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/4)
        rw [← Real.exp_mul] at h
        exact (by linarith [Real.add_one_le_exp (10000 : ℝ)] : (15:ℝ) ≤ Real.exp (40000 * (1/4))).trans h)
    cases e with
    | inl ab =>
      refine ⟨?_, (hq0_pt ab).trans ?_⟩
      · dsimp only [qBlk]
        exact mul_nonneg (mul_nonneg hq00_nn (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).2.one_lt.le)))
          (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).2.one_lt.le))
      · calc q00Blk K k * (Real.log (9 * N)) ^ 2 ≤ N ^ (-(49:ℝ)/50) * N ^ ((1:ℝ)/4) :=
              mul_le_mul (hq00_le.trans hq00_rpow) hlog9N_sq (by positivity) (by positivity)
          _ ≤ 1 := by linarith
    | inr p =>
      refine ⟨?_, (hq1_pt p).trans ?_⟩
      · dsimp only [qBlk]
        exact mul_nonneg (mul_nonneg hq00_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp p.2).2.one_lt.le)) (Nat.cast_nonneg _)))
          (Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb' =>
            mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le))
              (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le)))
              (boxcar4_nonneg hb.ha0 _))
      · have hlin : Real.log (9 * N) ≤ (Real.log (9 * N)) ^ 2 := by nlinarith
        have hmul := mul_le_mul (hq00_le.trans hq00_rpow) (hlin.trans hlog9N_sq) (by linarith) (by positivity)
        linarith
  have hS0_close : ∀ L : ℕ, K ≤ L → |(primeSum L (2 * L) 0).re - (L : ℝ)| ≤ (1 / 20 : ℝ) * (L : ℝ) := fun L hL => by
    have hL_ge : Real.exp 20000 ≤ (L : ℝ) := hK.trans (by exact_mod_cast hL)
    have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hL_ge
    have hp := primeSum_zero_approx hRH (le_trans hb.hK_10k hL)
    have hlog := log_pow_le_rpow (x := 8 * (L : ℝ)) (by linarith [Real.add_one_le_exp (20000 : ℝ)])
      (k := 2) (by norm_num) (α := 1 / 8) (by norm_num)
    have h8 : (8 : ℝ) ^ ((1:ℝ)/8) ≤ 2 := by
      have hr := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ (2:ℝ)^(8:ℕ)) (by norm_num : (0:ℝ) ≤ 1/8)
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
    have hL8 : 4 * 10 ^ 10 * ((2 : ℝ) / (1 / 8)) ^ 2 * 2 ≤ (L : ℝ) ^ ((1:ℝ)/8) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hL_ge (by norm_num : (0:ℝ) ≤ 1/8)
      rw [← Real.exp_mul, show (20000 : ℝ) * (1/8) = 2500 by norm_num] at h
      have hex : (10 : ℝ) ^ 16 ≤ Real.exp 40 := by
        calc (10 : ℝ) ^ 16 = ((10 : ℝ) ^ 4) ^ 4 := by rw [← pow_mul]
          _ ≤ (Real.exp 10) ^ 4 := pow_le_pow_left₀ (by positivity) ten_pow_four_le_exp_ten 4
          _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      exact (by norm_num : 4 * 10 ^ 10 * ((2 : ℝ) / (1 / 8)) ^ 2 * 2 ≤ (10 : ℝ) ^ 16).trans
        (hex.trans ((Real.exp_le_exp.mpr (by norm_num)).trans h))
    rw [Real.mul_rpow (by norm_num) hL_pos.le] at hlog
    refine hp.trans ?_
    have hprod : (L : ℝ) ^ ((3:ℝ)/4) * (L : ℝ) ^ ((1:ℝ)/8) * (L : ℝ) ^ ((1:ℝ)/8) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
    calc 2 * 10 ^ 9 * (L : ℝ) ^ ((3:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2
        ≤ 2 * 10 ^ 9 * (L : ℝ) ^ ((3:ℝ)/4) * (((2 : ℝ) / (1 / 8)) ^ 2 * (2 * (L : ℝ) ^ ((1:ℝ)/8))) :=
          mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h8 (by positivity)) (by positivity))) (by positivity)
      _ = (1 / 20 : ℝ) * ((L : ℝ) ^ ((3:ℝ)/4) * (4 * 10 ^ 10 * ((2 : ℝ) / (1 / 8)) ^ 2 * 2) * (L : ℝ) ^ ((1:ℝ)/8)) := by ring
      _ ≤ (1 / 20 : ℝ) * ((L : ℝ) ^ ((3:ℝ)/4) * (L : ℝ) ^ ((1:ℝ)/8) * (L : ℝ) ^ ((1:ℝ)/8)) := by gcongr
      _ = (1 / 20 : ℝ) * (L : ℝ) := by rw [hprod]
  have hSa0 := hS0_close K le_rfl
  have hSb0 := hS0_close (2 * K) (by omega)
  have hSa_eq : (primeSum K (2 * K) 0).re = ∑ a ∈ QaSet K, Real.log (a : ℝ) := by
    unfold primeSum QaSet; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [neg_zero, Complex.cpow_zero, mul_one, Complex.ofReal_re]
  have hSb_eq : (primeSum (2 * K) (2 * (2 * K)) 0).re = ∑ b ∈ QbSet K, Real.log (b : ℝ) := by
    unfold primeSum QbSet; rw [show 2 * (2 * K) = 4 * K by ring, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [neg_zero, Complex.cpow_zero, mul_one, Complex.ofReal_re]
  rw [hSa_eq] at hSa0; rw [hSb_eq] at hSb0
  have hsum_q0_eq : ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) =
      q00Blk K k * (∑ a ∈ QaSet K, Real.log (a : ℝ)) * (∑ b ∈ QbSet K, Real.log (b : ℝ)) := by
    simp only [qBlk]
    rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K) (fun ab => q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ)),
      Finset.sum_product, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hSa_lo := (abs_le.mp hSa0).1; have hSa_hi := (abs_le.mp hSa0).2
  have hSb_lo := (abs_le.mp hSb0).1; have hSb_hi := (abs_le.mp hSb0).2
  have h2K_c : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
  rw [h2K_c] at hSb_lo hSb_hi
  have hq0_lo : (4 / 5 : ℝ) * M ≤ ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) := by
    rw [hsum_q0_eq]; unfold q00Blk; rw [hb.hN_eq]
    calc (4 / 5 : ℝ) * M ≤ (9025 / 10000 : ℝ) * M := by nlinarith [Nat.cast_nonneg (α := ℝ) (MBlk K k)]
      _ = M / (2 * (K : ℝ) ^ 2) * (19 / 20 * (K : ℝ)) * (19 / 10 * (K : ℝ)) := by
          have : (K : ℝ) ≠ 0 := hb.hK_pos.ne'; field_simp; ring
      _ ≤ M / (2 * (K : ℝ) ^ 2) * (∑ a ∈ QaSet K, Real.log (a : ℝ)) * (∑ b ∈ QbSet K, Real.log (b : ℝ)) := by
          have h1 : 19 / 20 * (K : ℝ) ≤ ∑ a ∈ QaSet K, Real.log (a : ℝ) := by linarith
          have h2 : 19 / 10 * (K : ℝ) ≤ ∑ b ∈ QbSet K, Real.log (b : ℝ) := by linarith
          gcongr
  have hq0_hi : ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) ≤ (13 / 10 : ℝ) * M := by
    rw [hsum_q0_eq]; unfold q00Blk; rw [hb.hN_eq]
    calc M / (2 * (K : ℝ) ^ 2) * (∑ a ∈ QaSet K, Real.log (a : ℝ)) * (∑ b ∈ QbSet K, Real.log (b : ℝ))
        ≤ M / (2 * (K : ℝ) ^ 2) * (21 / 20 * (K : ℝ)) * (21 / 10 * (K : ℝ)) := by
          have h1 : ∑ a ∈ QaSet K, Real.log (a : ℝ) ≤ 21 / 20 * (K : ℝ) := by linarith
          have h2 : ∑ b ∈ QbSet K, Real.log (b : ℝ) ≤ 21 / 10 * (K : ℝ) := by linarith
          gcongr
      _ = (11025 / 10000 : ℝ) * M := by
          have : (K : ℝ) ≠ 0 := hb.hK_pos.ne'; field_simp; ring
      _ ≤ (13 / 10 : ℝ) * M := by nlinarith [Nat.cast_nonneg (α := ℝ) (MBlk K k)]
  have hsum_q1_eq : ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) =
      ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
        q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) *
          ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
            boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) := by
    simp only [qBlk]
    rw [Finset.sum_coe_sort (Q1Set K) (fun p => q00Blk K k * (Real.log (p : ℝ) / (p : ℝ)) *
      ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
        Real.log (a : ℝ) * Real.log (b : ℝ) *
          boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)))]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun p _ => by ring
  have hbox_close : ∀ a ∈ QaSet K, ∀ b ∈ QbSet K,
      |(∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
          boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ))) - 1| ≤ 1 / 20 := by
    intro a ha b hb'
    have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
    have hu_lo : 2 * N ≤ ((a * b : ℕ) : ℝ) := by
      push_cast; change 2 * ((K ^ 2 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ); rw [hb.hN_eq]
      nlinarith [show (K : ℝ) ≤ a by exact_mod_cast haI.1, show 2 * (K : ℝ) ≤ b by exact_mod_cast hbI.1]
    have hu_hi : ((a * b : ℕ) : ℝ) ≤ 8 * N := by
      push_cast; change (a : ℝ) * (b : ℝ) ≤ 8 * ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]
      nlinarith [show (a : ℝ) ≤ 2 * K by exact_mod_cast haI.2.le, show (b : ℝ) ≤ 4 * K by exact_mod_cast hbI.2.le]
    exact (boxcar4_prime_sum_close hRH hb.hL1_10k hb.hL1_lt_U1_nat hb.hU1_8L1 hb.ha0
      (by linarith [hb.ha_small]) (hb.hL1_exp.trans hu_lo) (hu_hi.trans hb.hU1_exp)).trans
      (hsmall_L1 hK _ hu_lo hu_hi)
  have hq0_coe : ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) =
      ∑ a ∈ QaSet K, ∑ b ∈ QbSet K, q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) := by
    simp only [qBlk]
    rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K) (fun ab => q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ)),
      Finset.sum_product]
  have hq1_lo : (7 / 10 : ℝ) * M ≤ ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) := by
    rw [hsum_q1_eq]
    have h1 : (19 / 20 : ℝ) * ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) ≤
        ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
          q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) *
            ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) := by
      rw [hq0_coe, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb' => ?_
      have hc := (abs_le.mp (hbox_close a ha b hb')).1
      have hnn : 0 ≤ q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) :=
        mul_nonneg (mul_nonneg hq00_nn (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)))
          (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le))
      have hm : q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) * (19 / 20 : ℝ) ≤
          q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) *
            ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hnn
      linarith
    have hMnn : 0 ≤ M := Nat.cast_nonneg _
    linarith [hq0_lo]
  have hq1_hi : ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ (3 / 2 : ℝ) * M := by
    rw [hsum_q1_eq]
    have h1 : ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
          q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) *
            ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) ≤
        (21 / 20 : ℝ) * ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) := by
      rw [hq0_coe, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb' => ?_
      have hc := (abs_le.mp (hbox_close a ha b hb')).2
      have hnn : 0 ≤ q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) :=
        mul_nonneg (mul_nonneg hq00_nn (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)))
          (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le))
      have hm : q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) *
            ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) ≤
          q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) * (21 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hnn
      linarith
    have hMnn : 0 ≤ M := Nat.cast_nonneg _
    linarith [hq0_hi]
  have hsum_all : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * M := by
    rw [Fintype.sum_sum_type]; linarith
  exact ⟨hq01, hq0_lo, hq0_hi, hq1_lo, hq1_hi, hq0_pt, hq1_pt, hsum_all, hq00_le, hM_le, hM_lo⟩

/-- Elementary bound on `E1Sum` valid for ALL `s` with `1/100 < s.re` (used on compact sets!). -/
lemma E1Sum_compact_bound (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    {s : ℂ} (hs_lo : 1 / 100 < s.re) (hsa : 8 * aBox K * ‖s‖ ≤ 1) :
    ‖E1Sum K k s‖ ≤
      4 * 10 ^ 7 * (1 + ‖s‖) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 5 *
        ((K ^ 2 : ℕ) : ℝ) ^ (-(6:ℝ)/25) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hkK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have heq : E1Sum K k s =
      ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
        ((q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) : ℝ) : ℂ) * ((a * b : ℕ) : ℂ) ^ (-s) *
          (1 - ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
            boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ))) := by
    unfold E1Sum
    rw [Fintype.sum_sum_type]
    simp only [qBlk, sgnBlk, mBlk]
    rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K)
        (fun ab => ((q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) * 1 : ℝ) : ℂ) * ((ab.1 * ab.2 : ℕ) : ℂ) ^ (-s)),
      Finset.sum_product,
      Finset.sum_coe_sort (Q1Set K)
        (fun p => ((q00Blk K k * (Real.log (p : ℝ) / (p : ℝ)) *
          (∑ a ∈ QaSet K, ∑ b ∈ QbSet K, Real.log (a : ℝ) * Real.log (b : ℝ) *
            boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ))) * (-1) : ℝ) : ℂ) * (p : ℂ) ^ (-s))]
    have hexp_p : ∀ (p a b : ℕ), 0 < p → 0 < a → 0 < b →
        (p : ℂ) ^ (-s) = ((a * b : ℕ) : ℂ) ^ (-s) *
          Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) := by
      intro p a b hp ha hb'
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hab' : (0 : ℝ) < (a * b : ℕ) := by exact_mod_cast Nat.mul_pos ha hb'
      have hlp : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast p, ← Complex.ofReal_log hp'.le]
      have hlab : Complex.log ((a * b : ℕ) : ℂ) = ((Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast (a * b), ← Complex.ofReal_log hab'.le]
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos ha hb').ne'),
        ← Complex.exp_add, hlp, hlab]
      congr 1; rw [Complex.ofReal_sub]; ring
    have hpart2 : ∑ p ∈ Q1Set K,
          ((q00Blk K k * (Real.log (p : ℝ) / (p : ℝ)) *
            (∑ a ∈ QaSet K, ∑ b ∈ QbSet K, Real.log (a : ℝ) * Real.log (b : ℝ) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ))) * (-1) : ℝ) : ℂ) * (p : ℂ) ^ (-s) =
        -(∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
          ((q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) : ℝ) : ℂ) * ((a * b : ℕ) : ℂ) ^ (-s) *
            ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ))) := by
      have hl : ∀ p ∈ Q1Set K,
          ((q00Blk K k * (Real.log (p : ℝ) / (p : ℝ)) *
            (∑ a ∈ QaSet K, ∑ b ∈ QbSet K, Real.log (a : ℝ) * Real.log (b : ℝ) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ))) * (-1) : ℝ) : ℂ) * (p : ℂ) ^ (-s) =
          -(∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
            ((q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) : ℝ) : ℂ) * ((a * b : ℕ) : ℂ) ^ (-s) *
              (((Real.log (p : ℝ) / (p : ℝ) *
                boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
                Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)))) := by
        intro p hp
        rw [mul_neg_one, Complex.ofReal_neg, neg_mul, Complex.ofReal_mul, Complex.ofReal_sum,
          Finset.mul_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun a ha => ?_
        rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb' => ?_
        rw [hexp_p p a b (Finset.mem_filter.mp hp).2.pos (Finset.mem_filter.mp ha).2.pos
          (Finset.mem_filter.mp hb').2.pos]
        simp only [Complex.ofReal_mul]; ring
      rw [Finset.sum_congr rfl hl, Finset.sum_neg_distrib]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    rw [hpart2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      dsimp only; rw [mul_one]; ring
  rw [heq]
  have hfac : ∀ a ∈ QaSet K, ∀ b ∈ QbSet K,
      ‖1 - ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
        boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤
      3 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(1:ℝ)/4) := by
    intro a ha b hb'
    have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
    have hu_lo : 2 * N ≤ ((a * b : ℕ) : ℝ) := by
      push_cast; change 2 * ((K ^ 2 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ); rw [hb.hN_eq]
      nlinarith [show (K : ℝ) ≤ a by exact_mod_cast haI.1, show 2 * (K : ℝ) ≤ b by exact_mod_cast hbI.1]
    have hu_hi : ((a * b : ℕ) : ℝ) ≤ 8 * N := by
      push_cast; change (a : ℝ) * (b : ℝ) ≤ 8 * ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]
      nlinarith [show (a : ℝ) ≤ 2 * K by exact_mod_cast haI.2.le, show (b : ℝ) ≤ 4 * K by exact_mod_cast hbI.2.le]
    set S_p : ℝ := ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
      boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ))
    have hSp_dec : |S_p - 1| ≤ 3 * 10 ^ 7 * N ^ (-(1:ℝ)/4) :=
      (boxcar4_prime_sum_close hRH hb.hL1_10k hb.hL1_lt_U1_nat hb.hU1_8L1 hb.ha0
        (by linarith [hb.ha_small]) (hb.hL1_exp.trans hu_lo) (hu_hi.trans hb.hU1_exp)).trans
      (hsmall_L1_decay hK _ hu_lo hu_hi)
    have hSp : |S_p - 1| ≤ 1 / 20 := hSp_dec.trans (by
      calc 3 * 10 ^ 7 * N ^ (-(1:ℝ)/4) ≤ 3 * 10 ^ 7 * (10 : ℝ) ^ (-(10 : ℤ)) :=
            mul_le_mul_of_nonneg_left (hN_inv4_le hK) (by norm_num)
        _ ≤ 1 / 20 := by norm_num)
    have hdiff : ‖∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
        boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) - 1)‖ ≤
      10 * aBox K * ‖s‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ Q1Set K, _ ≤ ∑ p ∈ Q1Set K, (Real.log (p : ℝ) / (p : ℝ)) *
              boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) * (8 * aBox K * ‖s‖) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) * boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) :=
              mul_nonneg
                (div_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)) (Nat.cast_nonneg _))
                (boxcar4_nonneg hb.ha0 (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            by_cases hclose : |Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)| ≤ 4 * aBox K
            · refine mul_le_mul_of_nonneg_left ?_ hnn
              set z : ℂ := -s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)
              have hz : ‖z‖ ≤ 4 * aBox K * ‖s‖ := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; nlinarith [norm_nonneg s]
              exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
            · push Not at hclose
              rcases lt_abs.mp hclose with h | h
              · rw [boxcar4_eq_zero_of_ge hb.ha0 h.le]; simp
              · rw [boxcar4_eq_zero_of_le hb.ha0 (by linarith)]; simp
        _ = S_p * (8 * aBox K * ‖s‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ (21 / 20 : ℝ) * (8 * aBox K * ‖s‖) :=
            mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hSp).2]) (by linarith [mul_nonneg hb.ha0.le (norm_nonneg s)])
        _ ≤ 10 * aBox K * ‖s‖ := by nlinarith [norm_nonneg s, hb.ha0]
    have hsplit : (1 : ℂ) - ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
        boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) =
        ((1 - S_p : ℝ) : ℂ) - ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
          boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) - 1) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; dsimp only [S_p]
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]; ring
    rw [hsplit]
    have hsum_bd : ‖((1 - S_p : ℝ) : ℂ) - ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
          boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) - 1)‖ ≤
        3 * 10 ^ 7 * N ^ (-(1:ℝ)/4) + 10 * aBox K * ‖s‖ :=
      (norm_sub_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hSp_dec) hdiff)
    have ha_eq : aBox K = N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5 := rfl
    have hsum_bd' : ‖((1 - S_p : ℝ) : ℂ) - ∑ p ∈ Q1Set K, ((Real.log (p : ℝ) / (p : ℝ) *
          boxcar4 (aBox K) (Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-s * ((Real.log (p : ℝ) - Real.log ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) - 1)‖ ≤
        3 * 10 ^ 7 * N ^ (-(1:ℝ)/4) + 10 * (N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5) * ‖s‖ := by
      simpa only [← ha_eq] using hsum_bd
    have h1l : 1 ≤ (Real.log N) ^ 5 := one_le_pow₀ hlogN_ge1
    have hN14_nn : 0 ≤ N ^ (-(1:ℝ)/4) := by positivity
    have h1_le : N ^ (-(1:ℝ)/4) ≤ (Real.log N) ^ 5 * N ^ (-(1:ℝ)/4) :=
      le_mul_of_one_le_left hN14_nn h1l
    have hprod_nn : 0 ≤ (Real.log N) ^ 5 * N ^ (-(1:ℝ)/4) := by positivity
    nlinarith [norm_nonneg s]
  calc ‖∑ a ∈ QaSet K, ∑ b ∈ QbSet K, _‖
      ≤ ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
          (q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ)) * N ^ (-(1:ℝ)/100) *
            (3 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(1:ℝ)/4)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb' => ?_))
        have hnn : 0 ≤ q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) :=
          mul_nonneg (mul_nonneg (by unfold q00Blk; positivity)
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)))
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
          Complex.norm_natCast_cpow_of_pos (Nat.mul_pos (Finset.mem_filter.mp ha).2.pos (Finset.mem_filter.mp hb').2.pos),
          Complex.neg_re]
        have hab_ge : N ≤ ((a * b : ℕ) : ℝ) := by
          have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
          have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
          push_cast; change ((K ^ 2 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ); rw [hb.hN_eq]
          nlinarith [show (K : ℝ) ≤ a by exact_mod_cast haI.1, show 2 * (K : ℝ) ≤ b by exact_mod_cast hbI.1]
        have hpow : ((a * b : ℕ) : ℝ) ^ (-s.re) ≤ N ^ (-(1:ℝ)/100) :=
          (Real.rpow_le_rpow_of_nonpos hb.hN_pos hab_ge (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith))
        have hfc := hfac a ha b hb'
        gcongr
    _ = (∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab)) *
          (3 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(1:ℝ)/100 - 1/4)) := by
        simp only [qBlk]
        rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K) (fun ab => q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ)),
          Finset.sum_product]
        simp_rw [← Finset.sum_mul]
        rw [mul_assoc]; congr 1
        have : N ^ (-(1:ℝ)/100) * N ^ (-(1:ℝ)/4) = N ^ (-(1:ℝ)/100 - 1/4) := by
          have h := (Real.rpow_add hb.hN_pos (-(1:ℝ)/100) (-(1:ℝ)/4)).symm
          rw [h]; congr 1; norm_num
        linear_combination 3 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * this
    _ ≤ ((13 / 10 : ℝ) * N ^ ((1:ℝ)/50)) *
          (3 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(1:ℝ)/100 - 1/4)) := by
        have hM_le_N : (MBlk K k : ℝ) ≤ N ^ ((1:ℝ)/50) := by
          refine hqb.hM_le.trans ?_
          rw [show ((k + 1 : ℕ) : ℝ) * N ^ ((1:ℝ)/50) / Real.log N =
            (((k + 1 : ℕ) : ℝ) / Real.log N) * N ^ ((1:ℝ)/50) by ring]
          exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith [hb.hlogN])).mpr hkK)
        have hq0 := hqb.hq0_hi.trans (mul_le_mul_of_nonneg_left hM_le_N (by norm_num))
        gcongr
    _ = (39 / 10 * 10 ^ 7) * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(6:ℝ)/25) := by
        have : N ^ ((1:ℝ)/50) * N ^ (-(1:ℝ)/100 - 1/4) = N ^ (-(6:ℝ)/25) := by
          rw [← Real.rpow_add hb.hN_pos]; congr 1; norm_num
        linear_combination (39 / 10 * 10 ^ 7) * (1 + ‖s‖) * (Real.log N) ^ 5 * this
    _ ≤ 4 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(6:ℝ)/25) := by
        have : 0 ≤ (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(6:ℝ)/25) := by positivity
        nlinarith

end BH04
end
