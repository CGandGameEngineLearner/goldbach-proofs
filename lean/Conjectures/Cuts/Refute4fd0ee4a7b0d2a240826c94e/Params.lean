import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Uniform
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.FloorMax

/- Adapted for the quarter exponent from BH04.SparseChaos2A by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction
def C2Blk : ℕ := 10 ^ 8

def etaScaleBlk (k : ℕ) : ℝ := 1 / (400 * (2 : ℝ) ^ (k + 2))

def u1Blk (k : ℕ) : ℝ := (10 ^ 3 * ((k + 1 : ℕ) : ℝ)) ^ ((C2Blk * (k + 1) : ℕ) : ℝ)

def uCutBlk (k : ℕ) : ℝ :=
  ((16 : ℝ) ^ ((C2Blk * (k + 1) + 1 : ℕ) : ℝ) * u1Blk k / etaScaleBlk k) ^ (4 : ℝ)

lemma u1Blk_eq (k : ℕ) : u1Blk k = (10 ^ 3 * ((k + 1 : ℕ) : ℝ)) ^ (C2Blk * (k + 1)) :=
  Real.rpow_natCast _ _

lemma uCutBlk_eq (k : ℕ) :
    uCutBlk k = ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k) ^ (4 : ℕ) := by
  unfold uCutBlk
  rw [Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

def tLinBlk (k l r : ℕ) : ℝ :=
  if l < C2Blk * (k + 1) ∧ r = 0 then etaScaleBlk k / (2 * uCutBlk k) * (1 / 4 : ℝ) ^ l
  else etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)

def tIntBlk (k l r : ℕ) : ℝ := etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)

def logThresholdBlk (k : ℕ) : ℝ :=
  (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 52 / (etaScaleBlk k) ^ 4

lemma etaScaleBlk_pos (k : ℕ) : 0 < etaScaleBlk k := by unfold etaScaleBlk; positivity

lemma u1Blk_ge1 (k : ℕ) : 1 ≤ u1Blk k := by
  unfold u1Blk
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  exact Real.one_le_rpow (by linarith) (Nat.cast_nonneg _)

lemma uCutBlk_ge1 (k : ℕ) : 1 ≤ uCutBlk k := by
  unfold uCutBlk
  refine Real.one_le_rpow ?_ (by norm_num)
  have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ ((C2Blk * (k + 1) + 1 : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2 : 1 ≤ u1Blk k := u1Blk_ge1 k
  have h3 : (1 : ℝ) ≤ 1 / etaScaleBlk k := by unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  calc (1 : ℝ) ≤ (16 : ℝ) ^ ((C2Blk * (k + 1) + 1 : ℕ) : ℝ) * u1Blk k * (1 / etaScaleBlk k) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    _ = _ := by ring

lemma u1Blk_pos (k : ℕ) : 0 < u1Blk k := by
  unfold u1Blk
  have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  exact Real.rpow_pos_of_pos (by linarith) _

lemma uCutBlk_pos (k : ℕ) : 0 < uCutBlk k := by
  unfold uCutBlk
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (u1Blk_pos k)) (etaScaleBlk_pos k)) _

lemma hk_big_of_log_ge {K k : ℕ} (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3 := by
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
    have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hL : (10 : ℝ) ^ 50 * kp ^ 52 ≤ Real.log ((K ^ 2 : ℕ) : ℝ) := by
    refine le_trans ?_ hlog
    unfold logThresholdBlk
    rw [div_eq_mul_inv, show (etaScaleBlk k ^ 4)⁻¹ = (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow]]
    have h1 : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
    have h2 : 1 ≤ (1 / etaScaleBlk k) ^ 4 := one_le_pow₀ he1
    calc (10 : ℝ) ^ 50 * kp ^ 52 = (10 : ℝ) ^ 50 * 1 * kp ^ 52 * 1 := by ring
      _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by gcongr
  calc 10 ^ 100 * kp ^ 52 ≤ ((10 : ℝ) ^ 50 * kp ^ 52) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h1 : (10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ (50 * 3) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2 : kp ^ 52 ≤ kp ^ (52 * 3) := pow_le_pow_right₀ hkp1 (by norm_num)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hL 3

def D0Blk (K k : ℕ) : ℕ := ⌈2000 * (MBlk K k : ℝ) / ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/4)⌉₊

def refLog (k : ℕ) := max 40000 (logThresholdBlk k)
def ratioCut (k : ℕ) := 1 / Real.sqrt (refLog k)

def smallCost (k l : ℕ) :=
  20 * ((C2Blk*(k+1):ℕ):ℝ) * ((uCutBlk k)^2 * (32 * (18 * ((k+1:ℕ):ℝ))^l)) /
    (tLinBlk k l 0)^2

def budget (k : ℕ) :=
  max (refLog k) (max (logBudget k (ratioCut k)) (∑ l ∈ Finset.Ico 1 (C2Blk*(k+1)), smallCost k l))

lemma cut_large (k : ℕ) : 40000 ≤ refLog k := le_max_left ..
lemma cut_pos (k : ℕ) : 0 < refLog k := by linarith [cut_large k]
lemma cut_ratio_pos (k : ℕ) : 0 < ratioCut k := one_div_pos.mpr (Real.sqrt_pos.mpr (cut_pos k))

lemma ratio_pow (k r : ℕ) : ratioCut k ^ r = refLog k ^ (-(r:ℝ)/2) := by
  rw [ratioCut,one_div,Real.sqrt_eq_rpow,inv_pow,←Real.rpow_natCast _ r,
    ←Real.rpow_mul (cut_pos k).le,←Real.rpow_neg (cut_pos k).le]
  congr 1; ring

lemma cost_nn (k l : ℕ) : 0 ≤ smallCost k l := by unfold smallCost; positivity

lemma lin_pos (k l r : ℕ) : 0 < tLinBlk k l r := by
  have := etaScaleBlk_pos k
  have := uCutBlk_pos k
  unfold tLinBlk; split <;> positivity

lemma int_pos (k l r : ℕ) : 0 < tIntBlk k l r := by
  have := etaScaleBlk_pos k
  unfold tIntBlk; positivity

variable {K k : ℕ}

lemma budget_base (h : budget k ≤ Real.log ((K^2:ℕ):ℝ)) :
    logThresholdBlk k ≤ Real.log ((K^2:ℕ):ℝ) :=
  (show logThresholdBlk k ≤ refLog k from le_max_right ..).trans ((max_le_iff.mp h).1)

lemma budget_fit (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (h : budget k ≤ Real.log ((K^2:ℕ):ℝ)) :
    Fit K k (ratioCut k) :=
  fit hRH hK (cut_ratio_pos k) (max_le_iff.mp (max_le_iff.mp h).2).1

lemma degree_le (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k)
    (hkp : ((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) :
    D0Blk K k ≤ 2000*K := by
  have hl : 0 < Real.log ((K^2:ℕ):ℝ) := by linarith [(aBox_bounds hK).hlogN]
  have hm := hq.hM_le
  rw [N_half] at hm
  have hm' : (MBlk K k:ℝ) ≤ K := hm.trans (by
    rw [div_le_iff₀ hl, mul_comm]
    exact mul_le_mul_of_nonneg_left hkp (by positivity))
  rw [D0Blk,Nat.ceil_le]
  push_cast only [Nat.cast_mul,Nat.cast_ofNat]
  exact (div_le_self (by positivity) (Real.one_le_rpow (aBox_bounds hK).hN_ge1
    (by norm_num))).trans (mul_le_mul_of_nonneg_left hm' (by norm_num))

lemma budget_cost {l : ℕ} (h : budget k ≤ Real.log ((K^2:ℕ):ℝ))
    (hl : l ∈ Finset.Ico 1 (C2Blk*(k+1))) : smallCost k l ≤ Real.log ((K^2:ℕ):ℝ) :=
  (Finset.single_le_sum (f:=smallCost k) (fun i _ => cost_nn k i) hl).trans
    (max_le_iff.mp (max_le_iff.mp h).2).2
end Quarter
