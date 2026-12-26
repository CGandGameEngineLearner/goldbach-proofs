import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly2A
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Small

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 600000 in
/-- Probability bound for the `E6` small part (`1 ≤ l < C2Blk*(k+1), r = 0, n < uCutBlk*N^l`) assuming `¬E5` (`≤ 1/20`). -/
lemma blk_E6_small_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : minK ≤ (K : ℝ)) (hbudget : budget k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      if (∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) /4) * ((∏ e ∈ J, sgnBlk K e) *
              (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
         (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) *
              ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|)
      then 1 else 0) ≤ 1 / 20 := by
  have hlog := budget_base hbudget
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hqb := q_bounds hRH hK (by
    have h1 := hk_big_of_log_ge hlog; have hL_pos : 0 < Real.log N := by linarith [hb.hlogN]
    have hkp1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    by_contra hgt; push Not at hgt
    have : (Real.log N) ^ 3 < ((k + 1 : ℕ) : ℝ) ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℕ) : ℝ) ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show ((k + 1 : ℕ) : ℝ) ^ 52 ≤ 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 by linarith [show 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 52 by positivity]])
  dsimp only
  have hstep : ∀ ω, ((∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
        |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (N ^ (-(l : ℝ) /4) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
      (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) *
            ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω|)) →
      ∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/4) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω| := by
    rintro ω ⟨hlin, l, hl, n, hn, hbig⟩
    refine ⟨l, hl, n, hn, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_hi : (n : ℝ) ≤ uCutBlk k * N ^ l :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊uCutBlk k * N ^ l⌋₊).trans
        (Nat.floor_le (by have := uCutBlk_ge1 k; positivity))
    have hlin_eq : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω =
        ((n : ℝ) / N ^ l) ^ ((3 : ℝ) /4) *
          ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) /4) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => ?_
      rw [Real.div_rpow hn_pos.le (by positivity)]
      have h1 : (n : ℝ) ^ (-(1:ℝ)/4) * (n : ℝ) = (n : ℝ) ^ ((3:ℝ)/4) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have h2 : (N ^ l) ^ ((3:ℝ)/4) = N ^ (-(l:ℝ)/4) * N ^ l := by
        rw [← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]
        congr 1; ring
      have hNne : (N ^ l) ^ ((3:ℝ)/4) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos hb.hN_pos l) _).ne'
      calc ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) * ∏ e ∈ J, etaE (qBlk K k) e ω
          = ((n : ℝ) ^ (-(1:ℝ)/4) * (n : ℝ)) * ((∏ e ∈ J, sgnBlk K e) / ((J.prod (mBlk K) : ℕ) : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by ring
        _ = (n : ℝ) ^ ((3:ℝ)/4) * ((∏ e ∈ J, sgnBlk K e) / ((J.prod (mBlk K) : ℕ) : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by rw [h1]
        _ = ((n : ℝ) ^ ((3:ℝ)/4) / (N ^ l) ^ ((3:ℝ)/4)) * (N ^ l) ^ ((3:ℝ)/4) *
              ((∏ e ∈ J, sgnBlk K e) / ((J.prod (mBlk K) : ℕ) : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by
            rw [div_mul_cancel₀ _ hNne]
        _ = ((n : ℝ) ^ ((3:ℝ)/4) / (N ^ l) ^ ((3:ℝ)/4)) *
              ((N ^ (-(l:ℝ)/4) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by
            rw [h2]; ring
    have hlin_bd : |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tIntBlk k l 0 / 2 := by
      rw [hlin_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hn_pos (pow_pos hb.hN_pos l)) _)]
      have hrat : ((n : ℝ) / N ^ l) ^ ((3:ℝ)/4) ≤ uCutBlk k :=
        (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (pow_pos hb.hN_pos l)).mpr hn_hi) (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le (uCutBlk_ge1 k) (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _))
      have htl : tLinBlk k l 0 = tIntBlk k l 0 / (2 * uCutBlk k) := by
        unfold tLinBlk tIntBlk; rw [ite_eq_left ⟨(Finset.mem_Ico.mp hl).2, rfl⟩, add_zero]; ring
      calc _ ≤ uCutBlk k * tLinBlk k l 0 := mul_le_mul hrat (hlin l hl) (abs_nonneg _) (by linarith [uCutBlk_ge1 k])
        _ = tIntBlk k l 0 / 2 := by rw [htl]; field_simp [(show uCutBlk k ≠ 0 by linarith [uCutBlk_ge1 k])]
    have hsp : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) *
            ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω =
        (n : ℝ) ^ (-(1:ℝ)/4) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω -
        ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun J _ => by ring
    rw [hsp] at hbig
    set S1 : ℝ := (n : ℝ) ^ (-(1:ℝ)/4) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω
    set S2 : ℝ := ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
      ∏ e ∈ J, etaE (qBlk K k) e ω
    have htri : |S1 - S2| ≤ |S1| + |S2| := abs_sub S1 S2
    have hrew : |S1| = (n : ℝ) ^ (-(1:ℝ)/4) * |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω| := by
      dsimp only [S1]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    linarith
  have hsum_le : probE (qBlk K k) (fun ω =>
      if (∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) /4) * ((∏ e ∈ J, sgnBlk K e) *
              (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
         (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) *
              ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|)
      then 1 else 0) ≤
      ∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), probE (qBlk K k) (fun ω =>
        if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/4) *
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
                ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) := by
    rw [← probE_sum]; refine probE_mono hqb.hq01 fun ω => ?_
    let gTerm : ℕ → ℝ := fun l =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/4) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0
    have hgnn : ∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 0 ≤ gTerm l := fun l _ => by
      dsimp only [gTerm]; split_ifs <;> norm_num
    change _ ≤ ∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), gTerm l
    split_ifs with h
    · obtain ⟨l, hl, hn⟩ := hstep ω h
      have hgl : gTerm l = 1 := ite_eq_left hn
      exact hgl.symm.le.trans (Finset.single_le_sum hgnn hl)
    · exact Finset.sum_nonneg hgnn
  refine hsum_le.trans ?_
  have hC_bd : ∑ _l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) ≤ 1 / 20 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : ((C2Blk * (k + 1) - 1 : ℕ) : ℝ) ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    have hpos : (0 : ℝ) < ((C2Blk * (k + 1) : ℕ) : ℝ) := by unfold C2Blk; positivity
    calc _ ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) * (1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / 20 := by field_simp [hpos.ne']
  refine le_trans (Finset.sum_le_sum ?_) hC_bd
  intro l hl
  have hsgn (J : Finset (BlkIdx K)) : |∏ e ∈ J, sgnBlk K e| ≤ 1 := by
    rw [Finset.abs_prod,Finset.prod_eq_one fun e _ => (blk_basic_bounds hK).2.1 e]
  have hm (J : Finset (BlkIdx K)) (hJ : J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l) :
      N^l ≤ ((J.prod (mBlk K):ℕ):ℝ) := by
    rw [Nat.cast_prod, ← (Finset.mem_powersetCard.mp hJ).2, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun e _ => hb.hN_pos.le) fun e _ => ((blk_basic_bounds hK).1 e).1
  have hi := int_pos k l 0
  have hu := uCutBlk_ge1 k
  refine (floor_max _ hqb.hq01 l (fun J => ∏ e ∈ J, sgnBlk K e) (fun J _ => hsgn J)
    (fun J => J.prod (mBlk K)) (pow_pos hb.hN_pos l) (le_trans zero_le_one hu)
    (half_pos hi) hm).trans ?_
  refine le_trans ?_ (small_bound hK hbudget hqb hl)
  have ht : tLinBlk k l 0 ≤ tIntBlk k l 0 / 2 := by
    have he : tLinBlk k l 0 = tIntBlk k l 0 / (2 * uCutBlk k) := by
      unfold tLinBlk tIntBlk; rw [ite_eq_left ⟨(Finset.mem_Ico.mp hl).2, rfl⟩, add_zero]; ring
    rw [he]; exact div_le_div_of_nonneg_left hi.le (by norm_num) (by linarith)
  have ht' := lin_pos k l 0
  have hq0 : 0 ≤ ∑ i, qBlk K k i := Finset.sum_nonneg fun i _ => (hqb.hq01 i).1
  have hn := hb.hN_pos
  gcongr
end Quarter
