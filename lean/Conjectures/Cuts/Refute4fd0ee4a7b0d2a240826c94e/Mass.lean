import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Block

noncomputable section
namespace Quarter
open Finset
open scoped Classical

variable {K k : ℕ}

lemma logK_small (hK : minK ≤ (K:ℝ)) :
    10 * Real.log ((K^2:ℕ):ℝ) ≤ (K:ℝ) := by
  have hb := aBox_bounds hK
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hb.hK_pos)
  rw [Real.log_sqrt hb.hK_pos.le] at h
  rw [hb.hN_eq,Real.log_pow]
  norm_num
  nlinarith [Real.sq_sqrt hb.hK_pos.le, hb.hK_ge,
    sq_nonneg (Real.sqrt (K:ℝ) - 20)]

lemma M_bounds (hK : minK ≤ (K:ℝ)) :
    let N := ((K^2:ℕ):ℝ)
    let kp := ((k+1:ℕ):ℝ)
    (MBlk K k:ℝ) ≤ kp * N^((1:ℝ)/2) / Real.log N ∧
      kp * N^((1:ℝ)/2) / (2*Real.log N) ≤ (MBlk K k:ℝ) := by
  intro N kp
  have hl : 0 < Real.log N := by linarith [(aBox_bounds hK).hlogN]
  unfold MBlk
  refine ⟨Nat.floor_le (by positivity),?_⟩
  have hkp : 1 ≤ kp := by unfold kp; norm_cast; omega
  have hb : 2 ≤ kp * N^((1:ℝ)/2) / Real.log N := by
    rw [le_div_iff₀ hl, show N^((1:ℝ)/2) = K from N_half K]
    nlinarith [logK_small hK, (aBox_bounds hK).hK_pos]
  have hf := Nat.lt_floor_add_one (kp * N^((1:ℝ)/2) / Real.log N)
  rw [show kp * N ^ ((1:ℝ)/2) / (2 * Real.log N) =
    kp * N ^ ((1:ℝ)/2) / Real.log N / 2 by ring]
  linarith

lemma pick_mass (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ)) {n : ℕ}
    (hn : K^2 ≤ n) (M : ℕ) :
    |(∑ p ∈ band n, pick M n p) - M| ≤ (M:ℝ)/10 := by
  have hn1 : 1 ≤ n := by have := N_ge hK; omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have h : 10 * pConst ≤ Real.sqrt (n:ℝ) := by
    apply (aBox_bounds hK).hC.trans
    rw [←N_half,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hm := base_mass hn1 hRH
  rw [←Real.sqrt_eq_rpow] at hm
  have h' : |(∑ p ∈ band n, pweight n p) - n| ≤ (n:ℝ)/10 := hm.trans (by
    nlinarith [Real.sq_sqrt hn0.le, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ))])
  unfold pick
  rw [← mul_sum, show (M:ℝ) / n * (∑ p ∈ band n, pweight n p) - M =
    M / (n:ℝ) * ((∑ p ∈ band n, pweight n p) - n) by field_simp,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)/n)]
  exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (M:ℝ)/n)).trans
    (by field_simp; exact le_rfl)

lemma pick_max (hK : minK ≤ (K:ℝ)) {n p : ℕ}
    (hn : K^2 ≤ n) (hp : p ≤ 9*K^2) :
    pick (MBlk K k) n p ≤ 8 * ((k+1:ℕ):ℝ) / K := by
  have hb := aBox_bounds hK
  set N := ((K^2:ℕ):ℝ)
  have hl : 0 < Real.log N := by linarith [hb.hlogN]
  have hp' : (p:ℝ) ≤ N^2 := by
    have : (p:ℝ) ≤ 9*N := by unfold N; exact_mod_cast hp
    have h' : (100:ℝ) ≤ N := by unfold N; exact_mod_cast N_ge hK
    nlinarith
  have hlog : Real.log p ≤ 2 * Real.log N := by
    by_cases hp0 : p = 0
    · subst p; simp; linarith
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < (p:ℝ)) hp'
  have hm := (M_bounds (k:=k) hK).1
  rw [N_half] at hm
  have hwp : pweight n p ≤ 2 * Real.log N * 4 :=
    mul_le_mul hlog (win_bound _).2 (win_bound _).1 (by positivity)
  have hN : 0 < N := hb.hN_pos
  have hK' := hb.hK_pos
  have hnp : N ≤ n := by unfold N; exact_mod_cast hn
  have hu := div_le_div₀ (by positivity) hm hN hnp
  refine (mul_le_mul hu hwp (pweight_nonneg n p) (by positivity)).trans ?_
  change ((k+1:ℕ):ℝ) * K / Real.log N / N * (2 * Real.log N * 4) ≤ _
  have heq : N = (K:ℝ)^2 := hb.hN_eq
  field_simp
  rw [heq]
  exact le_of_eq (by ring)
structure QBlkProps (K k : ℕ) : Prop where
  hq01 : ∀ e : BlkIdx K, 0 ≤ qBlk K k e ∧ qBlk K k e ≤ 1
  hq0_lo : (4 / 5 : ℝ) * (MBlk K k : ℝ) ≤ ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab)
  hq0_hi : ∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab) ≤ (13 / 10 : ℝ) * (MBlk K k : ℝ)
  hq1_lo : (7 / 10 : ℝ) * (MBlk K k : ℝ) ≤ ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p)
  hq1_hi : ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ (3 / 2 : ℝ) * (MBlk K k : ℝ)
  hsum_all : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * (MBlk K k : ℝ)
  hM_le : (MBlk K k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/2) / Real.log ((K ^ 2 : ℕ) : ℝ)
  hM_lo : ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/2) / (2 * Real.log ((K ^ 2 : ℕ) : ℝ)) ≤ (MBlk K k : ℝ)
  hpt : ∀ e, qBlk K k e ≤ 8 * ((k+1:ℕ):ℝ) / K

lemma q_bounds (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : minK ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    QBlkProps K k := by
  have h3 : K^2 ≤ L1Blk K := by unfold L1Blk; omega
  have hpt (e : BlkIdx K) : qBlk K k e ≤ 8 * ((k+1:ℕ):ℝ) / K := by
    have hu := (m_range e).2
    cases e with
    | inl ab =>
      rw [mBlk,three] at hu
      exact pick_max hK le_rfl (p:=ab.val.2) (by omega)
    | inr p => exact pick_max hK h3 (p:=p.val) hu
  have h01 (e : BlkIdx K) : 0 ≤ qBlk K k e ∧ qBlk K k e ≤ 1 := by
    refine ⟨?_,(hpt e).trans ?_⟩
    · cases e <;> exact mul_nonneg (by positivity) (pweight_nonneg _ _)
    · rw [div_le_iff₀ (aBox_bounds hK).hK_pos]
      linarith [logK_small hK, (aBox_bounds hK).hlogN]
  have h0 := abs_le.mp (pick_mass hRH hK le_rfl (MBlk K k))
  have h1 := abs_le.mp (pick_mass hRH hK h3 (MBlk K k))
  have h0' : (∑ ab : ↥(QaSet K ×ˢ QbSet K), qBlk K k (Sum.inl ab)) =
      ∑ p ∈ band (K^2), pick (MBlk K k) (K^2) p :=
    sumAB (pick (MBlk K k) (K^2))
  have h1' : (∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p)) =
      ∑ p ∈ band (L1Blk K), pick (MBlk K k) (L1Blk K) p :=
    sumC (pick (MBlk K k) (L1Blk K))
  refine ⟨h01,?_,?_,?_,?_,?_,(M_bounds hK).1,(M_bounds hK).2,hpt⟩
  · rw [h0']; linarith
  · rw [h0']; linarith
  · rw [h1']; linarith
  · rw [h1']; linarith
  · rw [Fintype.sum_sum_type,h0',h1']; linarith
end Quarter
