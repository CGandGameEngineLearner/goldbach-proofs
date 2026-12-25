import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly4
import Conjectures.TriangleLogSaving.Bn02.AssemblyHelpers
import Conjectures.TriangleLogSaving.Bn02.AssemblyAnalytic

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

private lemma block_seq_exists (hRH : RiemannHypothesis) :
    ∃ f : ℕ → NonDepBlock, ∀ k : ℕ, BlockGood f k := by
  let dummy : NonDepBlock := ⟨0, 0, 0, fun _ => false, ∅, fun _ => 0, fun _ => 0, 0⟩
  let step : (k : ℕ) → { f : ℕ → NonDepBlock // ∀ i < k, BlockGood f i } →
      { f : ℕ → NonDepBlock // ∀ i < k + 1, BlockGood f i } := fun k ⟨f, hf⟩ =>
    let hav : ∀ L, 2 * k + 2 ≤ L → ((Finset.Icc L (L + 2 * k + 1)).filter (avoidOf f k)).card ≤ k :=
      fun _ hL => avoidOf_card_le hf hL
    let bd := Classical.choice (single_block_exists hRH k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k) hav)
    let f' : ℕ → NonDepBlock := fun i =>
      if i = k then ⟨bd.K, bd.ε, bd.δ, bd.ω, bd.p0_s, bd.m_tail, bd.L_blk, bd.η_blk⟩ else f i
    ⟨f', fun i hi => by
      by_cases hik : i = k
      · subst hik; exact blockGood_update bd
      · exact blockGood_congr (fun r hr => by change f r = if r = k then _ else f r; rw [ite_eq_right (show r ≠ k by omega)]) (hf i (by omega))⟩
  let seq : (k : ℕ) → { f : ℕ → NonDepBlock // ∀ i < k, BlockGood f i } :=
    Nat.rec ⟨fun _ => dummy, fun _ h => absurd h (Nat.not_lt_zero _)⟩ step
  have hagree : ∀ (k m i : ℕ), i < k → k ≤ m → (seq k).1 i = (seq m).1 i := by
    intro k m i hi hkm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : k = m + 1
      · subst h; rfl
      · have heq := ih (by omega)
        rw [heq]; change (seq m).1 i = if i = m then _ else (seq m).1 i
        rw [ite_eq_right (by omega)]
  let F : ℕ → NonDepBlock := fun k => (seq (k + 1)).1 k
  refine ⟨F, fun k => blockGood_congr (fun r hr => (hagree (r + 1) (k + 1) r (by omega) (by omega)).symm) ((seq (k + 1)).2 k (by omega))⟩

set_option maxHeartbeats 2400000 in
/-- Complete conditional proof of `Conjectures.TriangleLogSaving.Bn02` from `RiemannHypothesis`. -/
theorem bn02_of_rh (hRH : RiemannHypothesis) : Bn02Statement := by
  obtain ⟨f, hf⟩ := block_seq_exists hRH
  let bd : (k : ℕ) → BlockData k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k) :=
    fun k => Classical.choose (hf k)
  have hfk : ∀ k, f k = ⟨(bd k).K, (bd k).ε, (bd k).δ, (bd k).ω, (bd k).p0_s, (bd k).m_tail, (bd k).L_blk, (bd k).η_blk⟩ :=
    fun k => Classical.choose_spec (hf k)
  let hBlk : ℕ → ArithmeticFunction ℝ := fun k => hBlkOf (f k)
  let gPref : ℕ → ArithmeticFunction ℝ := fun M => ∏ k ∈ Finset.range M, hBlk k
  let Xcut : ℕ → ℕ := fun k => ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ - 1
  -- Basic monotonicity & growth of `Xcut` and `(bd k).K`
  have hK_ge_max : ∀ k, max 2 k ≤ 9 * (bd k).K ^ 2 := fun k => (bd k).hprev_le
  have hK_exp : ∀ k, Real.exp 20000 ≤ ((bd k).K : ℝ) := fun k => (bd k).hK_exp
  have hN_ge : ∀ k, (10000 : ℝ) ≤ ((bd k).K : ℝ) := fun k => (aBox_bounds (hK_exp k)).hK_ge
  have hX_ge_8 : ∀ k, 8 ≤ (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) := fun k => by
    have hK := hN_ge k
    have hN45 : (bd k).K ≤ (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) := by
      have hp : ((bd k).K : ℝ) ^ (5 : ℕ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) ^ (4 : ℕ) := by
        push_cast; rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/5)
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by linarith),
        ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr; rw [Nat.cast_pow]; exact hr
    linarith
  have hgap : ∀ k, 9 * (bd k).K ^ 2 < ⌊(1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ := fun k => by
    have hg := (bd (k + 1)).hgap
    change 9 * (if k + 1 = 0 then 0 else (f k).K ^ 2) < _ at hg
    simpa [hfk k] using hg
  have hK_mono : ∀ {i k : ℕ}, i < k → 9 * (bd i).K ^ 2 < ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ := by
    intro i k hik
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : i = k
      · subst h; exact hgap i
      · have h1 := ih (by omega)
        have h2 : ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ ≤ 9 * (bd k).K ^ 2 := by
          have hle : (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ 9 * ((bd k).K ^ 2 : ℝ) := by
            have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
            have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
            rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) = (bd k).K ^ 2 by push_cast; rfl]
          exact Nat.floor_le_of_le (by exact_mod_cast hle)
        exact lt_trans (lt_of_lt_of_le h1 h2) (hgap k)
  have hX_unb : ∀ x : ℝ, ∃ k : ℕ, x < (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) := fun x => by
    let k : ℕ := ⌈max 1 x⌉₊ + 1
    refine ⟨k + 1, ?_⟩
    have hK_big : (k : ℝ) ≤ 9 * ((bd k).K ^ 2 : ℝ) := by exact_mod_cast (le_trans (le_max_right 2 k) (hK_ge_max k))
    have h1 : (9 * (bd k).K ^ 2 : ℝ) < (⌊(1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ : ℝ) := by
      exact_mod_cast hgap k
    have h2 : (⌊(1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ : ℝ) ≤
        (1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) := Nat.floor_le (by positivity)
    have h3 : max 1 x ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈max 1 x⌉₊ ≤ k))
    linarith [le_max_right 1 x]
  -- Define the modified prime set `P : ℕ → Bool`
  let P : ℕ → Bool := fun n =>
    decide ((n.Prime ∧ ¬∃ k, n ∈ negQ1Of (f k) ∪ (bd k).p0_s) ∨
            (¬n.Prime ∧ ∃ k, n ∈ posABOf (f k) ∨ ∃ j, (bd k).m_tail j = n))
  -- Membership bounds for block `k`
  have hposAB_bounds : ∀ k m, m ∈ posABOf (f k) →
      ¬m.Prime ∧ Odd m ∧ 2 * (bd k).K ^ 2 ≤ m ∧ m < 8 * (bd k).K ^ 2 := fun k m hm => by
    rw [posABOf, hfk k] at hm
    rcases Finset.mem_image.mp hm with ⟨ab, _, rfl⟩
    have ha := Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1
    have hb := Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2
    have haI := Finset.mem_Ico.mp ha.1; have hbI := Finset.mem_Ico.mp hb.1
    have hK : 10000 ≤ (bd k).K := (aBox_bounds (hK_exp k)).hK_10k
    refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
    · intro hpr; rcases hpr.eq_one_or_self_of_dvd ab.1.1 ⟨ab.1.2, rfl⟩ with h1 | h2
      · exact ha.2.ne_one h1
      · nlinarith [hb.2.one_lt]
    · exact (ha.2.odd_of_ne_two (by linarith [haI.1, hK])).mul (hb.2.odd_of_ne_two (by linarith [hbI.1, hK]))
  have hnegQ1_bounds : ∀ k m, m ∈ negQ1Of (f k) →
      m.Prime ∧ Odd m ∧ (bd k).K ^ 2 ≤ m ∧ m < 9 * (bd k).K ^ 2 := fun k m hm => by
    rw [negQ1Of, hfk k] at hm
    have hq := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    have hI := Finset.mem_Ico.mp hq.1
    dsimp only at hI hq
    have hab := aBox_bounds (hK_exp k)
    have hm_ge : (bd k).K ^ 2 ≤ m := by
      have : (((bd k).K ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := hab.hL1_ge_N.trans (by exact_mod_cast hI.1)
      exact_mod_cast this
    have hm_lt : m < 9 * (bd k).K ^ 2 := by
      have h1 : (m : ℝ) < (U1Blk (bd k).K : ℝ) := by exact_mod_cast hI.2
      have h2 : (U1Blk (bd k).K : ℝ) ≤ 9 * (((bd k).K ^ 2 : ℕ) : ℝ) := hab.hU1_hi
      have h3 : (m : ℝ) < ((9 * (bd k).K ^ 2 : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast h3
    exact ⟨hq.2, hq.2.odd_of_ne_two (by nlinarith [hab.hK_10k]), hm_ge, hm_lt⟩
  have hp0_bounds : ∀ k m, m ∈ (bd k).p0_s →
      m.Prime ∧ Odd m ∧ (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ (m : ℝ) ∧ m < (bd k).K ^ 2 := fun k m hm => by
    have ⟨hp, ho, hlo, _, hhi⟩ := (bd k).hp0_props m hm
    have hK2 : 100 ≤ (bd k).K ^ 2 := by nlinarith [(aBox_bounds (hK_exp k)).hK_10k]
    exact ⟨hp, ho, hlo, by omega⟩
  have hm_tail_bounds : ∀ k j, Even ((bd k).m_tail j) ∧ 4 ≤ (bd k).m_tail j ∧
      (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ ((bd k).m_tail j : ℝ) := fun k j => by
    have hge : (bd k).m_tail 0 ≤ (bd k).m_tail j := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => have := (bd k).hm_double j; omega
    exact ⟨(bd k).hm_props j |>.1, (bd k).hm_props j |>.2.1,
      (bd k).hm0_ge.trans (by exact_mod_cast hge)⟩
  -- Key agreement lemma: `∀ n ≤ X, gPref M n = dConv P X n` whenever `X < (1/8) * N_M^(4/5)`
  have hgPref_eq_dConv : ∀ (M X : ℕ), (X : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) →
      ∀ n ≤ X, gPref M n = dConv P X n := fun M X hXM => by
    let blkSet : ℕ → Finset ℕ := fun k =>
      (Finset.Icc 2 X).filter (fun m =>
        m ∈ negQ1Of (f k) ∪ (bd k).p0_s ∨ m ∈ posABOf (f k) ∨ ∃ j, (bd k).m_tail j = m)
    have hdisj : ∀ i k, i < M → k < M → i ≠ k → Disjoint (blkSet i) (blkSet k) := fun i k hi hk hne => by
      rw [Finset.disjoint_left]; intro m hmi hmk
      have hmi' := (Finset.mem_filter.mp hmi).2
      have hmk' := (Finset.mem_filter.mp hmk).2
      wlog hlt : i < k generalizing i k
      · exact this k i hk hi hne.symm hmk hmi hmk' hmi' (by omega)
      have hgap_ik := hK_mono hlt
      rcases hmi' with hm1 | hm2 | ⟨j1, hmj1⟩
      · have h_hi : m < 9 * (bd i).K ^ 2 := by
          rcases Finset.mem_union.mp hm1 with hq | hp0
          · exact (hnegQ1_bounds i m hq).2.2.2
          · have := (hp0_bounds i m hp0).2.2.2; omega
        have h_odd : Odd m := by
          rcases Finset.mem_union.mp hm1 with hq | hp0
          · exact (hnegQ1_bounds i m hq).2.1
          · exact (hp0_bounds i m hp0).2.1
        rcases hmk' with hm1' | hm2' | ⟨j2, hmj2⟩
        · have h_lo : (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ (m : ℝ) := by
            rcases Finset.mem_union.mp hm1' with hq | hp0
            · have h1 := (hnegQ1_bounds k m hq).2.2.1
              have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast h1]
            · exact (hp0_bounds k m hp0).2.2.1
          have : 9 * (bd i).K ^ 2 < m := lt_of_lt_of_le hgap_ik (Nat.floor_le_of_le h_lo)
          omega
        · have h_lo := (hposAB_bounds k m hm2').2.2.1
          have h_fl : ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ ≤ m := Nat.floor_le_of_le (by
            have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
            have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
            rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (by omega : (bd k).K ^ 2 ≤ m)])
          omega
        · exact (Nat.not_even_iff_odd.mpr h_odd) (hmj2 ▸ (hm_tail_bounds k j2).1)
      · have ⟨_, h_odd, _, h_hi⟩ := hposAB_bounds i m hm2
        rcases hmk' with hm1' | hm2' | ⟨j2, hmj2⟩
        · have h_lo : (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ (m : ℝ) := by
            rcases Finset.mem_union.mp hm1' with hq | hp0
            · have h1 := (hnegQ1_bounds k m hq).2.2.1
              have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast h1]
            · exact (hp0_bounds k m hp0).2.2.1
          have : 9 * (bd i).K ^ 2 < m := lt_of_lt_of_le hgap_ik (Nat.floor_le_of_le h_lo)
          omega
        · have h_lo := (hposAB_bounds k m hm2').2.2.1
          have h_fl : ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ ≤ m := Nat.floor_le_of_le (by
            have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
            have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
            rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (by omega : (bd k).K ^ 2 ≤ m)])
          omega
        · exact (Nat.not_even_iff_odd.mpr h_odd) (hmj2 ▸ (hm_tail_bounds k j2).1)
      · have h_ev := (hm_tail_bounds i j1).1
        rcases hmk' with hm1' | hm2' | ⟨j2, hmj2⟩
        · have h_odd : Odd m := by
            rcases Finset.mem_union.mp hm1' with hq | hp0
            · exact (hnegQ1_bounds k m hq).2.1
            · exact (hp0_bounds k m hp0).2.1
          exact (Nat.not_even_iff_odd.mpr h_odd) (hmj1 ▸ h_ev)
        · exact (Nat.not_even_iff_odd.mpr (hposAB_bounds k m hm2').2.1) (hmj1 ▸ h_ev)
        · have hnav := ((bd k).hm_props j2).2.2
          exact hnav ⟨i, hlt, j1, by rw [hfk i]; exact hmj1.trans hmj2.symm⟩
    have hprod_eq : ∀ n ≤ X, dConv P X n = (∏ k ∈ Finset.range M, ∏ m ∈ blkSet k, dFactorAF P m) n := fun n _ => by
      have hbi : dConv P X = ∏ m ∈ (Finset.range M).biUnion blkSet, dFactorAF P m := by
        unfold dConv; symm
        refine Finset.prod_subset (fun m hm => by
          rcases Finset.mem_biUnion.mp hm with ⟨k, _, hmk⟩; exact (Finset.mem_filter.mp hmk).1) ?_
        intro m hmI hmN
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hmI).1
        have hmX : (m : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) :=
          lt_of_le_of_lt (by exact_mod_cast (Finset.mem_Icc.mp hmI).2) hXM
        have hno : ∀ k, ¬(m ∈ negQ1Of (f k) ∪ (bd k).p0_s ∨ m ∈ posABOf (f k) ∨ ∃ j, (bd k).m_tail j = m) := fun k hk => by
          by_cases hkM : k < M
          · exact hmN (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkM, Finset.mem_filter.mpr ⟨hmI, hk⟩⟩)
          · push Not at hkM
            have hge_M : (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤
                (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) := by
              by_cases heq : k = M
              · subst heq; exact le_rfl
              · have hg := hK_mono (by omega : M < k)
                have h1 : (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ 9 * ((bd M).K ^ 2 : ℝ) := by
                  have hN1 : (1 : ℝ) ≤ (((bd M).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp M)).hN_ge1
                  have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
                  rw [Real.rpow_one] at this; linarith [show (((bd M).K ^ 2 : ℕ) : ℝ) = (bd M).K ^ 2 by push_cast; rfl]
                have h2 : (9 * (bd M).K ^ 2 : ℝ) < (⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ : ℝ) := by
                  exact_mod_cast hg
                linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5))]
            rcases hk with h1 | h2 | ⟨j, hmj⟩
            · rcases Finset.mem_union.mp h1 with hq | hp0
              · have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
                have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
                rw [Real.rpow_one] at this
                linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (hnegQ1_bounds k m hq).2.2.1]
              · linarith [(hp0_bounds k m hp0).2.2.1]
            · have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this
              linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (by linarith [(hposAB_bounds k m h2).2.2.1] : (bd k).K ^ 2 ≤ m)]
            · linarith [hmj ▸ (hm_tail_bounds k j).2.2]
        unfold dFactorAF; dsimp only [P]
        by_cases hpr : m.Prime
        · have hne : ¬∃ k, m ∈ negQ1Of (f k) ∪ (bd k).p0_s := fun ⟨k, hk⟩ => hno k (Or.inl hk)
          rw [ite_eq_left hpr, ite_eq_left (decide_eq_true (Or.inl ⟨hpr, hne⟩))]
        · have hne : ¬∃ k, m ∈ posABOf (f k) ∨ ∃ j, (bd k).m_tail j = m := fun ⟨k, hk⟩ => hno k (Or.inr hk)
          rw [ite_eq_right hpr, ite_eq_right (by rw [decide_eq_true_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hpr h1; exact hne h2])]
      rw [hbi, Finset.prod_biUnion (fun i hi k hk hne => hdisj i k (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) hne)]
    have hblk_match : ∀ k ∈ Finset.range M, ∀ n ≤ X, hBlk k n = (∏ m ∈ blkSet k, dFactorAF P m) n := fun k _ n hnX => by
      -- Express `hBlk k` as `(∏_{m ∈ negQ1 ∪ p0_s} muAF m) * (∏_{m ∈ posAB} geoAF m) * hTail m_tail`
      let S_neg := (negQ1Of (f k) ∪ (bd k).p0_s).filter (fun m => m ≤ X)
      let S_pos := (posABOf (f k)).filter (fun m => m ≤ X)
      let S_tail := (Finset.Icc 2 X).filter (fun m => ∃ j, (bd k).m_tail j = m)
      have hp0_eq : (f k).p0_s = (bd k).p0_s := congrArg NonDepBlock.p0_s (hfk k)
      have hmt_eq : (f k).m_tail = (bd k).m_tail := congrArg NonDepBlock.m_tail (hfk k)
      have hdisj_neg : Disjoint (negQ1Of (f k)) (f k).p0_s := by
        rw [hp0_eq]; exact Finset.disjoint_left.mpr fun m h1 h2 => by
          have := (hnegQ1_bounds k m h1).2.2.1; have := (hp0_bounds k m h2).2.2.2; omega
      have hblk_eq : hBlk k = (∏ m ∈ posABOf (f k), geoAF m) *
          (∏ m ∈ negQ1Of (f k) ∪ (bd k).p0_s, muAF m) * hTail (bd k).m_tail := by
        have h := hBlkOf_eq_of_disj (f k) hdisj_neg
        rwa [hp0_eq, hmt_eq] at h
      have hconv_eq : ∀ (a1 a2 b1 b2 : ArithmeticFunction ℝ),
          (∀ m ≤ X, a1 m = a2 m) → (∀ m ≤ X, b1 m = b2 m) →
          ∀ m ≤ X, (a1 * b1) m = (a2 * b2) m := fun a1 a2 b1 b2 ha hb m hmX => by
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp1 : p.1 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.2, hmul.symm⟩) hmX
        have hp2 : p.2 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.1, by linarith⟩) hmX
        rw [ha p.1 hp1, hb p.2 hp2]
      have hprod_trim : ∀ (S : Finset ℕ) (fn : ℕ → ArithmeticFunction ℝ),
          (∀ m ∈ S, 2 ≤ m ∧ fn m 1 = 1 ∧ ∀ t, 2 ≤ t → t < m → fn m t = 0) →
          ∀ t ≤ X, (∏ m ∈ S, fn m) t = (∏ m ∈ S.filter (fun m => m ≤ X), fn m) t := fun S fn hfn t htX => by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun m => m ≤ X)]
        have hgt_inv : ∀ U : Finset ℕ, (∀ m ∈ U, m ∈ S ∧ ¬m ≤ X) →
            (∏ m ∈ U, fn m) 1 = 1 ∧ ∀ r, 2 ≤ r → r ≤ X → (∏ m ∈ U, fn m) r = 0 := by
          intro U hU
          induction U using Finset.induction_on with
          | empty => exact ⟨by simp, fun r hr _ => ArithmeticFunction.one_apply_ne (by omega)⟩
          | @insert a U ha ih =>
            have ha' := hU a (Finset.mem_insert_self a U)
            have hih := ih fun m hm => hU m (Finset.mem_insert_of_mem hm)
            have hfa := hfn a ha'.1
            have hgt : X < a := not_le.mp ha'.2
            refine ⟨?_, ?_⟩
            · rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
                hfa.2.1, hih.1, mul_one]
            · intro r hr2 hrX
              rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
              refine Finset.sum_eq_zero fun p hp => ?_
              have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
              have hp1_le : p.1 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.2, hmul.symm⟩) hrX
              by_cases h1 : p.1 = 1
              · rw [h1, one_mul] at hmul; rw [hmul, hih.2 r hr2 hrX, mul_zero]
              · have hp1_pos : p.1 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, zero_mul])
                rw [hfa.2.2 p.1 (by omega) (by omega), zero_mul]
        have hgt_res := hgt_inv (S.filter (fun m => ¬m ≤ X)) (fun m hm => Finset.mem_filter.mp hm)
        exact af_eq_of_prod_gt hgt_res.1 hgt_res.2 htX
      have hpos_trim : ∀ t ≤ X, (∏ m ∈ posABOf (f k), geoAF m) t = (∏ m ∈ S_pos, geoAF m) t :=
        hprod_trim (posABOf (f k)) geoAF fun m hm => by
          have hm2 : 2 ≤ m := by have := (hposAB_bounds k m hm).2.2.1; have := (aBox_bounds (hK_exp k)).hK_10k; nlinarith
          exact ⟨hm2, by simp [geoAF_apply], fun r hr2 hrm => by
            rw [geoAF_apply, ite_eq_right]; rintro ⟨_, j, hj⟩
            have hj1 : 1 ≤ j := by
              by_contra h0; push Not at h0; have : j = 0 := by omega
              subst this; simp at hj; omega
            have hge : m ≤ m ^ j := by simpa using Nat.pow_le_pow_right (by omega : 0 < m) hj1
            omega⟩
      have hneg_trim : ∀ t ≤ X, (∏ m ∈ negQ1Of (f k) ∪ (bd k).p0_s, muAF m) t = (∏ m ∈ S_neg, muAF m) t :=
        hprod_trim (negQ1Of (f k) ∪ (bd k).p0_s) muAF fun m hm => by
          have hm2 : 2 ≤ m := by
            rcases Finset.mem_union.mp hm with hq | hp0
            · exact (hnegQ1_bounds k m hq).1.two_le
            · exact (hp0_bounds k m hp0).1.two_le
          exact ⟨hm2, by rw [muAF_apply m 1 one_ne_zero]; simp, fun r hr2 hrm => by
            rw [muAF_apply m r (by omega)]; simp [show r ≠ 1 by omega, show r ≠ m by omega]⟩
      have htail_trim : ∀ t ≤ X, hTail (bd k).m_tail t = (∏ m ∈ S_tail, geoAF m) t := fun t htX => by
        have hm_mono : ∀ j, (bd k).m_tail j < (bd k).m_tail (j + 1) := fun j => by
          have := (bd k).hm_double j; have := (hm_tail_bounds k j).2.1; omega
        have hm_ge_j : ∀ j, j ≤ (bd k).m_tail j := fun j => by
          induction j with
          | zero => exact Nat.zero_le _
          | succ j ih => have := hm_mono j; omega
        have htp := hTail_eq_tailProd hm_mono (by have := (hm_tail_bounds k 0).2.1; omega)
          (K := X + 1) (n := t) (by have := hm_ge_j (X + 1); omega)
        rw [htp, tailProd]
        let J := (Finset.range (X + 1)).filter (fun j => (bd k).m_tail j ≤ X)
        have h1 : (∏ j ∈ Finset.range (X + 1), geoAF ((bd k).m_tail j)) t =
            (∏ j ∈ J, geoAF ((bd k).m_tail j)) t := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (X + 1)) (fun j => (bd k).m_tail j ≤ X)]
          have hgt_inv : ∀ U : Finset ℕ, (∀ j ∈ U, ¬(bd k).m_tail j ≤ X) →
              (∏ j ∈ U, geoAF ((bd k).m_tail j)) 1 = 1 ∧ ∀ r, 2 ≤ r → r ≤ X → (∏ j ∈ U, geoAF ((bd k).m_tail j)) r = 0 := by
            intro U hU
            induction U using Finset.induction_on with
            | empty => exact ⟨by simp, fun r hr _ => ArithmeticFunction.one_apply_ne (by omega)⟩
            | @insert a U ha ih =>
              have hgt : X < (bd k).m_tail a := not_le.mp (hU a (Finset.mem_insert_self a U))
              have hih := ih fun j hj => hU j (Finset.mem_insert_of_mem hj)
              refine ⟨?_, ?_⟩
              · rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
                  show geoAF ((bd k).m_tail a) 1 = 1 by simp [geoAF_apply], hih.1, mul_one]
              · intro r hr2 hrX
                rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
                refine Finset.sum_eq_zero fun p hp => ?_
                have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
                have hp1_le : p.1 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.2, hmul.symm⟩) hrX
                by_cases h1 : p.1 = 1
                · rw [h1, one_mul] at hmul; rw [hmul, hih.2 r hr2 hrX, mul_zero]
                · have hz : geoAF ((bd k).m_tail a) p.1 = 0 := by
                    rw [geoAF_apply, ite_eq_right]; rintro ⟨_, j, hj⟩
                    have hj1 : 1 ≤ j := by
                      by_contra h0; push Not at h0; have : j = 0 := by omega
                      subst this; simp at hj; omega
                    have hge : (bd k).m_tail a ≤ (bd k).m_tail a ^ j := by
                      simpa using Nat.pow_le_pow_right (by have := (hm_tail_bounds k a).2.1; omega) hj1
                    omega
                  rw [hz, zero_mul]
          have hgt_res := hgt_inv ((Finset.range (X + 1)).filter (fun j => ¬(bd k).m_tail j ≤ X))
            (fun j hj => (Finset.mem_filter.mp hj).2)
          exact af_eq_of_prod_gt hgt_res.1 hgt_res.2 htX
        rw [h1]
        have himg : S_tail = J.image (bd k).m_tail := by
          ext m; simp only [S_tail, J, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨_, hmX⟩, j, rfl⟩; exact ⟨j, ⟨by have := hm_ge_j j; omega, hmX⟩, rfl⟩
          · rintro ⟨j, ⟨_, hmj⟩, rfl⟩; exact ⟨⟨by have := (hm_tail_bounds k j).2.1; omega, hmj⟩, j, rfl⟩
        have hinj : ∀ j1 j2, (bd k).m_tail j1 = (bd k).m_tail j2 → j1 = j2 :=
          StrictMono.injective (strictMono_nat_of_lt_succ hm_mono)
        rw [himg, Finset.prod_image (fun j1 _ j2 _ h => hinj j1 j2 h)]
      rw [hblk_eq]
      have hLHS_eq := hconv_eq _ _ _ _ (hconv_eq _ _ _ _ hpos_trim hneg_trim) htail_trim n hnX
      rw [hLHS_eq]
      have hd1 : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun m h1 h2 => by
        have hnp := (hposAB_bounds k m (Finset.mem_filter.mp h1).1).1
        have hp : m.Prime := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h2).1 with hq | hp0
          · exact (hnegQ1_bounds k m hq).1
          · exact (hp0_bounds k m hp0).1
        exact hnp hp
      have hd2 : Disjoint (S_pos ∪ S_neg) S_tail := Finset.disjoint_left.mpr fun m h1 h2 => by
        rcases (Finset.mem_filter.mp h2).2 with ⟨j, hmj⟩
        have h_ev := hmj ▸ (hm_tail_bounds k j).1
        have h_odd : Odd m := by
          rcases Finset.mem_union.mp h1 with hp | hn
          · exact (hposAB_bounds k m (Finset.mem_filter.mp hp).1).2.1
          · rcases Finset.mem_union.mp (Finset.mem_filter.mp hn).1 with hq | hp0
            · exact (hnegQ1_bounds k m hq).2.1
            · exact (hp0_bounds k m hp0).2.1
        exact (Nat.not_even_iff_odd.mpr h_odd) h_ev
      have hbun : blkSet k = S_pos ∪ S_neg ∪ S_tail := by
        ext m; simp only [blkSet, S_pos, S_neg, S_tail, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        constructor
        · rintro ⟨⟨hm2, hmX⟩, h⟩
          rcases h with h1 | h2 | h3
          · exact Or.inl (Or.inr ⟨h1, hmX⟩)
          · exact Or.inl (Or.inl ⟨h2, hmX⟩)
          · exact Or.inr ⟨⟨hm2, hmX⟩, h3⟩
        · rintro ((⟨h2, hmX⟩ | ⟨h1, hmX⟩) | ⟨hI, h3⟩)
          · have hm2 : 2 ≤ m := by have := (hposAB_bounds k m h2).2.2.1; have := (aBox_bounds (hK_exp k)).hK_10k; nlinarith
            exact ⟨⟨hm2, hmX⟩, Or.inr (Or.inl h2)⟩
          · have hm2 : 2 ≤ m := by
              rcases h1 with hq | hp0
              · exact (hnegQ1_bounds k m hq).1.two_le
              · exact (hp0_bounds k m hp0).1.two_le
            exact ⟨⟨hm2, hmX⟩, Or.inl h1⟩
          · exact ⟨hI, Or.inr (Or.inr h3)⟩
      congr 1; rw [hbun, Finset.prod_union hd2, Finset.prod_union hd1]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun m hm => ?_
          have ⟨hnp, _, _, _⟩ := hposAB_bounds k m (Finset.mem_filter.mp hm).1
          unfold dFactorAF; dsimp only [P]
          rw [ite_eq_right hnp, ite_eq_left (decide_eq_true (Or.inr ⟨hnp, k, Or.inl (Finset.mem_filter.mp hm).1⟩))]
        · refine Finset.prod_congr rfl fun m hm => ?_
          have hpr : m.Prime := by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hm).1 with hq | hp0
            · exact (hnegQ1_bounds k m hq).1
            · exact (hp0_bounds k m hp0).1
          unfold dFactorAF; dsimp only [P]
          rw [ite_eq_left hpr, ite_eq_right (by
            rw [decide_eq_true_iff]; rintro (⟨_, hne⟩ | ⟨hnp, _⟩)
            · exact hne ⟨k, (Finset.mem_filter.mp hm).1⟩
            · exact hnp hpr)]
      · refine Finset.prod_congr rfl fun m hm => ?_
        rcases (Finset.mem_filter.mp hm).2 with ⟨j, hmj⟩
        have hnp : ¬m.Prime := fun hpr => by
          have := (hm_tail_bounds k j).2.1; have hev := hmj ▸ (hm_tail_bounds k j).1
          have h2 : m = 2 := (Nat.Prime.even_iff hpr).mp hev; omega
        unfold dFactorAF; dsimp only [P]
        rw [ite_eq_right hnp, ite_eq_left (decide_eq_true (Or.inr ⟨hnp, k, Or.inr ⟨j, hmj⟩⟩))]
    intro n hnX; rw [hprod_eq n hnX]
    have hprod_congr : ∀ (S : Finset ℕ) (a b : ℕ → ArithmeticFunction ℝ),
        (∀ k ∈ S, ∀ t ≤ X, a k t = b k t) → ∀ t ≤ X, (∏ k ∈ S, a k) t = (∏ k ∈ S, b k) t := fun S a b hab => by
      induction S using Finset.induction_on with
      | empty => intro t _; rfl
      | @insert k U hk ih =>
        intro t htX; rw [Finset.prod_insert hk, Finset.prod_insert hk, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp1 : p.1 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.2, hmul.symm⟩) htX
        have hp2 : p.2 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.1, by linarith⟩) htX
        rw [hab k (Finset.mem_insert_self k U) p.1 hp1, ih (fun r hr => hab r (Finset.mem_insert_of_mem hr)) p.2 hp2]
    exact hprod_congr (Finset.range M) hBlk (fun k => ∏ m ∈ blkSet k, dFactorAF P m) hblk_match n hnX
  -- 1. Prove `regular P (1/5) 2`
  have hB1_bd : ∀ M : ℕ, Summable (fun n : ℕ => |gPref M n| / (n : ℝ) ^ ((1:ℝ)/5)) ∧
      ∑' n : ℕ, |gPref M n| / (n : ℝ) ^ ((1:ℝ)/5) ≤ B1PrevOf f M := fun M => by
    induction M with
    | zero =>
      have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → |((1 : ArithmeticFunction ℝ) n)| / (n : ℝ) ^ ((1:ℝ)/5) = 0 :=
        fun n hn => by simp only [Finset.mem_singleton] at hn; rw [ArithmeticFunction.one_apply_ne hn]; simp
      exact ⟨summable_of_ne_finset_zero hsupp, by
        rw [show gPref 0 = 1 from rfl, tsum_eq_sum hsupp]; simp [B1PrevOf]⟩
    | succ M ih =>
      rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M]
      have hM_s : Summable (fun n : ℕ => |hBlk M n| / (n : ℝ) ^ ((1:ℝ)/5)) := by
        dsimp only [hBlk, hBlkOf]; rw [hfk M]; exact (bd M).hblk_L1_sum
      have ⟨hs, hbd⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1/5) ih.1 hM_s
      refine ⟨hs, hbd.trans ?_⟩
      unfold B1PrevOf; rw [Finset.prod_range_succ]
      exact mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ => by positivity)
  have hA_pref_bd : ∀ (M : ℕ) (x : ℝ), 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gPref M n * (⌊x / (n : ℝ)⌋₊ : ℝ)) - x| ≤
        (1 + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) * x ^ ((1:ℝ)/5) := fun M => by
    induction M with
    | zero =>
      intro x hx
      have hmem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hx⟩
      have heq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gPref 0 n * (⌊x / (n : ℝ)⌋₊ : ℝ) = (⌊x⌋₊ : ℝ) := by
        rw [Finset.sum_eq_single 1 (fun n _ hn => by
          change (1 : ArithmeticFunction ℝ) n * _ = 0; rw [ArithmeticFunction.one_apply_ne hn, zero_mul])
          (fun h => absurd hmem h)]
        change (1 : ArithmeticFunction ℝ) 1 * _ = _; simp
      rw [heq, Finset.range_zero, Finset.sum_empty, add_zero, one_mul]
      simpa using abs_floor_sub_le_rpow (by linarith : 0 ≤ x)
    | succ M ih =>
      intro x hx
      have hB1M : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |gPref M d| / (d : ℝ) ^ ((1:ℝ)/5) ≤ max 1 (B1PrevOf f M) :=
        ((hB1_bd M).1.sum_le_tsum _ fun _ _ => by positivity).trans ((hB1_bd M).2.trans (le_max_right 1 _))
      have h2_err : ∀ y : ℝ, 1 ≤ y →
          |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, hBlk M m * (⌊y / (m : ℝ)⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)| ≤ (bd M).η_blk * y ^ ((1:ℝ)/5) := by
        intro y hy; dsimp only [hBlk, hBlkOf]; rw [hfk M]; exact (bd M).hblk_floor_err y hy
      have hstep := decouple_step hx (bd M).hη_nn (by norm_num : (0:ℝ) ≤ 1/5) hB1M h2_err
      rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M]
      have htri := abs_add_le
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gPref M * hBlk M) n * (⌊x / (n : ℝ)⌋₊ : ℝ)) -
          (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, gPref M d * (⌊x / (d : ℝ)⌋₊ : ℝ)))
        ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, gPref M d * (⌊x / (d : ℝ)⌋₊ : ℝ)) - x)
      rw [sub_add_sub_cancel] at htri
      rw [Finset.sum_range_succ]
      have hsm := (bd M).hη_small
      have hih := ih x hx
      calc _ ≤ (bd M).η_blk * max 1 (B1PrevOf f M) * x ^ ((1:ℝ)/5) +
              (1 + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) * x ^ ((1:ℝ)/5) := by linarith
        _ ≤ (1 / 2 : ℝ) ^ (M + 2) * x ^ ((1:ℝ)/5) +
              (1 + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) * x ^ ((1:ℝ)/5) := by gcongr
        _ = _ := by ring
  have hA_bd : ∀ x : ℝ, 1 ≤ x → |A P x - x| ≤ 2 * x ^ ((1:ℝ)/5) := fun x hx => by
    obtain ⟨M, hM⟩ := hX_unb x
    let X : ℕ := ⌊x⌋₊
    have hXM : (X : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) :=
      lt_of_le_of_lt (Nat.floor_le (by linarith)) hM
    have hA_eq := A_eq_sum_floor P (X := X) (h := gPref M)
      (fun m hm => hgPref_eq_dConv M X hXM m (Finset.mem_Icc.mp hm).2) (x := x) (by exact_mod_cast Nat.lt_floor_add_one x)
    rw [hA_eq]
    refine (hA_pref_bd M x hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hgeom : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := by
      have h1 : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
        show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) by ring]
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) M]
    linarith
  have hreg : regular P (1 / 5) 2 := reg_of_A_bd P hA_bd
  have hF_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ (F P) s := fun s hs => (hreg.2.2.2 s hs).2.1
  -- 2. Prove `same P (1/5)` via `H_all` and the identity theorem
  let H_tail_blk : ℕ → ℂ → ℂ := fun i0 z => Complex.exp (∑' k : ℕ, (bd (i0 + k)).L_blk z)
  have hH_tail_an : ∀ (i0 : ℕ) (z : ℂ),
      1 / 5 + 1 / ((i0 : ℝ) + 10) < z.re → z.re < (i0 : ℝ) + 2 → |z.im| < (i0 : ℝ) + 2 →
      AnalyticAt ℂ (H_tail_blk i0) z ∧ H_tail_blk i0 z ≠ 0 := fun i0 z hz1 hz2 hz3 => by
    let U : Set ℂ := {w : ℂ | 1 / 5 + 1 / ((i0 : ℝ) + 10) < w.re} ∩
      ({w : ℂ | w.re < (i0 : ℝ) + 2} ∩ {w : ℂ | |w.im| < (i0 : ℝ) + 2})
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hzU : z ∈ U := ⟨hz1, hz2, hz3⟩
    have hterm_box : ∀ (k : ℕ) (w : ℂ), w ∈ U →
        AnalyticAt ℂ (bd (i0 + k)).L_blk w ∧ ‖(bd (i0 + k)).L_blk w‖ ≤ (1 / 2 : ℝ) ^ (i0 + k + 2) :=
      fun k w hw => by
        have hδ_le : (bd (i0 + k)).δ ≤ 1 / ((i0 : ℝ) + 10) := by
          rw [(bd (i0 + k)).hδ]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
        exact (bd (i0 + k)).hblk_L_box w
          (by linarith [show 1 / 5 + 1 / ((i0 : ℝ) + 10) < w.re from hw.1])
          (by push_cast; linarith [show w.re < (i0 : ℝ) + 2 from hw.2.1])
          (by push_cast; linarith [show |w.im| < (i0 : ℝ) + 2 from hw.2.2])
    have hunif : TendstoUniformlyOn (fun n w => ∑ k ∈ Finset.range n, (bd (i0 + k)).L_blk w)
        (fun w => ∑' k : ℕ, (bd (i0 + k)).L_blk w) atTop U :=
      tendstoUniformlyOn_tsum_nat (u := fun k => (1 / 2 : ℝ) ^ (i0 + k + 2))
        (by
          have : (fun k : ℕ => (1 / 2 : ℝ) ^ (i0 + k + 2)) = fun k => (1 / 2 : ℝ) ^ (i0 + 2) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [← pow_add]; congr 1; omega
          rw [this]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        (fun k w hw => (hterm_box k w hw).2)
    have hdiff_sum : DifferentiableOn ℂ (fun w => ∑' k : ℕ, (bd (i0 + k)).L_blk w) U :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Filter.Eventually.of_forall fun n => DifferentiableOn.fun_sum fun k _ w hw =>
          ((hterm_box k w hw).1.differentiableAt).differentiableWithinAt) hU_open
    have han_sum : AnalyticAt ℂ (fun w => ∑' k : ℕ, (bd (i0 + k)).L_blk w) z :=
      (hdiff_sum.analyticOnNhd hU_open) z hzU
    exact ⟨han_sum.cexp, Complex.exp_ne_zero _⟩
  let i0Of : ℂ → ℕ := fun s => ⌈max (1 / (s.re - 1 / 5)) (max s.re |s.im|)⌉₊ + 1
  let H_all : ℂ → ℂ := fun s =>
    (∏ k ∈ Finset.range (i0Of s), Complex.exp ((bd k).L_blk s)) * H_tail_blk (i0Of s) s
  have hH_indep : ∀ (s : ℂ) (m : ℕ), 1 / 5 < s.re → i0Of s ≤ m →
      H_all s = (∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk s)) * H_tail_blk m s := fun s m hs hm => by
    have hbox : ∀ k, i0Of s ≤ k → ‖(bd k).L_blk s‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k hk => by
      have hi0 := Nat.le_ceil (max (1 / (s.re - 1 / 5)) (max s.re |s.im|))
      have hk' : ⌈max (1 / (s.re - 1 / 5)) (max s.re |s.im|)⌉₊ ≤ k := by dsimp only [i0Of] at hk; omega
      have h1 : 1 / (s.re - 1 / 5) ≤ (k : ℝ) := (le_max_left _ _).trans (hi0.trans (by exact_mod_cast hk'))
      have h2 : s.re ≤ (k : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
      have h3 : |s.im| ≤ (k : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
      have hδ : (bd k).δ < s.re - 1 / 5 := by
        rw [(bd k).hδ]
        have hpos : 0 < s.re - 1 / 5 := by linarith
        have hk1 : 1 / (s.re - 1 / 5) < (k : ℝ) + 10 := by linarith
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hk1; linarith
      exact ((bd k).hblk_L_box s (by linarith) (by linarith) (by linarith)).2
    have hs_tail : Summable (fun k : ℕ => (bd (i0Of s + k)).L_blk s) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (i0Of s + 2) * (1 / 2 : ℝ) ^ k)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => ?_
      refine (hbox (i0Of s + k) (by omega)).trans_eq ?_
      rw [← pow_add]; congr 1; omega
    have hsplit := hs_tail.sum_add_tsum_nat_add (m - i0Of s)
    have htail_eq : ∑' k : ℕ, (bd (i0Of s + (k + (m - i0Of s)))).L_blk s = ∑' k : ℕ, (bd (m + k)).L_blk s :=
      tsum_congr fun k => by rw [show i0Of s + (k + (m - i0Of s)) = m + k by omega]
    rw [htail_eq] at hsplit
    dsimp only [H_all, H_tail_blk]; rw [← hsplit, Complex.exp_add, Complex.exp_sum, ← mul_assoc]
    congr 1
    have hprod_eq : ∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk s) =
        (∏ k ∈ Finset.range (i0Of s), Complex.exp ((bd k).L_blk s)) *
        (∏ k ∈ Finset.range (m - i0Of s), Complex.exp ((bd (i0Of s + k)).L_blk s)) := by
      conv_lhs => rw [show m = i0Of s + (m - i0Of s) by omega]
      rw [Finset.prod_range_add]
    exact hprod_eq.symm
  have hH_an_nz : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ H_all s ∧ H_all s ≠ 0 := fun s hs => by
    let m : ℕ := i0Of s
    let U : Set ℂ := {w : ℂ | 1 / 5 + 1 / ((m : ℝ) + 10) < w.re} ∩
      ({w : ℂ | w.re < (m : ℝ) + 2} ∩ {w : ℂ | |w.im| < (m : ℝ) + 2})
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hsU : s ∈ U := by
      have hi0 := Nat.le_ceil (max (1 / (s.re - 1 / 5)) (max s.re |s.im|))
      have hm_eq : (m : ℝ) = (⌈max (1 / (s.re - 1 / 5)) (max s.re |s.im|)⌉₊ : ℝ) + 1 := by dsimp only [m, i0Of]; push_cast; ring
      have h1 : 1 / (s.re - 1 / 5) < (m : ℝ) + 10 := by linarith [(le_max_left _ _).trans hi0]
      have h2 : s.re < (m : ℝ) + 2 := by linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hi0]
      have h3 : |s.im| < (m : ℝ) + 2 := by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hi0]
      refine ⟨?_, h2, h3⟩
      have hpos : 0 < s.re - 1 / 5 := by linarith
      have := (div_lt_iff₀ hpos).mp h1
      have : 1 / ((m : ℝ) + 10) < s.re - 1 / 5 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      change 1 / 5 + 1 / ((m : ℝ) + 10) < s.re
      linarith
    have hloc : H_all =ᶠ[𝓝 s] fun w => (∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk w)) * H_tail_blk m w := by
      filter_upwards [hU_open.mem_nhds hsU] with w hw
      have hw1 : 1 / 5 + 1 / ((m : ℝ) + 10) < w.re := hw.1
      have hw2 : w.re < (m : ℝ) + 2 := hw.2.1
      have hw3 : |w.im| < (m : ℝ) + 2 := hw.2.2
      have hw15 : 1 / 5 < w.re := by linarith [show 0 < 1 / ((m : ℝ) + 10) by positivity]
      let M := max m (i0Of w)
      have h1 := hH_indep w M hw15 (le_max_right _ _)
      have h2 : (∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk w)) * H_tail_blk m w =
          (∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk w)) * H_tail_blk M w := by
        have hbox : ∀ k, m ≤ k → ‖(bd k).L_blk w‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k hk => by
          have hδ : (bd k).δ ≤ 1 / ((m : ℝ) + 10) := by
            rw [(bd k).hδ]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast (by omega : m + 10 ≤ k + 10))
          exact ((bd k).hblk_L_box w (by linarith) (by linarith [show (m:ℝ) ≤ k by exact_mod_cast hk])
            (by linarith [show (m:ℝ) ≤ k by exact_mod_cast hk])).2
        have hs_tail : Summable (fun k : ℕ => (bd (m + k)).L_blk w) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ k)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => by
            refine (hbox (m + k) (by omega)).trans_eq ?_; rw [← pow_add]; congr 1; omega
        have hsplit := hs_tail.sum_add_tsum_nat_add (M - m)
        have hte : ∑' k : ℕ, (bd (m + (k + (M - m)))).L_blk w = ∑' k : ℕ, (bd (M + k)).L_blk w :=
          tsum_congr fun k => by rw [show m + (k + (M - m)) = M + k by omega]
        rw [hte] at hsplit
        dsimp only [H_tail_blk]; rw [← hsplit, Complex.exp_add, Complex.exp_sum, ← mul_assoc]
        congr 1; exact (by conv_lhs => rw [show M = m + (M - m) by omega]; rw [Finset.prod_range_add] :
          ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk w) = _).symm
      rw [h1, ← h2]
    have hfin_an : AnalyticAt ℂ (fun w => ∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk w)) s :=
      Finset.analyticAt_fun_prod _ fun k _ => ((bd k).hblk_LS s hs).2.2
    have ⟨ht_an, ht_nz⟩ := hH_tail_an m s hsU.1 hsU.2.1 hsU.2.2
    refine ⟨(hfin_an.mul ht_an).congr hloc.symm, ?_⟩
    rw [hloc.eq_of_nhds]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _) ht_nz
  -- Verify `F P s = Z s * H_all s` for `s.re > 2`, then extend to `s.re > 1/5`
  have hFP_eq_on_2 : ∀ s : ℂ, 2 < s.re → F P s = Z s * H_all s := fun s hs => by
    have ⟨hLS_d, hF_ab⟩ := abel_summation_F (by norm_num : (0:ℝ) < 2) hA_bd hs
    let gLim : ArithmeticFunction ℝ := ⟨fun n => dConv P n n, by simp [dConv]⟩
    have hgLim_eq : ∀ (M n : ℕ), (n : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) →
        gPref M n = gLim n := fun M n hn => by
      change gPref M n = dConv P n n
      exact hgPref_eq_dConv M n hn n le_rfl
    have hLS_gPref : ∀ M : ℕ,
        LSeriesSummable (fun n => (gPref M n : ℂ)) s ∧
        LSeries (fun n => (gPref M n : ℂ)) s = ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk s) := fun M => by
      induction M with
      | zero =>
        have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → LSeries.term (fun n => ((1 : ArithmeticFunction ℝ) n : ℂ)) s n = 0 :=
          fun n hn => by
            simp only [Finset.mem_singleton] at hn
            by_cases hn0 : n = 0
            · subst hn0; simp [LSeries.term]
            · rw [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn]; simp
        exact ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans (by simp)⟩
      | succ M ih =>
        have hM_LS : LSeriesSummable (fun n => (hBlk M n : ℂ)) s ∧
            LSeries (fun n => (hBlk M n : ℂ)) s = Complex.exp ((bd M).L_blk s) := by
          dsimp only [hBlk, hBlkOf]; rw [hfk M]
          exact ⟨((bd M).hblk_LS s (by linarith)).1, ((bd M).hblk_LS s (by linarith)).2.1⟩
        have hconv : LSeries.convolution (fun n => (gPref M n : ℂ)) (fun n => (hBlk M n : ℂ)) =
            fun n => (gPref (M + 1) n : ℂ) := by
          ext n; rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M,
            ArithmeticFunction.mul_apply, LSeries.convolution_def]; push_cast; rfl
        exact ⟨by rw [← hconv]; exact ih.1.convolution hM_LS.1,
          by rw [← hconv, LSeries_convolution' ih.1 hM_LS.1, ih.2, hM_LS.2, Finset.prod_range_succ]⟩
    have hgPref_L1 : ∀ M : ℕ,
        Summable (fun n : ℕ => |gPref M n| / (n : ℝ)) ∧ ∑' n : ℕ, |gPref M n| / (n : ℝ) ≤ 3 := fun M => by
      have h1 : Summable (fun n : ℕ => |gPref M n| / (n : ℝ) ^ (1 : ℝ)) ∧
          ∑' n : ℕ, |gPref M n| / (n : ℝ) ^ (1 : ℝ) ≤ ∏ k ∈ Finset.range M, (1 + (1 / 2 : ℝ) ^ (k + 2)) := by
        induction M with
        | zero =>
          have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → |((1 : ArithmeticFunction ℝ) n)| / (n : ℝ) ^ (1:ℝ) = 0 :=
            fun n hn => by simp only [Finset.mem_singleton] at hn; rw [ArithmeticFunction.one_apply_ne hn]; simp
          exact ⟨summable_of_ne_finset_zero hsupp, by
            rw [show gPref 0 = 1 from rfl, tsum_eq_sum hsupp]; simp⟩
        | succ M ih =>
          rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M]
          have hM_s : Summable (fun n : ℕ => |hBlk M n| / (n : ℝ) ^ (1:ℝ)) := by
            have h5 : Summable (fun n : ℕ => |hBlk M n| / (n : ℝ) ^ ((1:ℝ)/5)) := by
              dsimp only [hBlk, hBlkOf]; rw [hfk M]; exact (bd M).hblk_L1_sum
            exact h5.of_nonneg_of_le (fun _ => by positivity) fun n => by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                  (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by norm_num))
          have hM_bd : ∑' n : ℕ, |hBlk M n| / (n : ℝ) ^ (1:ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (M + 2) := by
            have h := (bd M).hblk_L1_one
            have heq : ∀ n : ℕ, |hBlk M n| / (n : ℝ) ^ (1:ℝ) = |hBlkOf ⟨(bd M).K, (bd M).ε, (bd M).δ, (bd M).ω, (bd M).p0_s, (bd M).m_tail, (bd M).L_blk, (bd M).η_blk⟩ n| / (n : ℝ) := fun n => by
              dsimp only [hBlk]; rw [hfk M, Real.rpow_one]
            simp_rw [heq]; simpa only [hBlkOf, posABOf, one_div, inv_pow] using h
          have ⟨hs', hbd'⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1) ih.1 hM_s
          exact ⟨hs', hbd'.trans (by rw [Finset.prod_range_succ]; exact mul_le_mul ih.2 hM_bd (tsum_nonneg fun _ => by positivity) (by positivity))⟩
      have hprod_le3 : ∏ k ∈ Finset.range M, (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤ 3 := by
        calc _ ≤ Real.exp (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) := by
              rw [Real.exp_sum]; gcongr with e _; rw [add_comm]; exact Real.add_one_le_exp _
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
              have h1' : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
              rw [h1', geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),
                show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) by ring]
              nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) M])
          _ ≤ 3 := by
              have h := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
                Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
                div_one, abs_one] at h
              push_cast at h; linarith [(abs_le.mp h).2]
      exact ⟨by simpa [Real.rpow_one] using h1.1, by simpa [Real.rpow_one] using h1.2.trans hprod_le3⟩
    have hgLim_L1 : Summable (fun n : ℕ => |gLim n| / (n : ℝ)) ∧ ∑' n : ℕ, |gLim n| / (n : ℝ) ≤ 3 := by
      have hpart : ∀ R : ℕ, ∑ n ∈ Finset.range R, |gLim n| / (n : ℝ) ≤ 3 := fun R => by
        obtain ⟨M, hM⟩ := hX_unb (R : ℝ)
        have heq : ∑ n ∈ Finset.range R, |gLim n| / (n : ℝ) = ∑ n ∈ Finset.range R, |gPref M n| / (n : ℝ) :=
          Finset.sum_congr rfl fun n hn => by
            rw [hgLim_eq M n (lt_of_lt_of_le (by exact_mod_cast (Finset.mem_range.mp hn)) hM.le)]
        rw [heq]; exact ((hgPref_L1 M).1.sum_le_tsum _ fun _ _ => by positivity).trans (hgPref_L1 M).2
      have hs' := summable_of_sum_range_le (fun _ => by positivity) hpart
      exact ⟨hs', hs'.tsum_le_of_sum_range_le hpart⟩
    have hLS_gLim : LSeriesSummable (fun n => (gLim n : ℂ)) s := by
      refine (hgLim_L1.1.mul_left 1).of_norm_bounded fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term]
      · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        rw [one_mul, LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hnp
          (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by linarith : (1:ℝ) ≤ s.re))
    -- `d P = zeta * gLim` pointwise, hence `LSeries (d P) s = ζ(s) * LSeries gLim s`
    have hd_conv : LSeries.convolution (fun _ => (1 : ℂ)) (fun n => (gLim n : ℂ)) = fun n => (d P n : ℂ) := by
      ext n
      obtain ⟨M, hM⟩ := hX_unb (n : ℝ)
      have heq_d := d_eq_zeta_mul_dConv P (X := n) le_rfl
      have hLHS_r : (d P n : ℝ) = ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * gLim) n := by
        rw [heq_d, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp2 : p.2 ≤ n := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.1, by linarith⟩) le_rfl
        congr 1; change dConv P n p.2 = dConv P p.2 p.2
        rw [← hgPref_eq_dConv M n hM p.2 hp2, hgPref_eq_dConv M p.2 (lt_of_le_of_lt (by exact_mod_cast hp2) hM) p.2 le_rfl]
      rw [LSeries.convolution_def, ← Complex.ofReal_natCast, hLHS_r, ArithmeticFunction.mul_apply]
      push_cast; refine Finset.sum_congr rfl fun p hp => ?_
      have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp1 : p.1 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, zero_mul])
      rw [show ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1) = 1 by
        change (ArithmeticFunction.zeta p.1 : ℝ) = 1; simp [ArithmeticFunction.zeta_apply, hp1]]
      simp
    have hLS_zeta : LSeriesSummable (fun _ => (1 : ℂ)) s ∧ LSeries (fun _ => (1 : ℂ)) s = riemannZeta s := by
      refine ⟨by
        have h := Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)
        refine h.of_norm_bounded fun n => ?_
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · rw [LSeries.term_of_ne_zero hn0, norm_div, norm_one,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div, Real.rpow_neg (Nat.cast_nonneg _)], ?_⟩
      rw [zeta_eq_tsum_one_div_nat_cpow (by linarith : 1 < s.re)]
      unfold LSeries; refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term, Complex.zero_cpow (show s ≠ 0 by intro h; rw [h] at hs; simp at hs; linarith)]
      · rw [LSeries.term_of_ne_zero hn0]
    have hLS_prod : LSeries (fun n => (d P n : ℂ)) s = riemannZeta s * LSeries (fun n => (gLim n : ℂ)) s := by
      rw [← hd_conv, LSeries_convolution' hLS_zeta.1 hLS_gLim, hLS_zeta.2]
    -- `LSeries gLim s = H_all s` via `‖LSeries gPref M s - LSeries gLim s‖ ≤ 6 / R → 0`
    have hgLim_eq_H : LSeries (fun n => (gLim n : ℂ)) s = H_all s := by
      have htend_H : Tendsto (fun M => ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk s)) atTop (𝓝 (H_all s)) := by
        let i0 := i0Of s
        have hbox : ∀ k, i0 ≤ k → ‖(bd k).L_blk s‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k hk => by
          have hi0 := Nat.le_ceil (max (1 / (s.re - 1 / 5)) (max s.re |s.im|))
          have hk' : ⌈max (1 / (s.re - 1 / 5)) (max s.re |s.im|)⌉₊ ≤ k := by dsimp only [i0, i0Of] at hk; omega
          have h1 : 1 / (s.re - 1 / 5) ≤ (k : ℝ) := (le_max_left _ _).trans (hi0.trans (by exact_mod_cast hk'))
          have h2 : s.re ≤ (k : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
          have h3 : |s.im| ≤ (k : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
          have hδ : (bd k).δ < s.re - 1 / 5 := by
            rw [(bd k).hδ]; rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith : 0 < s.re - 1 / 5)).mp (by linarith : 1 / (s.re - 1 / 5) < (k : ℝ) + 10); linarith
          exact ((bd k).hblk_L_box s (by linarith) (by linarith) (by linarith)).2
        have hts : Summable (fun k : ℕ => (bd (i0 + k)).L_blk s) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (i0 + 2) * (1 / 2 : ℝ) ^ k)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => by
            refine (hbox (i0 + k) (by omega)).trans_eq ?_; rw [← pow_add]; congr 1; omega
        have ht1 : Tendsto (fun m => (∏ k ∈ Finset.range i0, Complex.exp ((bd k).L_blk s)) *
            Complex.exp (∑ k ∈ Finset.range m, (bd (i0 + k)).L_blk s)) atTop (𝓝 (H_all s)) :=
          (Complex.continuous_exp.tendsto _ |>.comp hts.hasSum.tendsto_sum_nat).const_mul _
        refine ht1.comp (tendsto_sub_atTop_nat i0) |>.congr' ?_
        filter_upwards [eventually_ge_atTop i0] with M hM
        dsimp only [Function.comp_apply]
        rw [Complex.exp_sum]
        have hpa := Finset.prod_range_add (fun k => Complex.exp ((bd k).L_blk s)) i0 (M - i0)
        rw [show i0 + (M - i0) = M by omega] at hpa
        exact hpa.symm
      have htend_L : Tendsto (fun M => ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk s)) atTop
          (𝓝 (LSeries (fun n => (gLim n : ℂ)) s)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let R : ℕ := ⌈6 / ε⌉₊ + 1
        obtain ⟨M0, hM0⟩ := hX_unb (R : ℝ)
        refine ⟨M0, fun M hMM0 => ?_⟩
        rw [dist_eq_norm, ← (hLS_gPref M).2]
        have hMR : (R : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) := by
          refine lt_of_lt_of_le hM0 ?_
          by_cases heq : M = M0
          · subst heq; exact le_rfl
          · have hg := hK_mono (by omega : M0 < M)
            have h1 : (1 / 8 : ℝ) * (((bd M0).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ 9 * ((bd M0).K ^ 2 : ℝ) := by
              have hN1 : (1 : ℝ) ≤ (((bd M0).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp M0)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this; push_cast at this ⊢
              linarith [show (0 : ℝ) ≤ ((bd M0).K : ℝ) ^ 2 by positivity]
            have h2 : (9 * (bd M0).K ^ 2 : ℝ) < (⌊(1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊ : ℝ) := by
              exact_mod_cast hg
            linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5))]
        have hdiff_eq : LSeries (fun n => (gPref M n : ℂ)) s - LSeries (fun n => (gLim n : ℂ)) s =
            ∑' n : ℕ, (LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n) :=
          ((hLS_gPref M).1.tsum_sub hLS_gLim).symm
        rw [hdiff_eq]
        have hbd_n : ∀ n : ℕ, ‖LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n‖ ≤
            (|gPref M n| / (n : ℝ) + |gLim n| / (n : ℝ)) / (R : ℝ) := fun n => by
          by_cases hnR : n < R
          · have heq := hgLim_eq M n (lt_of_lt_of_le (by exact_mod_cast hnR) hMR.le)
            simp [LSeries.term, heq]; positivity
          · push Not at hnR
            have hn0 : n ≠ 0 := by omega
            have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
            have hn_s : (n : ℝ) * (R : ℝ) ≤ (n : ℝ) ^ s.re := by
              calc (n : ℝ) * (R : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hnR) hnp.le
                _ = (n : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_one (n : ℝ), ← Real.rpow_add hnp]; norm_num
                _ ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) hs.le
            calc _ ≤ ‖LSeries.term (fun n => (gPref M n : ℂ)) s n‖ + ‖LSeries.term (fun n => (gLim n : ℂ)) s n‖ := norm_sub_le _ _
              _ = (|gPref M n| + |gLim n|) / (n : ℝ) ^ s.re := by
                  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
                    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), add_div]
              _ ≤ (|gPref M n| + |gLim n|) / ((n : ℝ) * (R : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hn_s
              _ = (|gPref M n| / (n : ℝ) + |gLim n| / (n : ℝ)) / (R : ℝ) := by ring
        have hsub_summ : Summable (fun n : ℕ => ‖LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n‖) := by
          have heq_t : (fun n : ℕ => LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n) =
              fun n => LSeries.term ((fun k => (gPref M k : ℂ)) - (fun k => (gLim k : ℂ))) s n := by
            ext n; by_cases hn : n = 0 <;> simp [LSeries.term, hn, sub_div]
          exact ((hLS_gPref M).1.sub hLS_gLim).norm.congr fun n => by
            congr 1; exact (congrFun heq_t n).symm
        calc ‖∑' n : ℕ, (LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n)‖
            ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n‖ :=
              norm_tsum_le_tsum_norm hsub_summ
          _ ≤ ∑' n : ℕ, (|gPref M n| / (n : ℝ) + |gLim n| / (n : ℝ)) / (R : ℝ) :=
              hsub_summ.tsum_le_tsum hbd_n (((hgPref_L1 M).1.add hgLim_L1.1).div_const _)
          _ = ((∑' n : ℕ, |gPref M n| / (n : ℝ)) + (∑' n : ℕ, |gLim n| / (n : ℝ))) / (R : ℝ) := by
              rw [tsum_div_const, (hgPref_L1 M).1.tsum_add hgLim_L1.1]
          _ ≤ (3 + 3) / (R : ℝ) := div_le_div_of_nonneg_right (add_le_add (hgPref_L1 M).2 hgLim_L1.2) (by positivity)
          _ < ε := by
              have hR : 6 / ε < (R : ℝ) :=
                (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈6 / ε⌉₊ < R))
              rw [show (3 + 3 : ℝ) = 6 by norm_num, div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hR; linarith
      exact tendsto_nhds_unique htend_L htend_H
    rw [hF_ab, hLS_prod, hgLim_eq_H]
    have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    field_simp [hζ_ne]
  have hF_eq_all : ∀ s : ℂ, 1 / 5 < s.re → F P s = Z s * H_all s := by
    let Ω : Set ℂ := {s : ℂ | 1 / 5 < s.re}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conn : IsPreconnected Ω :=
      (convex_halfSpace_re_gt (1 / 5 : ℝ)).isPreconnected
    have hF_on : AnalyticOnNhd ℂ (F P) Ω := fun s hs => hF_an s hs
    have hRHS_on : AnalyticOnNhd ℂ (fun s => Z s * H_all s) Ω := fun s hs =>
      analyticAt_Z.mul (hH_an_nz s hs).1
    have hmem3 : (3 : ℂ) ∈ Ω := by simp [Ω]; norm_num
    have hev : F P =ᶠ[𝓝 (3 : ℂ)] fun s => Z s * H_all s :=
      Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (3 : ℂ) ∈ {w : ℂ | (2 : ℝ) < w.re} by simp; norm_num))
        fun s hs => hFP_eq_on_2 s hs
    exact fun s hs => hF_on.eqOn_of_preconnected_of_eventuallyEq hRHS_on hΩ_conn hmem3 hev hs
  have hsame : same P (1 / 5) := fun s hs => by
    unfold eqOrd
    have hloc : F P =ᶠ[𝓝 s] Z * H_all :=
      Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s ∈ {w : ℂ | (1 / 5 : ℝ) < w.re} from hs)) fun z hz => hF_eq_all z hz
    rw [analyticOrderAt_congr hloc, analyticOrderAt_mul analyticAt_Z (hH_an_nz s hs).1,
      (hH_an_nz s hs).1.analyticOrderAt_eq_zero.mpr (hH_an_nz s hs).2, add_zero]
  -- 3. Prove `TV` lower bound
  have htv : ∀ ε : ℝ, 0 < ε → ε < 2 / 5 → ∀ M : ℕ, ∃ N : ℕ,
      2 ≤ N ∧ M ≤ N ∧ (N : ℝ) ^ ((2:ℝ)/5 - ε) ≤ TV P N := fun ε hε0 hε25 M => by
    let k : ℕ := max (⌈1 / ε⌉₊ + 1) (max 2 M)
    let N : ℕ := 9 * (bd k).K ^ 2
    have hN2 : 2 ≤ N := le_trans (le_max_left 2 k) (hK_ge_max k)
    have hMN : M ≤ N := le_trans ((le_max_right 2 M).trans (le_max_right _ _))
      (le_trans (le_max_right 2 k) (hK_ge_max k))
    have hεk_le : (bd k).ε ≤ ε := by
      rw [(bd k).hε]
      have h1 : 1 / ε ≤ (k : ℝ) + 20 :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ k + 20))
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hε0).mp h1; linarith
    refine ⟨N, hN2, hMN, ?_⟩
    have h1 : (N : ℝ) ^ ((2:ℝ)/5 - ε) ≤ (N : ℝ) ^ ((2:ℝ)/5 - (bd k).ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have h2 : (N : ℝ) ^ ((2:ℝ)/5 - (bd k).ε) ≤ ∑ p ∈ negQ1Of (f k), Real.log (p : ℝ) := by
      rw [negQ1Of, hfk k]
      have h := (bd k).htv_sum
      have hcast : (9 * (((bd k).K ^ 2 : ℕ) : ℝ)) = (N : ℝ) := by dsimp only [N]; push_cast; ring
      rwa [hcast] at h
    have h3 : ∑ p ∈ negQ1Of (f k), Real.log (p : ℝ) ≤ TV P N :=
      TV_ge_of_removed_primes P N (negQ1Of (f k)) fun p hp => by
        have ⟨hpr, _, _, hlt⟩ := hnegQ1_bounds k p hp
        refine ⟨hpr, hlt.le, ?_⟩
        dsimp only [P]
        rw [decide_eq_false_iff_not.mpr]
        rintro (⟨_, hne⟩ | ⟨hnp, _⟩)
        · exact hne ⟨k, Finset.mem_union_left _ hp⟩
        · exact hnp hpr
    exact h1.trans (h2.trans h3)
  exact ⟨P, 2, hreg, hsame, htv⟩

end BN02
end
