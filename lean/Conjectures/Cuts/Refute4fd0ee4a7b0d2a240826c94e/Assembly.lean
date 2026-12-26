import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Global

/- Adapted for the quarter exponent from BH04.Assembly by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction


def Supply : Prop :=
  ∀ (k prev_end : ℕ) (B1_prev : ℝ) (avoid : ℕ → Prop),
    (∀ m : ℕ, k ≤ m → ∀ L : ℕ, 2 * m + 2 ≤ L →
      ((Finset.Icc L (L + 2 * m + 1)).filter avoid).card ≤ m) →
    Nonempty (BlockData k prev_end B1_prev avoid)

def Refutation : Prop :=
  ∃ (P : ℕ → Bool) (C : ℝ), regular P (1/4) C ∧ same P (1/4) ∧
    ∀ B : ℝ, 0 < B → ∃ N : ℕ, 2 ≤ N ∧ B * (N : ℝ) ^ ((1:ℝ)/2) < TV P N

private lemma block_seq_exists (h : Supply) :
    ∃ f : ℕ → NonDepBlock, ∀ k : ℕ, BlockGood f k := by
  let dummy : NonDepBlock := ⟨0, 0, fun _ => false, ∅, fun _ => 0, fun _ => 0, 0⟩
  let step : (k : ℕ) → { f : ℕ → NonDepBlock // ∀ i < k, BlockGood f i } →
      { f : ℕ → NonDepBlock // ∀ i < k + 1, BlockGood f i } := fun k ⟨f, hf⟩ =>
    let hav : ∀ m : ℕ, k ≤ m → ∀ L, 2 * m + 2 ≤ L →
        ((Finset.Icc L (L + 2 * m + 1)).filter (avoidOf f k)).card ≤ m :=
      fun _ hkm _ hL => avoidOf_card_le hkm hf hL
    let bd := Classical.choice (h k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k) hav)
    let f' : ℕ → NonDepBlock := fun i =>
      if i = k then ⟨bd.K, bd.δ, bd.ω, bd.p0_s, bd.m_tail, bd.L_blk, bd.η_blk⟩ else f i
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
/-- Assemble the separated blocks and obtain an unbounded discrepancy on the square-root scale. -/
theorem quarter_refute (h : Supply) : Refutation := by
  obtain ⟨f, hf⟩ := block_seq_exists h
  let bd : (k : ℕ) → BlockData k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k) :=
    fun k => Classical.choose (hf k)
  have hfk : ∀ k, f k = ⟨(bd k).K, (bd k).δ, (bd k).ω, (bd k).p0_s, (bd k).m_tail, (bd k).L_blk, (bd k).η_blk⟩ :=
    fun k => Classical.choose_spec (hf k)
  let hBlk : ℕ → ArithmeticFunction ℝ := fun k => hBlkOf (f k)
  let gPref : ℕ → ArithmeticFunction ℝ := fun M => ∏ k ∈ Finset.range M, hBlk k
  have hK_ge_max : ∀ k, max 2 k ≤ 9 * (bd k).K ^ 2 := fun k => (bd k).hprev_le
  have hK_exp : ∀ k, minK ≤ ((bd k).K : ℝ) := fun k => (bd k).hK_exp
  have hgap : ∀ k, 9 * (bd k).K ^ 2 < ⌊(1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ := fun k => by
    have hg := (bd (k + 1)).hgap
    change 9 * (if k + 1 = 0 then 0 else (f k).K ^ 2) < _ at hg
    simpa [hfk k] using hg
  have hK_mono : ∀ {i k : ℕ}, i < k → 9 * (bd i).K ^ 2 < ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ := by
    intro i k hik
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : i = k
      · subst h; exact hgap i
      · have h1 := ih (by omega)
        have h2 : ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ ≤ 9 * (bd k).K ^ 2 := by
          have hle : (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ 9 * ((bd k).K ^ 2 : ℝ) := by
            have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
            have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
            rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) = (bd k).K ^ 2 by push_cast; rfl]
          exact Nat.floor_le_of_le (by exact_mod_cast hle)
        exact lt_trans (lt_of_lt_of_le h1 h2) (hgap k)
  have hX_unb : ∀ x : ℝ, ∃ k : ℕ, x < (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) := fun x => by
    let k : ℕ := ⌈max 1 x⌉₊ + 1
    refine ⟨k + 1, ?_⟩
    have hK_big : (k : ℝ) ≤ 9 * ((bd k).K ^ 2 : ℝ) := by exact_mod_cast (le_trans (le_max_right 2 k) (hK_ge_max k))
    have h1 : (9 * (bd k).K ^ 2 : ℝ) < (⌊(1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ : ℝ) := by
      exact_mod_cast hgap k
    have h2 : (⌊(1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ : ℝ) ≤
        (1 / 8 : ℝ) * (((bd (k + 1)).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) := Nat.floor_le (by positivity)
    have h3 : max 1 x ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈max 1 x⌉₊ ≤ k))
    linarith [le_max_right 1 x]
  let P : ℕ → Bool := fun n =>
    decide ((n.Prime ∧ ¬∃ k, n ∈ negQ1Of (f k) ∪ (bd k).p0_s) ∨
            (¬n.Prime ∧ ∃ k, n ∈ posABOf (f k) ∨ ∃ j, (bd k).m_tail j = n))
  have hposAB_bounds : ∀ k m, m ∈ posABOf (f k) →
      ¬m.Prime ∧ Odd m ∧ 2 * (bd k).K ^ 2 ≤ m ∧ m < 8 * (bd k).K ^ 2 := fun k m hm => by
    rw [posABOf, hfk k] at hm
    rcases Finset.mem_image.mp hm with ⟨ab, _, rfl⟩
    have hb := Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2
    have hbI := Finset.mem_Ico.mp hb.1
    have hK : 10000 ≤ (bd k).K := (aBox_bounds (hK_exp k)).hK_10k
    have hab : ab.val.1 = 3 := three ab
    rw [hab]
    refine ⟨?_, ?_, by nlinarith [hbI.1], by nlinarith [hbI.2]⟩
    · intro hpr
      have he := hpr.eq_one_or_self_of_dvd 3 ⟨ab.1.2, rfl⟩
      have := hb.2.one_lt
      omega
    · have hh : ab.val.2 ≠ 2 := by nlinarith [hbI.1]
      exact (show Odd (3:ℕ) by decide).mul (hb.2.odd_of_ne_two hh)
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
      m.Prime ∧ Odd m ∧ (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ (m : ℝ) ∧ m < (bd k).K ^ 2 := fun k m hm => by
    have ⟨hp, ho, hlo, _, hhi⟩ := (bd k).hp0_props m hm
    have hK2 : 100 ≤ (bd k).K ^ 2 := by nlinarith [(aBox_bounds (hK_exp k)).hK_10k]
    exact ⟨hp, ho, hlo, by omega⟩
  have hm_tail_bounds : ∀ k j, Even ((bd k).m_tail j) ∧ 4 ≤ (bd k).m_tail j ∧
      (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ ((bd k).m_tail j : ℝ) := fun k j => by
    have hge : (bd k).m_tail 0 ≤ (bd k).m_tail j := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => have := (bd k).hm_double j; omega
    exact ⟨(bd k).hm_props j |>.1, (bd k).hm_props j |>.2.1,
      (bd k).hm0_ge.trans (by exact_mod_cast hge)⟩
  have hgPref_eq_dConv : ∀ (M X : ℕ), (X : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) →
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
        · have h_lo : (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ (m : ℝ) := by
            rcases Finset.mem_union.mp hm1' with hq | hp0
            · have h1 := (hnegQ1_bounds k m hq).2.2.1
              have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast h1]
            · exact (hp0_bounds k m hp0).2.2.1
          have : 9 * (bd i).K ^ 2 < m := lt_of_lt_of_le hgap_ik (Nat.floor_le_of_le h_lo)
          omega
        · have h_lo := (hposAB_bounds k m hm2').2.2.1
          have h_fl : ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ ≤ m := Nat.floor_le_of_le (by
            have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
            have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
            rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (by omega : (bd k).K ^ 2 ≤ m)])
          omega
        · exact (Nat.not_even_iff_odd.mpr h_odd) (hmj2 ▸ (hm_tail_bounds k j2).1)
      · have ⟨_, h_odd, _, h_hi⟩ := hposAB_bounds i m hm2
        rcases hmk' with hm1' | hm2' | ⟨j2, hmj2⟩
        · have h_lo : (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ (m : ℝ) := by
            rcases Finset.mem_union.mp hm1' with hq | hp0
            · have h1 := (hnegQ1_bounds k m hq).2.2.1
              have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this; linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast h1]
            · exact (hp0_bounds k m hp0).2.2.1
          have : 9 * (bd i).K ^ 2 < m := lt_of_lt_of_le hgap_ik (Nat.floor_le_of_le h_lo)
          omega
        · have h_lo := (hposAB_bounds k m hm2').2.2.1
          have h_fl : ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ ≤ m := Nat.floor_le_of_le (by
            have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
            have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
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
        have hmX : (m : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) :=
          lt_of_le_of_lt (by exact_mod_cast (Finset.mem_Icc.mp hmI).2) hXM
        have hno : ∀ k, ¬(m ∈ negQ1Of (f k) ∪ (bd k).p0_s ∨ m ∈ posABOf (f k) ∨ ∃ j, (bd k).m_tail j = m) := fun k hk => by
          by_cases hkM : k < M
          · exact hmN (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkM, Finset.mem_filter.mpr ⟨hmI, hk⟩⟩)
          · push Not at hkM
            have hge_M : (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤
                (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) := by
              by_cases heq : k = M
              · subst heq; exact le_rfl
              · have hg := hK_mono (by omega : M < k)
                have h1 : (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ 9 * ((bd M).K ^ 2 : ℝ) := by
                  have hN1 : (1 : ℝ) ≤ (((bd M).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp M)).hN_ge1
                  have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
                  rw [Real.rpow_one] at this; linarith [show (((bd M).K ^ 2 : ℕ) : ℝ) = (bd M).K ^ 2 by push_cast; rfl]
                have h2 : (9 * (bd M).K ^ 2 : ℝ) < (⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ : ℝ) := by
                  exact_mod_cast hg
                linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5))]
            rcases hk with h1 | h2 | ⟨j, hmj⟩
            · rcases Finset.mem_union.mp h1 with hq | hp0
              · have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
                have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
                rw [Real.rpow_one] at this
                linarith [show (((bd k).K ^ 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (hnegQ1_bounds k m hq).2.2.1]
              · linarith [(hp0_bounds k m hp0).2.2.1]
            · have hN1 : (1 : ℝ) ≤ (((bd k).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp k)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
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
      refine congrArg (fun a : ArithmeticFunction ℝ => a n) ?_; rw [hbun, Finset.prod_union hd2, Finset.prod_union hd1]
      refine congrArg₂ (fun a b : ArithmeticFunction ℝ => a * b) ?_ ?_
      · refine congrArg₂ (fun a b : ArithmeticFunction ℝ => a * b) ?_ ?_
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
  -- 1. Prove `regular P (1 / 4) 2`
  have hB1_bd : ∀ M : ℕ, Summable (fun n : ℕ => |gPref M n| / (n : ℝ) ^ ((1:ℝ)/4)) ∧
      ∑' n : ℕ, |gPref M n| / (n : ℝ) ^ ((1:ℝ)/4) ≤ B1PrevOf f M := fun M => by
    induction M with
    | zero =>
      have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → |((1 : ArithmeticFunction ℝ) n)| / (n : ℝ) ^ ((1:ℝ)/4) = 0 :=
        fun n hn => by simp only [Finset.mem_singleton] at hn; rw [ArithmeticFunction.one_apply_ne hn]; simp
      exact ⟨summable_of_ne_finset_zero hsupp, by
        rw [show gPref 0 = 1 from rfl, tsum_eq_sum hsupp]; simp [B1PrevOf]⟩
    | succ M ih =>
      rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M]
      have hM_s : Summable (fun n : ℕ => |hBlk M n| / (n : ℝ) ^ ((1:ℝ)/4)) := by
        dsimp only [hBlk, hBlkOf]; rw [hfk M]; exact (bd M).hblk_L1_sum
      have ⟨hs, hbd⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1 / 4) ih.1 hM_s
      refine ⟨hs, hbd.trans ?_⟩
      unfold B1PrevOf; rw [Finset.prod_range_succ]
      exact mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ => by positivity)
  have hA_pref_bd : ∀ (M : ℕ) (x : ℝ), 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gPref M n * (⌊x / (n : ℝ)⌋₊ : ℝ)) - x| ≤
        (1 + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) * x ^ ((1:ℝ)/4) := fun M => by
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
      simpa using saw_quarter (by linarith : 0 ≤ x)
    | succ M ih =>
      intro x hx
      have hB1M : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |gPref M d| / (d : ℝ) ^ ((1:ℝ)/4) ≤ max 1 (B1PrevOf f M) :=
        ((hB1_bd M).1.sum_le_tsum _ fun _ _ => by positivity).trans ((hB1_bd M).2.trans (le_max_right 1 _))
      have h2_err : ∀ y : ℝ, 1 ≤ y →
          |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, hBlk M m * (⌊y / (m : ℝ)⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)| ≤ (bd M).η_blk * y ^ ((1:ℝ)/4) := by
        intro y hy; dsimp only [hBlk, hBlkOf]; rw [hfk M]; exact (bd M).hblk_floor_err y hy
      have hstep := decouple_step hx (bd M).hη_nn (by norm_num : (0:ℝ) ≤ 1 / 4) hB1M h2_err
      rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M]
      have htri := abs_add_le
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gPref M * hBlk M) n * (⌊x / (n : ℝ)⌋₊ : ℝ)) -
          (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, gPref M d * (⌊x / (d : ℝ)⌋₊ : ℝ)))
        ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, gPref M d * (⌊x / (d : ℝ)⌋₊ : ℝ)) - x)
      rw [sub_add_sub_cancel] at htri
      rw [Finset.sum_range_succ]
      have hsm := (bd M).hη_small
      have hih := ih x hx
      calc _ ≤ (bd M).η_blk * max 1 (B1PrevOf f M) * x ^ ((1:ℝ)/4) +
              (1 + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) * x ^ ((1:ℝ)/4) := by linarith
        _ ≤ (1 / 2 : ℝ) ^ (M + 2) * x ^ ((1:ℝ)/4) +
              (1 + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) * x ^ ((1:ℝ)/4) := by gcongr
        _ = _ := by ring
  have hA_bd : ∀ x : ℝ, 1 ≤ x → |A P x - x| ≤ 2 * x ^ ((1:ℝ)/4) := fun x hx => by
    obtain ⟨M, hM⟩ := hX_unb x
    let X : ℕ := ⌊x⌋₊
    have hXM : (X : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) :=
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
  have hreg : regular P (1 / 4) 2 := reg_of_A_bd P hA_bd
  have hsame := assembly_is_same f bd P hfk hK_exp hK_mono hX_unb hgPref_eq_dConv hA_bd hreg
  -- 3. Prove unbounded `TV P N / N^(1/2)`
  have htv : ∀ B : ℝ, 0 < B → ∃ N : ℕ, 2 ≤ N ∧ B * (N : ℝ) ^ ((1:ℝ)/2) < TV P N := fun B hB => by
    let k : ℕ := max (⌈32 * B⌉₊ + 1) 2
    let N : ℕ := 9 * (bd k).K ^ 2
    have hN2 : 2 ≤ N := le_trans (le_max_left 2 k) (hK_ge_max k)
    have hB_lt : B < ((k + 1 : ℕ) : ℝ) / 32 := by
      have h1 : 32 * B ≤ (⌈32 * B⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈32 * B⌉₊ : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈32 * B⌉₊ < k + 1)
      linarith
    refine ⟨N, hN2, ?_⟩
    have h1 : B * (N : ℝ) ^ ((1:ℝ)/2) < ((k + 1 : ℕ) : ℝ) / 32 * (N : ℝ) ^ ((1:ℝ)/2) :=
      mul_lt_mul_of_pos_right hB_lt (by positivity)
    have h2 : ((k + 1 : ℕ) : ℝ) / 32 * (N : ℝ) ^ ((1:ℝ)/2) ≤ ∑ p ∈ negQ1Of (f k), Real.log (p : ℝ) := by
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
    exact h1.trans_le (h2.trans h3)
  exact ⟨P, 2, hreg, hsame, htv⟩

end Quarter
end