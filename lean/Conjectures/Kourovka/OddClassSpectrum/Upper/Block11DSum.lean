import Conjectures.Kourovka.OddClassSpectrum.Upper.Block11DPencil

namespace OddSpectrum.Upper.Block11D

open OddSpectrum.Upper
open Matrix

section DropLoss
open scoped Classical

-- Drop-loss sum over binary supports and bridge to Lib01.collect / Lib01.given / Lib02.wordLoss_valid

def decodeWord (ww L : ℕ) : Fin L → Fin 8 :=
  fun t => ⟨Nat.land (Nat.shiftRight ww (3 * t.val)) 7, land_7_lt_8 _⟩

def wordDirVec {L : ℕ} (word : Fin L → Fin 8) : Fin (L + 1) → Fin 8 :=
  Fin.cases 0 word

def dropMaskOfSupp (L m : ℕ) : ℕ :=
  let mask := 2 ^ L - 1
  Nat.land (Nat.land m mask) (Nat.xor (Nat.shiftRight m 1) mask)

def suppToDropSet {L : ℕ} (word : Fin L → Fin 8) (m : ℕ) : Finset (Fin 8) :=
  (Finset.univ.filter (fun t : Fin L => (dropMaskOfSupp L m).testBit t.val)).image word

def suppToMask {L : ℕ} (word : Fin L → Fin 8) (r : ℕ) : Finset (Fin 8) :=
  (Finset.univ.filter (fun t : Fin L => r.testBit t.val)).image word

noncomputable def rawDropLossA {L : ℕ} (word : Fin L → Fin 8) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (L + 1) → K => (dropIdxSet x).Nonempty),
    9 ^ (zeroIdxSet x).card * subsetLossA (dropDirSet (wordDirVec word) x)

noncomputable def rawDropLossB {L : ℕ} (word : Fin L → Fin 8) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (L + 1) → K => (dropIdxSet x).Nonempty),
    9 ^ (zeroIdxSet x).card * subsetLossB (dropDirSet (wordDirVec word) x)

def suppOfX {n : ℕ} (x : Fin n → K) : Fin (2 ^ n) :=
  ⟨∑ i : Fin n, if x i ≠ 0 then 2 ^ i.val else 0, by
    calc (∑ i : Fin n, if x i ≠ 0 then 2 ^ i.val else 0)
        ≤ ∑ i : Fin n, 2 ^ i.val := Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
      _ < 2 ^ n := by
          clear x
          induction n with
          | zero => simp
          | succ k ih =>
            rw [Fin.sum_univ_castSucc, pow_succ]
            simp only [Fin.val_castSucc, Fin.val_last]
            omega⟩

theorem suppOfX_testBit {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (suppOfX x).val.testBit i.val = decide (x i ≠ 0) := by
  have hgen : ∀ (k : ℕ) (f : Fin k → Bool) (j : Fin k),
      (∑ t : Fin k, if f t then 2 ^ t.val else 0).testBit j.val = f j := by
    intro k
    induction k with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro f j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      have hmul : (∑ t : Fin m, if f t.succ then 2 ^ (t.val + 1) else 0) =
          2 * ∑ t : Fin m, if f t.succ then 2 ^ t.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp [pow_succ, mul_comm]
      rw [hmul]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, Nat.testBit_zero]
        cases f 0 <;> simp [Nat.add_mod]
      · intro r
        simp only [Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((if f 0 then 1 else 0) + 2 * ∑ t : Fin m, if f t.succ then 2 ^ t.val else 0) / 2 =
            ∑ t : Fin m, if f t.succ then 2 ^ t.val else 0 := by
          cases f 0
          · simp
          · simp only [↓reduceIte]; omega
        rw [hdiv]
        exact ih (fun t => f t.succ) r
  simpa [suppOfX] using hgen n (fun t => decide (x t ≠ 0)) i

theorem dropMaskOfSupp_testBit (L m t : ℕ) (ht : t < L) :
    (dropMaskOfSupp L m).testBit t = (m.testBit t && !(m.testBit (t + 1))) := by
  unfold dropMaskOfSupp
  change ((m &&& (2 ^ L - 1)) &&& ((m >>> 1) ^^^ (2 ^ L - 1))).testBit t = _
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true ht, Bool.and_true, Bool.xor_true, Nat.add_comm 1 t]

theorem dropMaskOfSupp_lt (L m : ℕ) : dropMaskOfSupp L m < 2 ^ L := by
  unfold dropMaskOfSupp
  change (m &&& (2 ^ L - 1)) &&& ((m >>> 1) ^^^ (2 ^ L - 1)) < 2 ^ L
  have h1 : m &&& (2 ^ L - 1) < 2 ^ L := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  have hle : ((m &&& (2 ^ L - 1)) &&& ((m >>> 1) ^^^ (2 ^ L - 1))) ≤ m &&& (2 ^ L - 1) :=
    Nat.and_le_left
  omega

theorem dropDirSet_eq_suppToDropSet {L : ℕ} (word : Fin L → Fin 8) (x : Fin (L + 1) → K) :
    dropDirSet (wordDirVec word) x = suppToDropSet word (suppOfX x).val := by
  unfold dropDirSet suppToDropSet
  ext s
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, dropIdxSet]
  constructor
  · rintro ⟨i, ⟨hi0, hxp⟩, rfl⟩
    refine Fin.cases ?_ ?_ i hi0 hxp
    · intro _ h0; unfold xPrev at h0; simp at h0
    · intro t ht0 htp
      refine ⟨t, ?_, rfl⟩
      rw [dropMaskOfSupp_testBit L (suppOfX x).val t.val t.isLt]
      have h1 : (suppOfX x).val.testBit t.val = true := by
        have := suppOfX_testBit x t.castSucc
        simp only [Fin.val_castSucc] at this
        rw [this, decide_eq_true_eq]
        unfold xPrev at htp; simp at htp; exact htp
      have h2 : (suppOfX x).val.testBit (t.val + 1) = false := by
        have := suppOfX_testBit x t.succ
        simp only [Fin.val_succ] at this
        rw [this, decide_eq_false (not_not.mpr ht0)]
      simp [h1, h2]
  · rintro ⟨t, htb, rfl⟩
    rw [dropMaskOfSupp_testBit L (suppOfX x).val t.val t.isLt, Bool.and_eq_true, Bool.not_eq_true'] at htb
    have h1 : x t.castSucc ≠ 0 := by
      have := suppOfX_testBit x t.castSucc
      simp only [Fin.val_castSucc] at this
      rw [htb.1] at this; exact of_decide_eq_true this.symm
    have h2 : x t.succ = 0 := by
      have := suppOfX_testBit x t.succ
      simp only [Fin.val_succ] at this
      rw [htb.2] at this; exact not_not.mp (of_decide_eq_false this.symm)
    refine ⟨t.succ, ⟨h2, ?_⟩, rfl⟩
    unfold xPrev; simp only [Fin.val_succ, Nat.succ_pos, dite_true, Nat.add_sub_cancel]; exact h1

theorem dropIdxSet_nonempty_iff_dropMask_ne_zero {L : ℕ} (x : Fin (L + 1) → K) :
    (dropIdxSet x).Nonempty ↔ dropMaskOfSupp L (suppOfX x).val ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩
    have hm := (Finset.mem_filter.mp hi).2
    refine Fin.cases ?_ ?_ i hm.1 hm.2
    · intro _ h0; unfold xPrev at h0; simp at h0
    · intro t ht0 htp h0
      have htb := dropMaskOfSupp_testBit L (suppOfX x).val t.val t.isLt
      rw [h0, Nat.zero_testBit] at htb
      have h1 : (suppOfX x).val.testBit t.val = true := by
        have := suppOfX_testBit x t.castSucc; simp only [Fin.val_castSucc] at this
        rw [this, decide_eq_true_eq]; unfold xPrev at htp; simp at htp; exact htp
      have h2 : (suppOfX x).val.testBit (t.val + 1) = false := by
        have := suppOfX_testBit x t.succ; simp only [Fin.val_succ] at this
        rw [this, decide_eq_false (not_not.mpr ht0)]
      rw [h1, h2] at htb; exact absurd htb (by decide)
  · intro hne
    have hex : ∃ t : ℕ, (dropMaskOfSupp L (suppOfX x).val).testBit t = true := by
      by_contra hall; push Not at hall; apply hne
      apply Nat.eq_of_testBit_eq; intro k
      have hk := hall k; simp only [Bool.not_eq_true] at hk; simpa using hk
    rcases hex with ⟨t, ht⟩
    have htL : t < L := by
      by_contra hge
      have hlt : dropMaskOfSupp L (suppOfX x).val < 2 ^ t :=
        lt_of_lt_of_le (dropMaskOfSupp_lt L _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at ht; exact absurd ht (by decide)
    rw [dropMaskOfSupp_testBit L _ t htL, Bool.and_eq_true, Bool.not_eq_true'] at ht
    let tf : Fin L := ⟨t, htL⟩
    have h1 : x tf.castSucc ≠ 0 := by
      have := suppOfX_testBit x tf.castSucc; simp only [Fin.val_castSucc] at this
      rw [ht.1] at this; exact of_decide_eq_true this.symm
    have h2 : x tf.succ = 0 := by
      have := suppOfX_testBit x tf.succ; simp only [Fin.val_succ] at this
      rw [ht.2] at this; exact not_not.mp (of_decide_eq_false this.symm)
    exact ⟨tf.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by
      unfold xPrev; simp only [Fin.val_succ, Nat.succ_pos, dite_true, Nat.add_sub_cancel]; exact h1⟩⟩

theorem multiplicity_eq_prod (m n : ℕ) :
    multiplicity m n = ∏ i : Fin n, if m.testBit i.val then 2 else 9 := by
  induction n generalizing m with
  | zero => simp [multiplicity]
  | succ k ih =>
    unfold multiplicity
    rw [Fin.prod_univ_succ, ih (Nat.shiftRight m 1)]
    congr 1
    · have h0 : Nat.beq (Nat.land m 1) 0 = !m.testBit 0 := by
        change ((m &&& 1) == 0) = !m.testBit 0
        rw [Nat.and_one_is_mod, Nat.testBit_zero]
        have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
        have hc : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hc with h | h <;> simp [h]
      rw [h0, Fin.val_zero]; cases m.testBit 0 <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i _ => ?_
      change (if (m >>> 1).testBit i.val then 2 else 9) = _
      rw [Nat.testBit_shiftRight, Nat.add_comm]; rfl

theorem sum_fiber_suppOfX (n : ℕ) (m : Fin (2 ^ n)) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => suppOfX x = m), 9 ^ (zeroIdxSet x).card) =
      multiplicity m.val n := by
  rw [multiplicity_eq_prod]
  let xZeroCount : ℕ := (Finset.univ.filter (fun i : Fin n => !m.val.testBit i.val)).card
  have hfib_z : ∀ x : Fin n → K, suppOfX x = m → (zeroIdxSet x).card = xZeroCount := by
    intro x hxm
    congr 1; ext i
    simp only [zeroIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have htb := suppOfX_testBit x i
    rw [hxm] at htb
    rw [htb]; simp
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => suppOfX x = m), 9 ^ (zeroIdxSet x).card) =
      (Finset.univ.filter (fun x : Fin n → K => suppOfX x = m)).card * 9 ^ xZeroCount := by
    rw [Finset.sum_congr rfl fun x hx => by rw [hfib_z x (Finset.mem_filter.mp hx).2],
      Finset.sum_const, smul_eq_mul]
  rw [hsum]
  let ones := Finset.univ.filter (fun i : Fin n => m.val.testBit i.val = true)
  have hcard_fib : (Finset.univ.filter (fun x : Fin n → K => suppOfX x = m)).card = 2 ^ ones.card := by
    let e : {x : Fin n → K // suppOfX x = m} ≃ (ones → NZK) :=
      { toFun := fun x i => ⟨x.1 i.1, by
          have htb := suppOfX_testBit x.1 i.1
          rw [x.2, (Finset.mem_filter.mp i.2).2] at htb
          exact of_decide_eq_true htb.symm⟩
        invFun := fun f => ⟨fun i => if h : i ∈ ones then (f ⟨i, h⟩).1 else 0, by
          apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < n
          · rw [suppOfX_testBit _ ⟨k, hk⟩]
            by_cases hm : m.val.testBit k = true
            · have hmem : (⟨k, hk⟩ : Fin n) ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
              rw [dite_eq_left hmem, decide_eq_true (f ⟨⟨k, hk⟩, hmem⟩).2, hm]
            · have hnmem : (⟨k, hk⟩ : Fin n) ∉ ones := fun h => hm (Finset.mem_filter.mp h).2
              rw [dite_eq_right hnmem]; simp [hm]
          · let y : Fin n → K := fun i => if h : i ∈ ones then (f ⟨i, h⟩).1 else 0
            have h1 : (suppOfX y).val < 2 ^ k :=
              lt_of_lt_of_le (suppOfX y).isLt (Nat.pow_le_pow_right (by decide) (by omega))
            have h2 : m.val < 2 ^ k :=
              lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide) (by omega))
            exact (Nat.testBit_lt_two_pow h1).trans (Nat.testBit_lt_two_pow h2).symm⟩
        left_inv := fun x => by
          apply Subtype.ext; ext i
          by_cases h : i ∈ ones
          · simp [h]
          · dsimp only; rw [dite_eq_right h]
            have htb := suppOfX_testBit x.1 i
            rw [x.2] at htb
            have hf : m.val.testBit i.val = false := by
              by_contra ht; simp only [Bool.not_eq_false] at ht
              exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
            rw [hf] at htb
            exact (not_not.mp (of_decide_eq_false htb.symm)).symm
        right_inv := fun f => by ext i; simp [i.2] }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_pi]
    simp only [Nat.card_eq_fintype_card, card_nzk, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hcard_fib]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => m.val.testBit i.val = true)]
  have hp1 : (∏ i ∈ ones, if m.val.testBit i.val then 2 else 9) = 2 ^ ones.card := by
    rw [Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2], Finset.prod_const]
  have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬m.val.testBit i.val = true),
      if m.val.testBit i.val then 2 else 9) = 9 ^ xZeroCount := by
    have hfilt : Finset.univ.filter (fun i : Fin n => ¬m.val.testBit i.val = true) =
        Finset.univ.filter (fun i : Fin n => !m.val.testBit i.val) := by
      ext i; simp
    rw [hfilt, Finset.prod_congr rfl fun i hi => show (if m.val.testBit i.val then 2 else 9) = 9 by
      have hf : m.val.testBit i.val = false := by simpa using (Finset.mem_filter.mp hi).2
      simp [hf], Finset.prod_const]
  rw [hp1, hp2]

theorem rawDropLoss_eq_supp_sum {L : ℕ} (word : Fin L → Fin 8) :
    (rawDropLossA word =
      ∑ m : Fin (2 ^ (L + 1)),
        if dropMaskOfSupp L m.val ≠ 0 then multiplicity m.val (L + 1) * subsetLossA (suppToDropSet word m.val) else 0) ∧
    (rawDropLossB word =
      ∑ m : Fin (2 ^ (L + 1)),
        if dropMaskOfSupp L m.val ≠ 0 then multiplicity m.val (L + 1) * subsetLossB (suppToDropSet word m.val) else 0) := by
  have hgen (g : Finset (Fin 8) → ℕ) :
      (∑ x ∈ Finset.univ.filter (fun x : Fin (L + 1) → K => (dropIdxSet x).Nonempty),
        9 ^ (zeroIdxSet x).card * g (dropDirSet (wordDirVec word) x)) =
      ∑ m : Fin (2 ^ (L + 1)),
        if dropMaskOfSupp L m.val ≠ 0 then multiplicity m.val (L + 1) * g (suppToDropSet word m.val) else 0 := by
    rw [Finset.sum_filter]
    have hpart : (∑ x : Fin (L + 1) → K, if (dropIdxSet x).Nonempty then
          9 ^ (zeroIdxSet x).card * g (dropDirSet (wordDirVec word) x) else 0) =
        ∑ m : Fin (2 ^ (L + 1)), ∑ x ∈ Finset.univ.filter (fun x : Fin (L + 1) → K => suppOfX x = m),
          if (dropIdxSet x).Nonempty then 9 ^ (zeroIdxSet x).card * g (dropDirSet (wordDirVec word) x) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := suppOfX) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : dropMaskOfSupp L m.val ≠ 0
    · rw [ite_eq_left hm, ← sum_fiber_suppOfX (L + 1) m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxm := (Finset.mem_filter.mp hx).2
      have hne : (dropIdxSet x).Nonempty := (dropIdxSet_nonempty_iff_dropMask_ne_zero x).mpr (hxm ▸ hm)
      rw [ite_eq_left hne, dropDirSet_eq_suppToDropSet, hxm]
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxm := (Finset.mem_filter.mp hx).2
      have hnot : ¬(dropIdxSet x).Nonempty := fun h => hm (hxm ▸ (dropIdxSet_nonempty_iff_dropMask_ne_zero x).mp h)
      rw [ite_eq_right hnot]
  exact ⟨hgen subsetLossA, hgen subsetLossB⟩

theorem rawDropLoss_allzero (L : ℕ) :
    rawDropLossA (fun _ : Fin L => (0 : Fin 8)) = 0 ∧
    rawDropLossB (fun _ : Fin L => (0 : Fin 8)) = 0 := by
  have hS : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      dropDirSet (wordDirVec (fun _ : Fin L => (0 : Fin 8))) x = {0} := by
    intro x hx
    ext s
    simp only [dropDirSet, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨i, _, rfl⟩
      refine Fin.cases rfl (fun _ => rfl) i
    · rintro rfl
      rcases hx with ⟨i, hi⟩
      exact ⟨i, hi, Fin.cases rfl (fun _ => rfl) i⟩
  constructor
  · unfold rawDropLossA
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hS x (Finset.mem_filter.mp hx).2, subsetLoss_singleton_zero.1, mul_zero]
  · unfold rawDropLossB
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hS x (Finset.mem_filter.mp hx).2, subsetLoss_singleton_zero.2, mul_zero]

-- Bridge Lib01.masks5..10 + items_valid5..10 + Lib02.wordLoss_valid to wordLoss_sound

def itemR (array : ℕ) : ℕ :=
  Nat.add (locate 0x8040201008040201 array) (Nat.shiftLeft (locate 0x02010000000000000000 array) 8)

def itemV (array : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight array 20) 0xfffffffffff

theorem imageBit_wordToOneHot {ww L nib : ℕ} (hL : L ≤ 10) (hnib : nib = 15 ∨ nib < L) :
    imageBit (wordToOneHot ww L) nib =
      if h : nib < L then Nat.shiftLeft 1 (decodeWord ww L ⟨nib, h⟩).val else 0 := by
  have hlt : ∀ w k, wordToOneHot w k < 2 ^ (8 * k) := by
    intro w k
    induction k generalizing w with
    | zero => simp [wordToOneHot]
    | succ m ih =>
      unfold wordToOneHot
      have h1 : (1 : ℕ) <<< (w &&& 7) < 2 ^ 8 := by
        rw [Nat.shiftLeft_eq, one_mul]
        have : w &&& 7 < 8 := land_7_lt_8 w
        exact Nat.pow_lt_pow_right (by decide) this
      have h2 : (wordToOneHot (w >>> 3) m) <<< 8 < 2 ^ (8 * (m + 1)) := by
        rw [Nat.shiftLeft_eq]
        calc _ * 2 ^ 8 < 2 ^ (8 * m) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right (ih _) (by positivity)
          _ = 2 ^ (8 * (m + 1)) := by rw [← pow_add]; congr 1
      exact Nat.or_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))) h2
  have hbyte : ∀ w k t (ht : t < k),
      Nat.land (Nat.shiftRight (wordToOneHot w k) (8 * t)) 255 =
        Nat.shiftLeft 1 (Nat.land (Nat.shiftRight w (3 * t)) 7) := by
    intro w k
    induction k generalizing w with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t ht
      unfold wordToOneHot
      cases t with
      | zero =>
        simp only [Nat.mul_zero]
        apply Nat.eq_of_testBit_eq; intro b
        change (((1 <<< (w &&& 7)) ||| ((wordToOneHot (w >>> 3) m) <<< 8)) &&& (2 ^ 8 - 1)).testBit b =
          (1 <<< (w &&& 7)).testBit b
        rw [Nat.testBit_and, Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
        by_cases hb : b < 8
        · have hge : ¬(8 ≤ b) := by omega
          rw [Nat.testBit_shiftLeft (wordToOneHot (w >>> 3) m), decide_eq_true hb, decide_eq_false hge]
          simp
        · have hlt1 : 1 <<< (w &&& 7) < 2 ^ b := by
            rw [Nat.shiftLeft_eq, one_mul]
            have : w &&& 7 < 8 := land_7_lt_8 w
            exact Nat.pow_lt_pow_right (by decide) (by omega)
          rw [decide_eq_false hb, Bool.and_false, Nat.testBit_lt_two_pow hlt1]
      | succ r =>
        have hih := ih (Nat.shiftRight w 3) r (by omega)
        have hshw : Nat.shiftRight (Nat.shiftRight w 3) (3 * r) = Nat.shiftRight w (3 * (r + 1)) := by
          change (w >>> 3) >>> (3 * r) = w >>> (3 * (r + 1))
          rw [← Nat.shiftRight_add]; congr 1; omega
        rw [hshw] at hih
        rw [← hih]
        apply Nat.eq_of_testBit_eq; intro b
        change ((((1 <<< (w &&& 7)) ||| ((wordToOneHot (w >>> 3) m) <<< 8)) >>> (8 * (r + 1))) &&& (2 ^ 8 - 1)).testBit b =
          (((wordToOneHot (w >>> 3) m) >>> (8 * r)) &&& (2 ^ 8 - 1)).testBit b
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
        by_cases hb : b < 8
        · have hlt1 : 1 <<< (w &&& 7) < 2 ^ (8 * (r + 1) + b) := by
            rw [Nat.shiftLeft_eq, one_mul]
            have : w &&& 7 < 8 := land_7_lt_8 w
            exact Nat.pow_lt_pow_right (by decide) (by omega)
          have hge : 8 ≤ 8 * (r + 1) + b := by omega
          have hsub : 8 * (r + 1) + b - 8 = 8 * r + b := by omega
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_shiftLeft, decide_eq_true hge, hsub]
          simp
        · simp [hb]
  unfold imageBit
  have hland : Nat.land nib 15 = nib := by
    have : nib < 16 := by omega
    change nib &&& (2 ^ 4 - 1) = nib
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  rw [hland]
  have hsh8 : Nat.shiftLeft nib 3 = 8 * nib := by
    change nib <<< 3 = 8 * nib; rw [Nat.shiftLeft_eq]; ring
  rw [hsh8]
  by_cases h : nib < L
  · rw [dite_eq_left h]
    exact hbyte ww L nib h
  · rw [dite_eq_right h]
    have hnib15 : nib = 15 := by omega
    rw [hnib15]
    have hlt120 : wordToOneHot ww L < 2 ^ (8 * 15) :=
      lt_of_lt_of_le (hlt ww L) (Nat.pow_le_pow_right (by decide) (by omega))
    change ((wordToOneHot ww L) >>> (8 * 15)) &&& 255 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt120]; rfl

theorem imageBit_const_low (nib : ℕ) (h : nib = 15 ∨ nib < 10) :
    imageBit 0x8040201008040201 nib = if nib < 8 then Nat.shiftLeft 1 nib else 0 := by
  have hfin : ∀ k : Fin 16, (k.val = 15 ∨ k.val < 10) →
      imageBit 0x8040201008040201 k.val = if k.val < 8 then Nat.shiftLeft 1 k.val else 0 := by
    decide +kernel
  exact hfin ⟨nib, by omega⟩ h

theorem imageBit_const_high (nib : ℕ) (h : nib = 15 ∨ nib < 10) :
    imageBit 0x02010000000000000000 nib = if 8 ≤ nib ∧ nib < 10 then Nat.shiftLeft 1 (nib - 8) else 0 := by
  have hfin : ∀ k : Fin 16, (k.val = 15 ∨ k.val < 10) →
      imageBit 0x02010000000000000000 k.val =
        if 8 ≤ k.val ∧ k.val < 10 then Nat.shiftLeft 1 (k.val - 8) else 0 := by
    decide +kernel
  exact hfin ⟨nib, by omega⟩ h

theorem locate_word_eq_maskToSet {ww L array : ℕ} (hL : L ≤ 10)
    (h0 : nibbleOK L (Nat.land array 15) = true)
    (h1 : nibbleOK L (Nat.land (Nat.shiftRight array 4) 15) = true)
    (h2 : nibbleOK L (Nat.land (Nat.shiftRight array 8) 15) = true)
    (h3 : nibbleOK L (Nat.land (Nat.shiftRight array 12) 15) = true)
    (h4 : nibbleOK L (Nat.land (Nat.shiftRight array 16) 15) = true) :
    locate (wordToOneHot ww L) array < 256 ∧
    maskToSet (locate (wordToOneHot ww L) array) = suppToMask (decodeWord ww L) (itemR array) := by
  have hok_iff (x : ℕ) (hx : nibbleOK L x = true) : x = 15 ∨ x < L := by
    unfold nibbleOK at hx
    simp only [Bool.or_eq_true] at hx
    rcases hx with h15 | hlt
    · exact Or.inl (Nat.eq_of_beq_eq_true h15)
    · exact Or.inr (Nat.le_of_ble_eq_true hlt)
  have hn0 := hok_iff _ h0; have hn1 := hok_iff _ h1; have hn2 := hok_iff _ h2
  have hn3 := hok_iff _ h3; have hn4 := hok_iff _ h4
  have hloc_lt : locate (wordToOneHot ww L) array < 256 := by
    unfold locate
    have hib (c : ℕ) : imageBit (wordToOneHot ww L) c < 2 ^ 8 := by
      unfold imageBit
      change (_ &&& (2 ^ 8 - 1)) < 2 ^ 8
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    exact Nat.or_lt_two_pow (hib _) (Nat.or_lt_two_pow (hib _)
      (Nat.or_lt_two_pow (hib _) (Nat.or_lt_two_pow (hib _) (hib _))))
  refine ⟨hloc_lt, ?_⟩
  let n0 := Nat.land array 15
  let n1 := Nat.land (Nat.shiftRight array 4) 15
  let n2 := Nat.land (Nat.shiftRight array 8) 15
  let n3 := Nat.land (Nat.shiftRight array 12) 15
  let n4 := Nat.land (Nat.shiftRight array 16) 15
  have hbit_img (w x : ℕ) : imageBit w x = imageBit w (Nat.land x 15) := by
    unfold imageBit
    have h15 : Nat.land (Nat.land x 15) 15 = Nat.land x 15 := by
      apply Nat.eq_of_testBit_eq; intro b
      change ((x &&& 15) &&& 15).testBit b = (x &&& 15).testBit b
      simp [Nat.testBit_and]
    rw [h15]
  have hr_bit (t : Fin L) : (itemR array).testBit t.val = true ↔
      t.val = n0 ∨ t.val = n1 ∨ t.val = n2 ∨ t.val = n3 ∨ t.val = n4 := by
    have hlow_lt : locate 0x8040201008040201 array < 2 ^ 8 := by
      unfold locate
      have hib (c : ℕ) : imageBit 0x8040201008040201 c < 2 ^ 8 := by
        unfold imageBit; change (_ &&& (2 ^ 8 - 1)) < 2 ^ 8
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      exact Nat.or_lt_two_pow (hib _) (Nat.or_lt_two_pow (hib _)
        (Nat.or_lt_two_pow (hib _) (Nat.or_lt_two_pow (hib _) (hib _))))
    have hr_or : itemR array = Nat.lor (Nat.shiftLeft (locate 0x02010000000000000000 array) 8)
        (locate 0x8040201008040201 array) := by
      unfold itemR
      apply Nat.eq_of_testBit_eq; intro b
      rw [testBit_lor_shiftLeft hlow_lt]
      have hadd : locate 0x8040201008040201 array + (locate 0x02010000000000000000 array) <<< 8 =
          locate 0x02010000000000000000 array * 2 ^ 8 + locate 0x8040201008040201 array := by
        rw [Nat.shiftLeft_eq]; ring
      change (locate 0x8040201008040201 array + (locate 0x02010000000000000000 array) <<< 8).testBit b = _
      rw [hadd]
      have hdiv_add : (locate 0x02010000000000000000 array * 2 ^ 8 + locate 0x8040201008040201 array).testBit b =
          if b < 8 then (locate 0x8040201008040201 array).testBit b
          else (locate 0x02010000000000000000 array).testBit (b - 8) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        by_cases hb : b < 8
        · rw [ite_eq_left hb]
          have hd : 2 ^ (b + 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
          rcases hd with ⟨q, hq⟩
          have hmod : (locate 0x02010000000000000000 array * 2 ^ 8 + locate 0x8040201008040201 array) / 2 ^ b % 2 =
              locate 0x8040201008040201 array / 2 ^ b % 2 := by
            have hpow : 2 ^ 8 = 2 ^ b * (2 * q) := by rw [hq, pow_succ]; ring
            rw [hpow, show locate 0x02010000000000000000 array * (2 ^ b * (2 * q)) =
                2 ^ b * (locate 0x02010000000000000000 array * (2 * q)) by ring,
              Nat.mul_add_div (Nat.two_pow_pos b), Nat.add_mod]
            have : locate 0x02010000000000000000 array * (2 * q) % 2 = 0 := by
              rw [show locate 0x02010000000000000000 array * (2 * q) =
                2 * (locate 0x02010000000000000000 array * q) by ring]
              exact Nat.mul_mod_right 2 _
            rw [this, zero_add, Nat.mod_mod]
          exact congrArg (fun u => decide (u = 1)) hmod
        · rw [ite_eq_right hb]
          have hpow : 2 ^ b = 2 ^ 8 * 2 ^ (b - 8) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm _ (2 ^ 8),
            Nat.mul_add_div (by decide : 0 < 2 ^ 8), Nat.div_eq_of_lt hlow_lt, add_zero]
      exact hdiv_add
    rw [hr_or, testBit_lor_shiftLeft hlow_lt]
    unfold locate
    rw [hbit_img _ array, hbit_img _ (Nat.shiftRight array 4), hbit_img _ (Nat.shiftRight array 8),
      hbit_img _ (Nat.shiftRight array 12), hbit_img _ (Nat.shiftRight array 16)]
    rw [hbit_img _ array, hbit_img _ (Nat.shiftRight array 4), hbit_img _ (Nat.shiftRight array 8),
      hbit_img _ (Nat.shiftRight array 12), hbit_img _ (Nat.shiftRight array 16)]
    have hlt10 (x : ℕ) (hx : x = 15 ∨ x < L) : x = 15 ∨ x < 10 := by omega
    rw [imageBit_const_low n0 (hlt10 n0 hn0), imageBit_const_low n1 (hlt10 n1 hn1),
      imageBit_const_low n2 (hlt10 n2 hn2), imageBit_const_low n3 (hlt10 n3 hn3),
      imageBit_const_low n4 (hlt10 n4 hn4),
      imageBit_const_high n0 (hlt10 n0 hn0), imageBit_const_high n1 (hlt10 n1 hn1),
      imageBit_const_high n2 (hlt10 n2 hn2), imageBit_const_high n3 (hlt10 n3 hn3),
      imageBit_const_high n4 (hlt10 n4 hn4)]
    have htb_shift (a b : ℕ) : (Nat.shiftLeft 1 a).testBit b = decide (b = a) := by
      change (1 <<< a).testBit b = _
      rw [Nat.testBit_shiftLeft]
      by_cases hba : b = a
      · subst hba; simp
      · by_cases hge : a ≤ b
        · have h0 : Nat.testBit 1 (b - a) = false :=
            Bool.eq_false_iff.mpr fun h => by
              have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h; omega
          simp [hge, hba, h0]
        · simp [hge, hba]
    have hlor (a b k : ℕ) : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_lor a b k
    by_cases ht8 : t.val < 8
    · rw [ite_eq_left ht8]
      simp only [hlor, Bool.or_eq_true]
      have hterm (x : ℕ) : (if x < 8 then Nat.shiftLeft 1 x else 0).testBit t.val = true ↔ t.val = x := by
        by_cases hx8 : x < 8
        · rw [ite_eq_left hx8, htb_shift, decide_eq_true_eq]
        · rw [ite_eq_right hx8, Nat.zero_testBit]; simp; omega
      simp only [hterm]
    · rw [ite_eq_right ht8]
      simp only [hlor, Bool.or_eq_true]
      have hterm (x : ℕ) : (if 8 ≤ x ∧ x < 10 then Nat.shiftLeft 1 (x - 8) else 0).testBit (t.val - 8) = true ↔ t.val = x := by
        by_cases hx : 8 ≤ x ∧ x < 10
        · rw [ite_eq_left hx, htb_shift, decide_eq_true_eq]; omega
        · rw [ite_eq_right hx, Nat.zero_testBit]; simp; omega
      simp only [hterm]
  ext s
  rw [mem_maskToSet]
  unfold suppToMask
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold locate
  rw [hbit_img _ array, hbit_img _ (Nat.shiftRight array 4), hbit_img _ (Nat.shiftRight array 8),
    hbit_img _ (Nat.shiftRight array 12), hbit_img _ (Nat.shiftRight array 16)]
  rw [imageBit_wordToOneHot hL hn0, imageBit_wordToOneHot hL hn1, imageBit_wordToOneHot hL hn2,
    imageBit_wordToOneHot hL hn3, imageBit_wordToOneHot hL hn4]
  have hlor (a b k : ℕ) : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_lor a b k
  simp only [hlor, Bool.or_eq_true]
  have hterm (x : ℕ) :
      (if h : x < L then Nat.shiftLeft 1 (decodeWord ww L ⟨x, h⟩).val else 0).testBit s.val = true ↔
        ∃ t : Fin L, t.val = x ∧ decodeWord ww L t = s := by
    by_cases hx : x < L
    · rw [dite_eq_left hx]
      change (1 <<< (decodeWord ww L ⟨x, hx⟩).val).testBit s.val = true ↔ _
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x, hx⟩, rfl, Fin.ext (by omega)⟩
      · rintro ⟨t, rfl, rfl⟩
        exact ⟨le_rfl, Nat.sub_self _⟩
    · rw [dite_eq_right hx, Nat.zero_testBit]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro t ht; omega
  simp only [hterm, hr_bit]
  constructor
  · rintro (⟨t, ht, hs⟩ | ⟨t, ht, hs⟩ | ⟨t, ht, hs⟩ | ⟨t, ht, hs⟩ | ⟨t, ht, hs⟩)
    · exact ⟨t, Or.inl ht, hs⟩
    · exact ⟨t, Or.inr (Or.inl ht), hs⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inl ht)), hs⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inr (Or.inl ht))), hs⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inr (Or.inr ht))), hs⟩
  · rintro ⟨t, h, hs⟩
    rcases h with ht | ht | ht | ht | ht
    · exact Or.inl ⟨t, ht, hs⟩
    · exact Or.inr (Or.inl ⟨t, ht, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, hs⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, hs⟩)))

-- Base-2^44 coefficient extraction from collect = given

def collectCoeff (L r : ℕ) : ℕ :=
  ∑ m : Fin (2 ^ (L + 1)), if dropMaskOfSupp L m.val = r then multiplicity m.val (L + 1) else 0

theorem sum_multiplicity_all (n : ℕ) :
    (∑ m : Fin (2 ^ n), multiplicity m.val n) = 11 ^ n := by
  have h := sum_nine_pow_zero_all n
  rw [← Finset.sum_fiberwise_of_maps_to (g := suppOfX) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)] at h
  simp_rw [sum_fiber_suppOfX] at h
  exact h

theorem collect_eq_sum_r (L : ℕ) :
    collect (L + 1) (2 ^ L - 1) (2 ^ (L + 1)) =
      ∑ r ∈ (Finset.range (2 ^ L)).filter (fun r => r ≠ 0),
        collectCoeff L r * 2 ^ (44 * r) := by
  have hcol : ∀ top : ℕ,
      collect (L + 1) (2 ^ L - 1) top =
        ∑ m ∈ Finset.range top,
          if dropMaskOfSupp L m = 0 then 0 else multiplicity m (L + 1) * 2 ^ (44 * dropMaskOfSupp L m) := by
    intro top
    induction top with
    | zero => simp [collect]
    | succ k ih =>
      unfold collect
      change (if Nat.beq (dropMaskOfSupp L k) 0 = true then 0
        else Nat.shiftLeft (multiplicity k (L + 1)) (Nat.mul (dropMaskOfSupp L k) 44)) +
        collect (L + 1) (2 ^ L - 1) k = _
      rw [Finset.sum_range_succ, ih, add_comm]
      congr 1
      by_cases hz : dropMaskOfSupp L k = 0
      · simp [hz]
      · have hnb : Nat.beq (dropMaskOfSupp L k) 0 = false :=
          Bool.eq_false_iff.mpr fun h => hz (Nat.eq_of_beq_eq_true h)
        rw [hnb, ite_eq_right hz]
        change (multiplicity k (L + 1)) <<< (dropMaskOfSupp L k * 44) = _
        rw [Nat.shiftLeft_eq, mul_comm (dropMaskOfSupp L k) 44]
  rw [hcol (2 ^ (L + 1)), ← Fin.sum_univ_eq_sum_range]
  have hfib : (∑ m : Fin (2 ^ (L + 1)),
        if dropMaskOfSupp L m.val = 0 then 0
        else multiplicity m.val (L + 1) * 2 ^ (44 * dropMaskOfSupp L m.val)) =
      ∑ r ∈ Finset.range (2 ^ L),
        ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ (L + 1)) => dropMaskOfSupp L m.val = r),
          if dropMaskOfSupp L m.val = 0 then 0
          else multiplicity m.val (L + 1) * 2 ^ (44 * dropMaskOfSupp L m.val) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin (2 ^ (L + 1)) => dropMaskOfSupp L m.val)
      (t := Finset.range (2 ^ L)) (fun m _ => Finset.mem_range.mpr (dropMaskOfSupp_lt L m.val))]
  rw [hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r = 0
  · subst hr
    rw [ite_eq_right (not_not.mpr rfl)]
    exact Finset.sum_eq_zero fun m hm => by rw [ite_eq_left (Finset.mem_filter.mp hm).2]
  · rw [ite_eq_left hr]
    unfold collectCoeff
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr := (Finset.mem_filter.mp hm).2
    rw [hmr, ite_eq_right hr]

theorem base_pow_unique {B : ℕ} (hB : 0 < B) (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ k < N, f k < B) (hg : ∀ k < N, g k < B)
    (heq : (∑ k ∈ Finset.range N, f k * B ^ k) = ∑ k ∈ Finset.range N, g k * B ^ k) :
    ∀ k < N, f k = g k := by
  induction N generalizing f g with
  | zero => intro k hk; omega
  | succ m ih =>
    have hsplit (h : ℕ → ℕ) :
        (∑ k ∈ Finset.range (m + 1), h k * B ^ k) =
          h 0 + B * ∑ k ∈ Finset.range m, h (k + 1) * B ^ k := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    rw [hsplit f, hsplit g] at heq
    have h0 : f 0 = g 0 := by
      have hm1 := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos m)), Nat.mod_eq_of_lt (hg 0 (Nat.succ_pos m))] at hm1
      exact hm1
    rw [h0] at heq
    have hrest := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel heq)
    intro k hk
    cases k with
    | zero => exact h0
    | succ r =>
      exact ih (fun j => f (j + 1)) (fun j => g (j + 1))
        (fun j hj => hf (j + 1) (by omega)) (fun j hj => hg (j + 1) (by omega)) hrest r (by omega)

theorem items_valid_all (L : ℕ) (hL : 5 ≤ L) (hL' : L ≤ 10) :
    collect (L + 1) (2 ^ L - 1) (2 ^ (L + 1)) = given (itemsFor L) (itemsCount L) ∧
    validItems L (itemsFor L) (itemsCount L) = true := by
  match L with
  | 5 => exact ⟨masks5, items_valid5⟩
  | 6 => exact ⟨masks6, items_valid6⟩
  | 7 => exact ⟨masks7, items_valid7⟩
  | 8 => exact ⟨masks8, items_valid8⟩
  | 9 => exact ⟨masks9, items_valid9⟩
  | 10 => exact ⟨masks10, items_valid10⟩
  | 0 | 1 | 2 | 3 | 4 | _ + 11 => omega

def itemList (array : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | n + 1 => (array, itemR array, itemV array) :: itemList (Nat.shiftRight array 64) n

theorem itemList_eq_itemR {array n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ itemList array n) :
    t.2.1 = itemR t.1 := by
  induction n generalizing array with
  | zero => simp [itemList] at ht
  | succ k ih =>
    simp only [itemList, List.mem_cons] at ht
    rcases ht with rfl | hmem
    · rfl
    · exact ih hmem

theorem itemR_lt_two_pow {L array : ℕ} (hL : L ≤ 10)
    (h0 : nibbleOK L (Nat.land array 15) = true)
    (h1 : nibbleOK L (Nat.land (Nat.shiftRight array 4) 15) = true)
    (h2 : nibbleOK L (Nat.land (Nat.shiftRight array 8) 15) = true)
    (h3 : nibbleOK L (Nat.land (Nat.shiftRight array 12) 15) = true)
    (h4 : nibbleOK L (Nat.land (Nat.shiftRight array 16) 15) = true) :
    itemR array < 2 ^ L := by
  have hok (x : ℕ) (hx : nibbleOK L x = true) : x = 15 ∨ x < L := by
    unfold nibbleOK at hx; simp only [Bool.or_eq_true] at hx
    rcases hx with h15 | hlt
    · exact Or.inl (Nat.eq_of_beq_eq_true h15)
    · exact Or.inr (Nat.le_of_ble_eq_true hlt)
  have hn0 := hok _ h0; have hn1 := hok _ h1; have hn2 := hok _ h2
  have hn3 := hok _ h3; have hn4 := hok _ h4
  have hbit_img (w x : ℕ) : imageBit w x = imageBit w (Nat.land x 15) := by
    unfold imageBit
    have h15 : Nat.land (Nat.land x 15) 15 = Nat.land x 15 := by
      apply Nat.eq_of_testBit_eq; intro b
      change ((x &&& 15) &&& 15).testBit b = (x &&& 15).testBit b; simp [Nat.testBit_and]
    rw [h15]
  have hlt10 (x : ℕ) (hx : x = 15 ∨ x < L) : x = 15 ∨ x < 10 := by omega
  have hlow_lt : locate 0x8040201008040201 array < 2 ^ (min L 8) := by
    unfold locate
    rw [hbit_img _ array, hbit_img _ (Nat.shiftRight array 4), hbit_img _ (Nat.shiftRight array 8),
      hbit_img _ (Nat.shiftRight array 12), hbit_img _ (Nat.shiftRight array 16)]
    have h1 (x : ℕ) (hx : x = 15 ∨ x < L) : imageBit 0x8040201008040201 x < 2 ^ (min L 8) := by
      rw [imageBit_const_low x (hlt10 x hx)]
      by_cases hx8 : x < 8
      · rw [ite_eq_left hx8]; change 1 <<< x < _; rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · rw [ite_eq_right hx8]; positivity
    exact Nat.or_lt_two_pow (h1 _ hn0) (Nat.or_lt_two_pow (h1 _ hn1)
      (Nat.or_lt_two_pow (h1 _ hn2) (Nat.or_lt_two_pow (h1 _ hn3) (h1 _ hn4))))
  unfold itemR
  by_cases hL8 : L ≤ 8
  · have hhigh0 : locate 0x02010000000000000000 array = 0 := by
      unfold locate
      rw [hbit_img _ array, hbit_img _ (Nat.shiftRight array 4), hbit_img _ (Nat.shiftRight array 8),
        hbit_img _ (Nat.shiftRight array 12), hbit_img _ (Nat.shiftRight array 16)]
      have h1 (x : ℕ) (hx : x = 15 ∨ x < L) : imageBit 0x02010000000000000000 x = 0 := by
        rw [imageBit_const_high x (hlt10 x hx), ite_eq_right (by omega)]
      rw [h1 _ hn0, h1 _ hn1, h1 _ hn2, h1 _ hn3, h1 _ hn4]; rfl
    rw [hhigh0]
    have hmin : min L 8 = L := Nat.min_eq_left hL8
    rw [hmin] at hlow_lt
    simpa using hlow_lt
  · have hhigh_lt : locate 0x02010000000000000000 array < 2 ^ (L - 8) := by
      unfold locate
      rw [hbit_img _ array, hbit_img _ (Nat.shiftRight array 4), hbit_img _ (Nat.shiftRight array 8),
        hbit_img _ (Nat.shiftRight array 12), hbit_img _ (Nat.shiftRight array 16)]
      have h1 (x : ℕ) (hx : x = 15 ∨ x < L) : imageBit 0x02010000000000000000 x < 2 ^ (L - 8) := by
        rw [imageBit_const_high x (hlt10 x hx)]
        by_cases hx8 : 8 ≤ x ∧ x < 10
        · rw [ite_eq_left hx8]; change 1 <<< (x - 8) < _; rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        · rw [ite_eq_right hx8]; positivity
      exact Nat.or_lt_two_pow (h1 _ hn0) (Nat.or_lt_two_pow (h1 _ hn1)
        (Nat.or_lt_two_pow (h1 _ hn2) (Nat.or_lt_two_pow (h1 _ hn3) (h1 _ hn4))))
    have hmin : min L 8 = 8 := Nat.min_eq_right (by omega)
    rw [hmin] at hlow_lt
    change locate 0x8040201008040201 array + (locate 0x02010000000000000000 array) <<< 8 < 2 ^ L
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ L = 2 ^ (L - 8) * 2 ^ 8 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hmul : locate 0x02010000000000000000 array + 1 ≤ 2 ^ (L - 8) := hhigh_lt
    have h2 := Nat.mul_le_mul_right (2 ^ 8) hmul
    omega

theorem given_eq_list_sum (array n : ℕ) :
    given array n = ((itemList array n).map (fun t => t.2.2 * 2 ^ (44 * t.2.1))).sum := by
  induction n generalizing array with
  | zero => simp [given, itemList]
  | succ k ih =>
    unfold given itemList
    simp only [List.map_cons, List.sum_cons]
    rw [ih (Nat.shiftRight array 64)]
    congr 1
    change (itemV array) <<< (itemR array * 44) = itemV array * 2 ^ (44 * itemR array)
    rw [Nat.shiftLeft_eq, mul_comm (itemR array) 44]

theorem measure_eq_list_sum (ww L array n : ℕ) :
    measure dictionary (wordToOneHot ww L) array n =
      ((itemList array n).map (fun t =>
        let row := dictEntry dictionary (locate (wordToOneHot ww L) t.1)
        if row = 0 then 2 ^ 180 else t.2.2 * (row - 1))).sum := by
  induction n generalizing array with
  | zero => simp [measure, itemList]
  | succ k ih =>
    unfold measure itemList
    simp only [List.map_cons, List.sum_cons]
    rw [ih (Nat.shiftRight array 64)]
    congr 1
    by_cases hr : dictEntry dictionary (locate (wordToOneHot ww L) array) = 0
    · simp [hr]
    · have hnb : Nat.beq (dictEntry dictionary (locate (wordToOneHot ww L) array)) 0 = false :=
        Bool.eq_false_iff.mpr fun h => hr (Nat.eq_of_beq_eq_true h)
      change (if Nat.beq (dictEntry dictionary (locate (wordToOneHot ww L) array)) 0 = true
        then 2 ^ 180 else itemV array * (dictEntry dictionary (locate (wordToOneHot ww L) array) - 1)) = _
      rw [hnb, ite_eq_right hr]; rfl

theorem validItemsLoop_spec {L array n prevR sumV : ℕ} (hL : L ≤ 10)
    (hok : validItemsLoop L array n prevR sumV = true) :
    (∀ t ∈ itemList array n,
      prevR < t.2.1 ∧ t.2.1 < 2 ^ L ∧ 1 ≤ t.2.2 ∧
      nibbleOK L (Nat.land t.1 15) = true ∧
      nibbleOK L (Nat.land (Nat.shiftRight t.1 4) 15) = true ∧
      nibbleOK L (Nat.land (Nat.shiftRight t.1 8) 15) = true ∧
      nibbleOK L (Nat.land (Nat.shiftRight t.1 12) 15) = true ∧
      nibbleOK L (Nat.land (Nat.shiftRight t.1 16) 15) = true) ∧
    ((itemList array n).map (fun t => t.2.1)).Nodup ∧
    sumV + ((itemList array n).map (fun t => t.2.2)).sum < 2 ^ 44 := by
  induction n generalizing array prevR sumV with
  | zero =>
    simp only [validItemsLoop, Bool.and_eq_true] at hok
    have hlt := Nat.le_of_ble_eq_true hok.1
    refine ⟨fun _ ht => absurd ht (by simp [itemList]), by simp [itemList], by simp [itemList]; omega⟩
  | succ k ih =>
    simp only [validItemsLoop, Bool.and_eq_true] at hok
    have hn0 := hok.1.1.1.1.1.1.1
    have hn1 := hok.1.1.1.1.1.1.2
    have hn2 := hok.1.1.1.1.1.2
    have hn3 := hok.1.1.1.1.2
    have hn4 := hok.1.1.1.2
    have hrgt : prevR < itemR array := Nat.le_of_ble_eq_true hok.1.1.2
    have hv1 : 1 ≤ itemV array := Nat.le_of_ble_eq_true hok.1.2
    have hrlt : itemR array < 2 ^ L := itemR_lt_two_pow hL hn0 hn1 hn2 hn3 hn4
    have htl := ih hok.2
    have htr' : Nat.add (locate 0x8040201008040201 array) (Nat.shiftLeft (locate 0x02010000000000000000 array) 8) =
        itemR array := rfl
    have htv' : Nat.land (Nat.shiftRight array 20) 0xfffffffffff = itemV array := rfl
    rw [htr', htv'] at htl
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [itemList, List.mem_cons] at ht
      rcases ht with rfl | hmem
      · exact ⟨hrgt, hrlt, hv1, hn0, hn1, hn2, hn3, hn4⟩
      · have h2 := htl.1 t hmem
        exact ⟨lt_trans hrgt h2.1, h2.2⟩
    · simp only [itemList, List.map_cons, List.nodup_cons]
      refine ⟨?_, htl.2.1⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨t, ht, htr⟩
      have hgt := (htl.1 t ht).1
      omega
    · simp only [itemList, List.map_cons, List.sum_cons]
      have hsum := htl.2.2
      omega

theorem list_sum_nodup_filter {α : Type*} (l : List α) (key : α → ℕ) (val : α → ℕ) (N : ℕ)
    (hnod : (l.map key).Nodup) (hlt : ∀ x ∈ l, key x < N) :
    let g := fun r => ((l.filter (fun x => decide (key x = r))).map val).sum
    (∀ x ∈ l, g (key x) = val x) ∧
    (∀ r, (∀ x ∈ l, key x ≠ r) → g r = 0) ∧
    (∀ B : ℕ, (l.map (fun x => val x * B ^ key x)).sum = ∑ r ∈ Finset.range N, g r * B ^ r) := by
  intro g
  have hg_mem : ∀ x ∈ l, g (key x) = val x := by
    induction l with
    | nil => intro x hx; simp at hx
    | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnod
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · dsimp only [g]
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have hf0 : tl.filter (fun y => decide (key y = key x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp only [decide_eq_true_eq]
          intro hka; exact hnod.1 (List.mem_map.mpr ⟨y, hy, hka⟩)
        rw [hf0]; simp
      · have hne : key a ≠ key x := fun h => hnod.1 (List.mem_map.mpr ⟨x, hxt, h.symm⟩)
        dsimp only [g]
        rw [List.filter_cons, decide_eq_false hne]
        exact ih hnod.2 (fun y hy => hlt y (List.mem_cons_of_mem a hy)) x hxt
  have hg_not : ∀ r, (∀ x ∈ l, key x ≠ r) → g r = 0 := by
    intro r hall
    dsimp only [g]
    have hf0 : l.filter (fun y => decide (key y = r)) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy; simp [hall y hy]
    rw [hf0]; simp
  refine ⟨hg_mem, hg_not, fun B => ?_⟩
  clear hg_mem hg_not
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm; refine Finset.sum_eq_zero fun r _ => by simp [g]
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnod
    have ha_lt : key a < N := hlt a (List.mem_cons_self ..)
    have htl_lt : ∀ x ∈ tl, key x < N := fun x hx => hlt x (List.mem_cons_of_mem a hx)
    have hih := ih hnod.2 htl_lt
    simp only [List.map_cons, List.sum_cons]
    rw [hih]
    conv_rhs => rw [← Finset.add_sum_erase (Finset.range N) (fun r => g r * B ^ r) (Finset.mem_range.mpr ha_lt)]
    have htl_ka : ((tl.filter (fun x => decide (key x = key a))).map val).sum = 0 := by
      have hf0 : tl.filter (fun y => decide (key y = key a)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; simp only [decide_eq_true_eq]
        intro hka; exact hnod.1 (List.mem_map.mpr ⟨y, hy, hka⟩)
      rw [hf0]; simp
    have hga : g (key a) = val a := by
      dsimp only [g]
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, htl_ka, add_zero]
    rw [hga]
    congr 1
    rw [← Finset.add_sum_erase (Finset.range N) _ (Finset.mem_range.mpr ha_lt)]
    dsimp only; rw [htl_ka, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : key a ≠ r := (Finset.mem_erase.mp hr).1.symm
    dsimp only [g]
    simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]

theorem wordLoss_sound (L wid : ℕ) (hL : 5 ≤ L) (hL' : L ≤ 10) (hwid : wid < wordCount L) :
    let entry := wordLossEntry (wordLossTable L) wid
    let word := decodeWord (wordLossWord entry) L
    (∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty → validDirSet (dropDirSet (wordDirVec word) x)) ∧
    rawDropLossA word = 1296 * wordLossA entry ∧
    rawDropLossB word = 1296 * wordLossB entry := by
  intro entry word
  have hwl := wordLoss_valid L wid hL hL' hwid
  have hiv := items_valid_all L hL hL'
  let lst := itemList (itemsFor L) (itemsCount L)
  have hvspec := validItemsLoop_spec hL' hiv.2
  have hln := list_sum_nodup_filter lst (fun t => t.2.1) (fun t => t.2.2) (2 ^ L)
    hvspec.2.1 (fun t ht => (hvspec.1 t ht).2.1)
  let g := fun r => ((lst.filter (fun t => decide (t.2.1 = r))).map (fun t => t.2.2)).sum
  let f := fun r => if r = 0 then 0 else collectCoeff L r
  have hcol_eq : (∑ r ∈ Finset.range (2 ^ L), f r * (2 ^ 44) ^ r) =
      ∑ r ∈ Finset.range (2 ^ L), g r * (2 ^ 44) ^ r := by
    have h1 : collect (L + 1) (2 ^ L - 1) (2 ^ (L + 1)) =
        ∑ r ∈ Finset.range (2 ^ L), f r * (2 ^ 44) ^ r := by
      rw [collect_eq_sum_r, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [f]
      by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_left hr, ite_eq_right hr, ← pow_mul]
    have h2 : given (itemsFor L) (itemsCount L) =
        ∑ r ∈ Finset.range (2 ^ L), g r * (2 ^ 44) ^ r := by
      rw [given_eq_list_sum, ← hln.2.2 (2 ^ 44)]
      congr 1; refine List.map_congr_left fun t _ => by rw [← pow_mul]
    rw [← h1, ← h2, hiv.1]
  have hf_lt : ∀ r < 2 ^ L, f r < 2 ^ 44 := by
    intro r _
    dsimp only [f]
    by_cases hr : r = 0
    · rw [ite_eq_left hr]; decide
    · rw [ite_eq_right hr]
      have hle : collectCoeff L r ≤ ∑ m : Fin (2 ^ (L + 1)), multiplicity m.val (L + 1) :=
        Finset.sum_le_sum fun m _ => by split_ifs <;> omega
      rw [sum_multiplicity_all] at hle
      have h11 : 11 ^ (L + 1) ≤ 11 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
      have h11_lt : 11 ^ 11 < 2 ^ 44 := by decide
      omega
  have hg_lt : ∀ r < 2 ^ L, g r < 2 ^ 44 := by
    intro r _
    have hle : g r ≤ (lst.map (fun t => t.2.2)).sum := by
      have hsub : ∀ l : List (ℕ × ℕ × ℕ),
          ((l.filter (fun t => decide (t.2.1 = r))).map (fun t => t.2.2)).sum ≤
          (l.map (fun t => t.2.2)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases hdec : decide (a.2.1 = r) <;> simp <;> omega
      exact hsub lst
    have hsum : 0 + (lst.map (fun t => t.2.2)).sum < 2 ^ 44 := hvspec.2.2
    omega
  have hfg : ∀ r < 2 ^ L, f r = g r :=
    base_pow_unique (by decide : 0 < 2 ^ 44) (2 ^ L) f g hf_lt hg_lt hcol_eq
  have hmeas_lt : measure dictionary (wordToOneHot (wordLossWord entry) L) (itemsFor L) (itemsCount L) < 2 ^ 180 := by
    rw [hwl.2]
    have ha : wordLossA entry < 2 ^ 48 := by
      unfold wordLossA mask48
      change ((entry >>> 32) &&& (2 ^ 48 - 1)) < 2 ^ 48
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : wordLossB entry < 2 ^ 48 := by
      unfold wordLossB
      have hent : entry < 2 ^ 128 := by
        dsimp only [entry]; unfold wordLossEntry
        change (_ &&& (2 ^ 128 - 1)) < 2 ^ 128
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      change entry >>> 80 < 2 ^ 48
      rw [Nat.shiftRight_eq_div_pow]
      have hmul : 2 ^ 128 = 2 ^ 48 * 2 ^ 80 := by rw [← pow_add]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hmul]; exact hent
    change 1296 * (wordLossA entry + (wordLossB entry) <<< 64) < 2 ^ 180
    rw [Nat.shiftLeft_eq]
    have h1 : wordLossA entry < 2 ^ 48 := ha
    have h2 : wordLossB entry < 2 ^ 48 := hb
    nlinarith [show (2 : ℕ) ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← pow_add],
      show 1296 * (2 ^ 48 + 2 ^ 112) < 2 ^ 180 by decide]
  have hrow_ne : ∀ t ∈ lst, dictEntry dictionary (locate (wordToOneHot (wordLossWord entry) L) t.1) ≠ 0 := by
    intro t ht h0
    have hge : 2 ^ 180 ≤ measure dictionary (wordToOneHot (wordLossWord entry) L) (itemsFor L) (itemsCount L) := by
      rw [measure_eq_list_sum]
      have hmem : (2 ^ 180 : ℕ) ∈ lst.map (fun u =>
          let row := dictEntry dictionary (locate (wordToOneHot (wordLossWord entry) L) u.1)
          if row = 0 then 2 ^ 180 else u.2.2 * (row - 1)) :=
        List.mem_map.mpr ⟨t, ht, by simp [h0]⟩
      exact List.le_sum_of_mem hmem
    omega
  have ht_spec : ∀ t ∈ lst,
      validDirSet (suppToMask word t.2.1) ∧
      dictEntry dictionary (locate (wordToOneHot (wordLossWord entry) L) t.1) - 1 =
        subsetLossA (suppToMask word t.2.1) +
          Nat.shiftLeft (subsetLossB (suppToMask word t.2.1)) 64 := by
    intro t ht
    have hv := hvspec.1 t ht
    have hloc := locate_word_eq_maskToSet (ww := wordLossWord entry) hL'
      hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2
    have hds := dictionary_spec _ hloc.1 (hrow_ne t ht)
    rw [hloc.2, ← itemList_eq_itemR ht] at hds
    exact ⟨hds.1, by rw [hds.2, Nat.add_sub_cancel]⟩
  have hdrop_in_lst : ∀ r < 2 ^ L, r ≠ 0 → 0 < collectCoeff L r → ∃ t ∈ lst, t.2.1 = r := by
    intro r hrL hr0 hpos
    have hgr : g r = collectCoeff L r := by
      have h := hfg r hrL; dsimp only [f] at h; rw [ite_eq_right hr0] at h; exact h.symm
    by_contra hnone
    push Not at hnone
    have h0 : g r = 0 := hln.2.1 r hnone
    omega
  have hvalid_all : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x) := by
    intro x hx
    rw [dropDirSet_eq_suppToDropSet]
    let r := dropMaskOfSupp L (suppOfX x).val
    have hr0 : r ≠ 0 := (dropIdxSet_nonempty_iff_dropMask_ne_zero x).mp hx
    have hpos : 0 < collectCoeff L r := by
      unfold collectCoeff
      have hmpos : 0 < multiplicity (suppOfX x).val (L + 1) := by
        rw [multiplicity_eq_prod]
        exact Finset.prod_pos fun i _ => by split_ifs <;> decide
      have hle : multiplicity (suppOfX x).val (L + 1) ≤
          ∑ m : Fin (2 ^ (L + 1)), if dropMaskOfSupp L m.val = r then multiplicity m.val (L + 1) else 0 := by
        calc multiplicity (suppOfX x).val (L + 1)
            = if dropMaskOfSupp L (suppOfX x).val = r then multiplicity (suppOfX x).val (L + 1) else 0 := by simp [r]
          _ ≤ _ := Finset.single_le_sum (f := fun m : Fin (2 ^ (L + 1)) =>
              if dropMaskOfSupp L m.val = r then multiplicity m.val (L + 1) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (suppOfX x))
      omega
    rcases hdrop_in_lst r (dropMaskOfSupp_lt L _) hr0 hpos with ⟨t, ht, htr⟩
    have hval := (ht_spec t ht).1
    rw [htr] at hval
    exact hval
  have hsum_by_lst (fn : Finset (Fin 8) → ℕ) :
      (∑ m : Fin (2 ^ (L + 1)),
        if dropMaskOfSupp L m.val ≠ 0 then multiplicity m.val (L + 1) * fn (suppToDropSet word m.val) else 0) =
      (lst.map (fun t => t.2.2 * fn (suppToMask word t.2.1))).sum := by
    have hfib : (∑ m : Fin (2 ^ (L + 1)),
          if dropMaskOfSupp L m.val ≠ 0 then multiplicity m.val (L + 1) * fn (suppToDropSet word m.val) else 0) =
        ∑ r ∈ Finset.range (2 ^ L), f r * fn (suppToMask word r) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin (2 ^ (L + 1)) => dropMaskOfSupp L m.val)
        (t := Finset.range (2 ^ L)) (fun m _ => Finset.mem_range.mpr (dropMaskOfSupp_lt L m.val))]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [f]
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, zero_mul]
        exact Finset.sum_eq_zero fun m hm => by rw [(Finset.mem_filter.mp hm).2]; simp
      · rw [ite_eq_right hr]
        unfold collectCoeff
        have hcc : (∑ m : Fin (2 ^ (L + 1)), if dropMaskOfSupp L m.val = r then multiplicity m.val (L + 1) else 0) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ (L + 1)) => dropMaskOfSupp L m.val = r),
              multiplicity m.val (L + 1) := (Finset.sum_filter _ _).symm
        rw [hcc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmr := (Finset.mem_filter.mp hm).2
        rw [hmr, ite_eq_left hr]; unfold suppToDropSet suppToMask; rw [hmr]
    rw [hfib]
    have heq_fg : (∑ r ∈ Finset.range (2 ^ L), f r * fn (suppToMask word r)) =
        ∑ r ∈ Finset.range (2 ^ L), g r * fn (suppToMask word r) :=
      Finset.sum_congr rfl fun r hr => by rw [hfg r (Finset.mem_range.mp hr)]
    rw [heq_fg]
    have hln_fn := list_sum_nodup_filter lst (fun t => t.2.1)
      (fun t => t.2.2 * fn (suppToMask word t.2.1)) (2 ^ L)
      hvspec.2.1 (fun t ht => (hvspec.1 t ht).2.1)
    have hsum1 := hln_fn.2.2 1
    simp only [one_pow, mul_one] at hsum1
    rw [hsum1]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hex : ∃ t ∈ lst, t.2.1 = r
    · rcases hex with ⟨t, ht, rfl⟩
      have h1 := hln.1 t ht
      have h2 := hln_fn.1 t ht
      dsimp only [g] at h1 h2 ⊢
      rw [h1, h2]
    · push Not at hex
      have h1 := hln.2.1 r hex
      have h2 := hln_fn.2.1 r hex
      dsimp only [g] at h1 h2 ⊢
      rw [h1, h2, zero_mul]
  have hraw := rawDropLoss_eq_supp_sum word
  have hrawA : rawDropLossA word = (lst.map (fun t => t.2.2 * subsetLossA (suppToMask word t.2.1))).sum :=
    hraw.1.trans (hsum_by_lst subsetLossA)
  have hrawB : rawDropLossB word = (lst.map (fun t => t.2.2 * subsetLossB (suppToMask word t.2.1))).sum :=
    hraw.2.trans (hsum_by_lst subsetLossB)
  have hmeas_split : measure dictionary (wordToOneHot (wordLossWord entry) L) (itemsFor L) (itemsCount L) =
      rawDropLossA word + rawDropLossB word * 2 ^ 64 := by
    rw [measure_eq_list_sum, hrawA, hrawB]
    have hcongr : lst.map (fun t =>
        let row := dictEntry dictionary (locate (wordToOneHot (wordLossWord entry) L) t.1)
        if row = 0 then 2 ^ 180 else t.2.2 * (row - 1)) =
        lst.map (fun t => t.2.2 * subsetLossA (suppToMask word t.2.1) +
          t.2.2 * subsetLossB (suppToMask word t.2.1) * 2 ^ 64) := by
      refine List.map_congr_left fun t ht => ?_
      dsimp only
      rw [ite_eq_right (hrow_ne t ht), (ht_spec t ht).2]
      change t.2.2 * (subsetLossA (suppToMask word t.2.1) + (subsetLossB (suppToMask word t.2.1)) <<< 64) = _
      rw [Nat.shiftLeft_eq]; ring
    rw [hcongr]
    have hlist_add : ∀ (l : List (ℕ × ℕ × ℕ)) (p q : ℕ × ℕ × ℕ → ℕ),
        (l.map (fun t => p t + q t * 2 ^ 64)).sum = (l.map p).sum + (l.map q).sum * 2 ^ 64 := by
      intro l p q; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hlist_add lst (fun t => t.2.2 * subsetLossA (suppToMask word t.2.1))
      (fun t => t.2.2 * subsetLossB (suppToMask word t.2.1))
  have hpack : rawDropLossA word + rawDropLossB word * 2 ^ 64 =
      1296 * wordLossA entry + (1296 * wordLossB entry) * 2 ^ 64 := by
    rw [← hmeas_split, hwl.2]
    change 1296 * (wordLossA entry + (wordLossB entry) <<< 64) = _
    rw [Nat.shiftLeft_eq]; ring
  have hA_lt : rawDropLossA word < 2 ^ 64 := by
    rw [hrawA]
    have hbound : ∀ l : List (ℕ × ℕ × ℕ),
        (l.map (fun t => t.2.2 * subsetLossA (suppToMask word t.2.1))).sum ≤
        (l.map (fun t => t.2.2)).sum * (2 ^ 20) := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hlt := subsetLossA_lt (suppToMask word a.2.1)
        have hm := Nat.mul_le_mul_left a.2.2 (Nat.le_of_lt hlt)
        nlinarith
    have hsum : 0 + (lst.map (fun t => t.2.2)).sum < 2 ^ 44 := hvspec.2.2
    have hb1 := hbound lst
    have h44 : (lst.map (fun t => t.2.2)).sum < 2 ^ 44 := by omega
    calc (lst.map (fun t => t.2.2 * subsetLossA (suppToMask word t.2.1))).sum
        ≤ (lst.map (fun t => t.2.2)).sum * 2 ^ 20 := hb1
      _ < 2 ^ 44 * 2 ^ 20 := Nat.mul_lt_mul_of_pos_right h44 (by decide)
      _ = 2 ^ 64 := by decide
  have h1296A_lt : 1296 * wordLossA entry < 2 ^ 64 := by
    have ha : wordLossA entry < 2 ^ 48 := by
      unfold wordLossA mask48
      change ((entry >>> 32) &&& (2 ^ 48 - 1)) < 2 ^ 48
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    calc 1296 * wordLossA entry < 1296 * 2 ^ 48 := Nat.mul_lt_mul_of_pos_left ha (by decide)
      _ < 2 ^ 64 := by decide
  have hA_eq : rawDropLossA word = 1296 * wordLossA entry := by
    have hmod := congrArg (· % 2 ^ 64) hpack
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hA_lt, Nat.mod_eq_of_lt h1296A_lt] at hmod
    exact hmod
  have hB_eq : rawDropLossB word = 1296 * wordLossB entry := by
    rw [hA_eq] at hpack
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel hpack)
  exact ⟨hvalid_all, hA_eq, hB_eq⟩

end DropLoss

section MasterSum
open scoped Classical

noncomputable def B0Sum {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) : ℕ :=
  letI := Orthog.dualFintype (VecW n)
  ∑ ξ : Module.Dual K (VecW n),
    if ξ (uVec n) = 0 then Nat.card (Orthog.radical (pencilB wDir coeff lamMat) ξ) else 0

noncomputable def ordRayZ {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (k : Fin 12) : ℕ :=
  let e11 : Fin 11 := ⟨(ordZeroCol k).val, by omega⟩
  (if lamVec lamMat (ordRay k) e11 = 0 then 9 ^ n else 0) +
  ∑ j : Fin n, 9 ^ j.val *
    (Finset.univ.filter (fun x : Fin n → K =>
      isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0)).card

theorem sum_vecW_by_rays {n : ℕ} (f : (Fin n → K) → (Fin 3 → K) → ℕ)
    (hscale : ∀ (s : NZK) (x : Fin n → K) (y : Fin 3 → K), f (s.1 • x) (s.1 • y) = f x y) :
    (∑ x : Fin n → K, ∑ y : Fin 3 → K, f x y) =
      ∑ x : Fin n → K, (f x 0 + 2 * f x excRay + 2 * ∑ k : Fin 12, f x (ordRay k)) := by
  have hshift (s : NZK) (y : Fin 3 → K) :
      (∑ x : Fin n → K, f x (s.1 • y)) = ∑ x : Fin n → K, f x y := by
    let e : (Fin n → K) ≃ (Fin n → K) :=
      { toFun := fun x => s.1 • x
        invFun := fun x => s.1 • x
        left_inv := fun x => by ext i; simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc, K_sq_one_of_ne_zero s.2]
        right_inv := fun x => by ext i; simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc, K_sq_one_of_ne_zero s.2] }
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ => hscale s x y
  rw [Finset.sum_comm, sum_vec3 (fun y => ∑ x : Fin n → K, f x y)]
  simp_rw [hshift, sum_nzk_const, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin 12))),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem sum_vecX_partition {n : ℕ} (g : (Fin n → K) → ℕ) :
    (∑ x : Fin n → K, g x) =
      g 0 +
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), g x) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty), g x) := by
  have hdisj1 : Disjoint ({0} : Finset (Fin n → K))
      (Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_singleton.mp hx1] at hx2
    rcases (Finset.mem_filter.mp hx2).2 with ⟨j, _, h2⟩
    exact h2 j le_rfl rfl
  have hdisj2 : Disjoint (({0} : Finset (Fin n → K)) ∪
      Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j))
      (Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx2).2 with ⟨i, hiD⟩
    have hi := (Finset.mem_filter.mp hiD).2
    rcases Finset.mem_union.mp hx1 with h0 | hnd
    · rw [Finset.mem_singleton.mp h0] at hi
      have : xPrev (0 : Fin n → K) i = 0 := by unfold xPrev; split_ifs <;> rfl
      exact hi.2 this
    · rcases (Finset.mem_filter.mp hnd).2 with ⟨j, hlt, hge⟩
      have hpos : 0 < i.val := by
        by_contra h0; unfold xPrev at hi; rw [dite_eq_right h0] at hi; exact hi.2 rfl
      have hip_nz : x ⟨i.val - 1, by omega⟩ ≠ 0 := by
        unfold xPrev at hi; rw [dite_eq_left hpos] at hi; exact hi.2
      have hji : j ≤ ⟨i.val - 1, by omega⟩ := by
        by_contra hlt2; exact hip_nz (hlt _ (not_le.mp hlt2))
      exact hge i (by show j.val ≤ i.val; have : j.val ≤ i.val - 1 := hji; omega) hi.1
  have huniv : ({0} : Finset (Fin n → K)) ∪
      Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j) ∪
      Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases vecX_trichotomy x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hdisj_j : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun j => Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) := by
    intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 j1 le_rfl (h2.1 j1 hlt)
    · exact h2.2 j2 le_rfl (h1.1 j2 hgt)
  have hnd_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j), g x) =
      ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), g x := by
    have hunion : Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j) =
        Finset.univ.biUnion (fun j : Fin n => Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) := by
      ext x; simp
    rw [hunion, Finset.sum_biUnion hdisj_j]
  conv_lhs => rw [← huniv]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, hnd_eq]

private theorem sum_noDrop_j_nine_pow (n : ℕ) :
    (∑ j : Fin n, ∑ _x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), 9 ^ j.val) =
      geomH n := by
  have h := sum_noDrop_nine_pow n
  have hdisj_j : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun j => Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) := by
    intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 j1 le_rfl (h2.1 j1 hlt)
    · exact h2.2 j2 le_rfl (h1.1 j2 hgt)
  have hunion : Finset.univ.filter (fun x : Fin n → K => ∃ j : Fin n, isNoDropNZ x j) =
      Finset.univ.biUnion (fun j : Fin n => Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) := by
    ext x; simp
  rw [hunion, Finset.sum_biUnion hdisj_j] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
  have hnd := (Finset.mem_filter.mp hx).2
  congr 1
  have heq : zeroIdxSet x = Finset.univ.filter (fun i : Fin n => i < j) := by
    ext i; simp only [zeroIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0; by_contra hge; exact hnd.2 i (not_lt.mp hge) h0
    · exact hnd.1 i
  rw [heq, ← Fintype.card_fin j.val, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i1 _ i2 _ he; exact Fin.ext (congrArg (fun t : Fin j.val => t.val) he)
  · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩

private theorem E11_U_mulVec_single8 : E11_U *ᵥ (Pi.single (8 : Fin 11) (1 : K)) = 0 := by
  ext i
  change dotProduct (E11_U i) (Pi.single (8 : Fin 11) (1 : K)) = 0
  rw [dotProduct_single, mul_one, ← neg_eq_zero, ← E11_U_skew, E11_U_row_zero_8]

private theorem R_drop_div9_spec (n : ℕ) :
    let R := 11 ^ n - 9 ^ n - geomH n
    let Rdiv := ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
      9 ^ ((zeroIdxSet x).card - 1)
    9 * Rdiv = R ∧ R / 9 = Rdiv ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
      9 ^ (zeroIdxSet x).card) = R := by
  intro R Rdiv
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
      9 ^ (zeroIdxSet x).card) = R := by
    have h := sum_drop_nine_pow n
    dsimp only [R]; omega
  have h9 : 9 * Rdiv = R := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases (Finset.mem_filter.mp hx).2 with ⟨i0, hi0⟩
    have hz1 : 1 ≤ (zeroIdxSet x).card :=
      Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, (Finset.mem_filter.mp hi0).2.1⟩⟩
    calc 9 * 9 ^ ((zeroIdxSet x).card - 1) = 9 ^ ((zeroIdxSet x).card - 1 + 1) := by rw [pow_succ]; ring
      _ = 9 ^ (zeroIdxSet x).card := by congr 1; omega
  exact ⟨h9, by rw [← h9, Nat.mul_div_cancel_left _ (by decide)], hsum⟩

private theorem noDrop_ordRay_sum {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (k : Fin 12) :
    Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (0, ordRay k))) +
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k)))) =
      9 ^ n + geomH n + 8 * ordRayZ wDir coeff lamMat k := by
  let e11 : Fin 11 := ⟨(ordZeroCol k).val, by omega⟩
  have h0 : Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (0, ordRay k))) =
      9 ^ n + 8 * (if lamVec lamMat (ordRay k) e11 = 0 then 9 ^ n else 0) := by
    rw [card_radical_zero_x]
    have hco := coreSys_ord k (lamVec lamMat (ordRay k))
    by_cases hv : lamVec lamMat (ordRay k) e11 = 0
    · rw [ite_eq_left hv, (hco.1 hv).1]; ring
    · rw [ite_eq_right hv, (hco.2 hv).1]; ring
  have hnd : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k)))) =
      geomH n + 8 * ∑ j : Fin n, 9 ^ j.val *
        (Finset.univ.filter (fun x : Fin n → K =>
          isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0)).card := by
    have hterm (j : Fin n) :
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
          Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k)))) =
        (∑ _x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), 9 ^ j.val) +
        8 * (9 ^ j.val * (Finset.univ.filter (fun x : Fin n → K =>
          isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0)).card) := by
      have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
          Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, ordRay k))) =
            9 ^ j.val + if rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0 then 8 * 9 ^ j.val else 0 := by
        intro x hx
        rw [card_radical_noDrop wDir coeff lamMat (Finset.mem_filter.mp hx).2 (ordRay k)]
        have hco := coreSys_ord k (rEffNoDrop wDir coeff lamMat x (ordRay k) j)
        by_cases hv : rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0
        · rw [ite_eq_left hv, (hco.1 hv).1]; ring
        · rw [ite_eq_right hv, (hco.2 hv).1]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      have hfilt : (Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)).filter
          (fun x => rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0) =
          Finset.univ.filter (fun x : Fin n → K =>
            isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0) := by
        ext x; simp
      rw [hfilt]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_noDrop_j_nine_pow]
  rw [h0, hnd]; unfold ordRayZ; dsimp only [e11]; ring

private theorem card_rad_zero_zero {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) :
    Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (0, 0))) = 9 ^ (n + 6) := by
  rw [card_radical_zero_x]
  have hlv : lamVec lamMat 0 = 0 := by ext e; simp [lamVec]
  rw [hlv, card_coreSys_zero_zero, ← pow_add]

private theorem sum_noDrop_zero {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (hC8 : ∀ i : Fin n, coeff i 8 = 1) (hL8 : ∀ m : Fin 3, lamMat m 8 = 0) :
    (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
      Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, 0)))) = 9 ^ 5 * geomH n := by
  have hpt (j : Fin n) (x : Fin n → K) (hx : x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) :
      Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, 0))) = 9 ^ 5 * 9 ^ j.val := by
    have hnd := (Finset.mem_filter.mp hx).2
    rw [card_radical_noDrop wDir coeff lamMat hnd 0]
    have hne : rEffNoDrop wDir coeff lamMat x 0 j ≠ 0 := fun h0 =>
      hnd.2 j le_rfl (by have := congrFun h0 8; rw [rEffNoDrop_at_col8 wDir coeff lamMat hC8 hL8 hnd 0] at this; exact this)
    rw [(coreSys_zero_ne hne).1]; ring
  have heq : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, 0)))) =
      ∑ j : Fin n, ∑ _x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), 9 ^ 5 * 9 ^ j.val :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => hpt j x hx
  rw [heq]; simp_rw [← Finset.mul_sum]; rw [sum_noDrop_j_nine_pow]

private theorem sum_noDrop_exc {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (hC8 : ∀ i : Fin n, coeff i 8 = 1) (hL8 : ∀ m : Fin 3, lamMat m 8 = 0) :
    (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
      Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, excRay)))) = 9 ^ 3 * geomH n := by
  have hpt (j : Fin n) (x : Fin n → K) (hx : x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)) :
      Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, excRay))) = 9 ^ 3 * 9 ^ j.val := by
    have hnd := (Finset.mem_filter.mp hx).2
    rw [card_radical_noDrop wDir coeff lamMat hnd excRay]
    have hker : ∃ r0 : Fin 11 → K, E11_U *ᵥ r0 = 0 ∧ dotProduct (rEffNoDrop wDir coeff lamMat x excRay j) r0 ≠ 0 :=
      ⟨Pi.single (8 : Fin 11) (1 : K), E11_U_mulVec_single8, by
        rw [dotProduct_single, mul_one, rEffNoDrop_at_col8 wDir coeff lamMat hC8 hL8 hnd excRay]
        exact hnd.2 j le_rfl⟩
    rw [(coreSys_exc_ker_nz hker).1]; ring
  have heq : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        Nat.card (Orthog.radical (pencilB wDir coeff lamMat) (dualW n (x, excRay)))) =
      ∑ j : Fin n, ∑ _x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j), 9 ^ 3 * 9 ^ j.val :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => hpt j x hx
  rw [heq]; simp_rw [← Finset.mul_sum]; rw [sum_noDrop_j_nine_pow]

theorem pencilB_mass_eq {L : ℕ} (word : Fin L → Fin 8) (coeff : Fin (L + 1) → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (free : Bool)
    (hC8 : ∀ i : Fin (L + 1), coeff i 8 = 1) (hL8 : ∀ m : Fin 3, lamMat m 8 = 0)
    (hfree : if free then lamVec lamMat excRay = 0
      else ∃ r0 : Fin 11 → K, E11_U *ᵥ r0 = 0 ∧ dotProduct (lamVec lamMat excRay) r0 ≠ 0)
    (hvalid : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x)) :
    let n := L + 1
    let H := geomH n
    let R := 11 ^ n - 9 ^ n - H
    let S := 9 ^ n + H + R / 9
    let C0 := 9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R
    let Cexc := 9 ^ (n + 3 + if free then 1 else 0) + 9 ^ 3 * H + 9 ^ 2 * R
    81 * Orthog.mass (pencilB (wordDirVec word) coeff lamMat) 0 0 + rawDropLossA word =
      81 * (C0 + 2 * Cexc + 2 * ∑ k : Fin 12, (S + 8 * ordRayZ (wordDirVec word) coeff lamMat k)) := by
  intro n H R S C0 Cexc
  let wDir := wordDirVec word
  let B := pencilB wDir coeff lamMat
  rw [Orthog.mass_zero (dualW n), Fintype.sum_prod_type]
  rw [sum_vecW_by_rays (fun x y => Nat.card (Orthog.radical B (dualW n (x, y))))
    (fun s x y => by rw [radical_scale_eq])]
  rw [sum_vecX_partition]
  have hRspec := R_drop_div9_spec n
  let Rdiv := ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
    9 ^ ((zeroIdxSet x).card - 1)
  have hdrop : 81 * (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * Nat.card (Orthog.radical B (dualW n (x, excRay))) +
         2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k))))) +
      rawDropLossA word =
      81 * (9 ^ 4 * R + 2 * (9 ^ 2 * R) + 24 * Rdiv) := by
    unfold rawDropLossA
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
        81 * (Nat.card (Orthog.radical B (dualW n (x, 0))) +
          2 * Nat.card (Orthog.radical B (dualW n (x, excRay))) +
          2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k)))) +
        9 ^ (zeroIdxSet x).card * subsetLossA (dropDirSet wDir x) =
        81 * (9 ^ 4 * 9 ^ (zeroIdxSet x).card + 2 * (9 ^ 2 * 9 ^ (zeroIdxSet x).card) +
          24 * 9 ^ ((zeroIdxSet x).card - 1)) := by
      intro x hx
      have hD := (Finset.mem_filter.mp hx).2
      have hdp := (drop_per_x_all wDir coeff lamMat hD (hvalid x hD)).2
      rw [hdp]
      have h4 : 9 ^ ((zeroIdxSet x).card + 4) = 9 ^ 4 * 9 ^ (zeroIdxSet x).card := by rw [pow_add]; ring
      have h2 : 9 ^ ((zeroIdxSet x).card + 2) = 9 ^ 2 * 9 ^ (zeroIdxSet x).card := by rw [pow_add]; ring
      rw [h4, h2]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hRspec.2.2]
  have h0_zero : Nat.card (Orthog.radical B (dualW n (0, 0))) = 9 ^ (n + 6) :=
    card_rad_zero_zero wDir coeff lamMat
  have h0_exc : Nat.card (Orthog.radical B (dualW n (0, excRay))) =
      9 ^ (n + 3 + if free then 1 else 0) := by
    rw [card_radical_zero_x]
    cases free with
    | true =>
      simp only [↓reduceIte] at hfree ⊢
      rw [hfree, coreSys_exc_zero.1, ← pow_add]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfree ⊢
      rw [(coreSys_exc_ker_nz hfree).1, ← pow_add]
  have hnd_split : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * Nat.card (Orthog.radical B (dualW n (x, excRay))) +
         2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k))))) =
      9 ^ 5 * H + 2 * (9 ^ 3 * H) +
      2 * ∑ k : Fin 12, ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        Nat.card (Orthog.radical B (dualW n (x, ordRay k))) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_noDrop_zero wDir coeff lamMat hC8 hL8, sum_noDrop_exc wDir coeff lamMat hC8 hL8]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hord_tot : (∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (0, ordRay k)))) +
      (∑ k : Fin 12, ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        Nat.card (Orthog.radical B (dualW n (x, ordRay k)))) =
      ∑ k : Fin 12, (9 ^ n + H + 8 * ordRayZ wDir coeff lamMat k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => noDrop_ordRay_sum wDir coeff lamMat k
  have hS_sum : (∑ k : Fin 12, (S + 8 * ordRayZ wDir coeff lamMat k)) =
      (∑ k : Fin 12, (9 ^ n + H + 8 * ordRayZ wDir coeff lamMat k)) + 12 * Rdiv := by
    have hS_eq : ∀ k : Fin 12, S + 8 * ordRayZ wDir coeff lamMat k =
        (9 ^ n + H + 8 * ordRayZ wDir coeff lamMat k) + Rdiv := fun k => by
      dsimp only [S, H, R]; rw [hRspec.2.1]; ring
    simp_rw [hS_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h0_zero, h0_exc, hnd_split, hS_sum, ← hord_tot]
  set s0 := ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (0, ordRay k)))
  set snd := ∑ k : Fin 12, ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
    Nat.card (Orthog.radical B (dualW n (x, ordRay k)))
  set sdr := ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
    (Nat.card (Orthog.radical B (dualW n (x, 0))) +
      2 * Nat.card (Orthog.radical B (dualW n (x, excRay))) +
      2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k))))
  have hcomb : 81 * (9 ^ (n + 6) + 2 * 9 ^ (n + 3 + if free then 1 else 0) + 2 * s0 +
      (9 ^ 5 * H + 2 * (9 ^ 3 * H) + 2 * snd) + sdr) + rawDropLossA word =
      81 * (9 ^ (n + 6) + 9 ^ 5 * H + 2 * (9 ^ (n + 3 + if free then 1 else 0) + 9 ^ 3 * H) +
        2 * (s0 + snd)) + (81 * sdr + rawDropLossA word) := by ring
  rw [hcomb, hdrop]
  dsimp only [C0, Cexc]; ring

theorem pencilB_B0_eq {L : ℕ} (word : Fin L → Fin 8) (coeff : Fin (L + 1) → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K)
    (hC8 : ∀ i : Fin (L + 1), coeff i 8 = 1) (hL8 : ∀ m : Fin 3, lamMat m 8 = 0)
    (hvalid : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x)) :
    let n := L + 1
    let H := geomH n
    let R := 11 ^ n - 9 ^ n - H
    let S := 9 ^ n + H + R / 9
    let C0 := 9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R
    81 * B0Sum (wordDirVec word) coeff lamMat + rawDropLossB word =
      81 * (C0 + 2 * ∑ k : Fin 12, if k.val < 4 then S + 8 * ordRayZ (wordDirVec word) coeff lamMat k else 0) := by
  intro n H R S C0
  let wDir := wordDirVec word
  let B := pencilB wDir coeff lamMat
  have hB0_rew : B0Sum wDir coeff lamMat =
      ∑ x : Fin n → K, ∑ y : Fin 3 → K,
        if y 0 = 0 then Nat.card (Orthog.radical B (dualW n (x, y))) else 0 := by
    unfold B0Sum
    let : Fintype (Module.Dual K (VecW n)) := Orthog.dualFintype (VecW n)
    rw [← Fintype.sum_equiv (dualW n) (fun p => if dualW n p (uVec n) = 0 then Nat.card (Orthog.radical B (dualW n p)) else 0)
      (fun ξ => if ξ (uVec n) = 0 then Nat.card (Orthog.radical B ξ) else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [dualW_uVec]
  rw [hB0_rew]
  rw [sum_vecW_by_rays (fun x y => if y 0 = 0 then Nat.card (Orthog.radical B (dualW n (x, y))) else 0)
    (fun s x y => by
      have hy0 : (s.1 • y) 0 = 0 ↔ y 0 = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, s.2, false_or]
      by_cases h : y 0 = 0
      · rw [ite_eq_left (hy0.mpr h), ite_eq_left h, radical_scale_eq]
      · rw [ite_eq_right (fun h' => h (hy0.mp h')), ite_eq_right h])]
  have hsimp (x : Fin n → K) :
      (if (0 : Fin 3 → K) 0 = 0 then Nat.card (Orthog.radical B (dualW n (x, 0))) else 0) +
        2 * (if excRay 0 = 0 then Nat.card (Orthog.radical B (dualW n (x, excRay))) else 0) +
        2 * ∑ k : Fin 12, (if ordRay k 0 = 0 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0) =
      Nat.card (Orthog.radical B (dualW n (x, 0))) +
        2 * ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0 := by
    have he0 : excRay 0 ≠ 0 := by decide
    rw [ite_eq_left (Pi.zero_apply 0), ite_eq_right he0, mul_zero, add_zero]
    refine congrArg (fun t => Nat.card (Orthog.radical B (dualW n (x, 0))) + 2 * t)
      (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : k.val < 4
    · rw [ite_eq_left ((ordRay_u_zero k).mpr hk), ite_eq_left hk]
    · rw [ite_eq_right (fun h => hk ((ordRay_u_zero k).mp h)), ite_eq_right hk]
  simp_rw [hsimp]
  rw [sum_vecX_partition]
  have hRspec := R_drop_div9_spec n
  let Rdiv := ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
    9 ^ ((zeroIdxSet x).card - 1)
  have hdrop : 81 * (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0)) +
      rawDropLossB word =
      81 * (9 ^ 4 * R + 8 * Rdiv) := by
    unfold rawDropLossB
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
        81 * (Nat.card (Orthog.radical B (dualW n (x, 0))) +
          2 * ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0) +
        9 ^ (zeroIdxSet x).card * subsetLossB (dropDirSet wDir x) =
        81 * (9 ^ 4 * 9 ^ (zeroIdxSet x).card + 8 * 9 ^ ((zeroIdxSet x).card - 1)) := by
      intro x hx
      have hD := (Finset.mem_filter.mp hx).2
      have hdp := drop_per_x_u0 wDir coeff lamMat hD (hvalid x hD)
      rw [hdp]
      have h4 : 9 ^ ((zeroIdxSet x).card + 4) = 9 ^ 4 * 9 ^ (zeroIdxSet x).card := by rw [pow_add]; ring
      rw [h4]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hRspec.2.2]
  have h0_zero : Nat.card (Orthog.radical B (dualW n (0, 0))) = 9 ^ (n + 6) :=
    card_rad_zero_zero wDir coeff lamMat
  have hnd_split : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0)) =
      9 ^ 5 * H + 2 * ∑ k : Fin 12, if k.val < 4 then
        ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
          Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_noDrop_zero wDir coeff lamMat hC8 hL8]
    congr 2
    have hswap (j : Fin n) : (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0) =
        ∑ k : Fin 12, if k.val < 4 then
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
            Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by by_cases hk : k.val < 4 <;> simp [hk]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by by_cases hk : k.val < 4 <;> simp [hk]
  have hord_tot : (∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (0, ordRay k))) else 0) +
      (∑ k : Fin 12, if k.val < 4 then
        ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
          Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0) =
      ∑ k : Fin 12, if k.val < 4 then 9 ^ n + H + 8 * ordRayZ wDir coeff lamMat k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < 4
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]; exact noDrop_ordRay_sum wDir coeff lamMat k
    · simp [hk]
  have hS_sum : (∑ k : Fin 12, if k.val < 4 then S + 8 * ordRayZ wDir coeff lamMat k else 0) =
      (∑ k : Fin 12, if k.val < 4 then 9 ^ n + H + 8 * ordRayZ wDir coeff lamMat k else 0) + 4 * Rdiv := by
    have hS_eq : ∀ k : Fin 12, (if k.val < 4 then S + 8 * ordRayZ wDir coeff lamMat k else 0) =
        (if k.val < 4 then 9 ^ n + H + 8 * ordRayZ wDir coeff lamMat k else 0) +
        (if k.val < 4 then Rdiv else 0) := fun k => by
      by_cases hk : k.val < 4
      · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]; dsimp only [S, H, R]; rw [hRspec.2.1]; ring
      · simp [hk]
    simp_rw [hS_eq, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
    have hc4 : (Finset.univ.filter (fun k : Fin 12 => k.val < 4)).card = 4 := by decide +kernel
    rw [hc4]
  rw [h0_zero, hnd_split, hS_sum, ← hord_tot]
  set s0 := ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (0, ordRay k))) else 0
  set snd := ∑ k : Fin 12, if k.val < 4 then
    ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
      Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0
  set sdr := ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
    (Nat.card (Orthog.radical B (dualW n (x, 0))) +
      2 * ∑ k : Fin 12, if k.val < 4 then Nat.card (Orthog.radical B (dualW n (x, ordRay k))) else 0)
  have hcomb : 81 * (9 ^ (n + 6) + 2 * s0 + (9 ^ 5 * H + 2 * snd) + sdr) + rawDropLossB word =
      81 * (9 ^ (n + 6) + 9 ^ 5 * H + 2 * (s0 + snd)) + (81 * sdr + rawDropLossB word) := by ring
  rw [hcomb, hdrop]
  dsimp only [C0]; ring

theorem pencilB_central_eq {L : ℕ} (word : Fin L → Fin 8) (coeff : Fin (L + 1) → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (free : Bool)
    (hC8 : ∀ i : Fin (L + 1), coeff i 8 = 1) (hL8 : ∀ m : Fin 3, lamMat m 8 = 0)
    (hfree : if free then lamVec lamMat excRay = 0
      else ∃ r0 : Fin 11 → K, E11_U *ᵥ r0 = 0 ∧ dotProduct (lamVec lamMat excRay) r0 ≠ 0) :
    Orthog.mass (pencilB (wordDirVec word) coeff lamMat) (centralH (L + 1)) 1 +
      18 * ((if free then 9 ^ (L + 4) else 0) +
        ∑ k : Fin 12, if ¬k.val < 4 then ordRayZ (wordDirVec word) coeff lamMat k else 0) =
      Orthog.mass (pencilB (wordDirVec word) coeff lamMat) 0 0 := by
  let n := L + 1
  let wDir := wordDirVec word
  let B := pencilB wDir coeff lamMat
  rw [Orthog.mass_zero (dualW n), Orthog.mass_reindex (dualW n) B (centralH n) 1,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_vecW_by_rays (fun x y => Nat.card (Orthog.radical B (dualW n (x, y))))
    (fun s x y => by rw [radical_scale_eq])]
  rw [sum_vecW_by_rays (fun x y => Orthog.contribution B (centralH n) 1 (dualW n (x, y)))
    (fun s x y => contribution_scale_eq wDir coeff lamMat 1 s x y)]
  rw [sum_vecX_partition, sum_vecX_partition]
  have hc0 (x : Fin n → K) :
      Orthog.contribution B (centralH n) 1 (dualW n (x, 0)) =
        Nat.card (Orthog.radical B (dualW n (x, 0))) := by
    rw [central_contrib_eq, ite_eq_left (Or.inl (Pi.zero_apply 0))]
  have hc_drop (x : Fin n → K) (hx : (dropIdxSet x).Nonempty) (y : Fin 3 → K) :
      Orthog.contribution B (centralH n) 1 (dualW n (x, y)) =
        Nat.card (Orthog.radical B (dualW n (x, y))) := by
    rw [central_contrib_eq, ite_eq_left (Or.inr (card_radical_drop wDir coeff lamMat hx y).2)]
  have hdrop_eq :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
        (Orthog.contribution B (centralH n) 1 (dualW n (x, 0)) +
         2 * Orthog.contribution B (centralH n) 1 (dualW n (x, excRay)) +
         2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (x, ordRay k)))) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => (dropIdxSet x).Nonempty),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * Nat.card (Orthog.radical B (dualW n (x, excRay))) +
         2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k)))) :=
    Finset.sum_congr rfl fun x hx => by
      have hD := (Finset.mem_filter.mp hx).2
      rw [hc_drop x hD 0, hc_drop x hD excRay]
      congr 2; exact Finset.sum_congr rfl fun k _ => hc_drop x hD (ordRay k)
  have hexc0 : 2 * Orthog.contribution B (centralH n) 1 (dualW n (0, excRay)) +
      18 * (if free then 9 ^ (L + 4) else 0) =
      2 * Nat.card (Orthog.radical B (dualW n (0, excRay))) := by
    rw [central_contrib_eq, card_radical_zero_x]
    have he0 : excRay 0 ≠ 0 := by decide
    cases free with
    | true =>
      simp only [↓reduceIte] at hfree ⊢
      have hne : ¬(excRay 0 = 0 ∨ ∀ v ∈ Orthog.radical B (dualW n (0, excRay)), v.2.2.1 = 0) := by
        rintro (h | h)
        · exact he0 h
        · have h' := (radical_zero_x_zeta_iff wDir coeff lamMat excRay).mp h
          rw [hfree] at h'
          rcases coreSys_exc_zero.2 with ⟨p, hp⟩; exact hp (h' p)
      rw [ite_eq_right hne, hfree, coreSys_exc_zero.1]
      have hpow : 9 ^ n * 9 ^ 4 = 9 * 9 ^ (L + 4) := by
        dsimp only [n]; rw [← pow_add, ← pow_succ']
      rw [hpow]; ring
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hfree ⊢
      have hok : ∀ v ∈ Orthog.radical B (dualW n (0, excRay)), v.2.2.1 = 0 :=
        (radical_zero_x_zeta_iff wDir coeff lamMat excRay).mpr (coreSys_exc_ker_nz hfree).2
      rw [ite_eq_left (Or.inr hok)]
  have hexc_nd (j : Fin n) (x : Fin n → K) (hx : isNoDropNZ x j) :
      Orthog.contribution B (centralH n) 1 (dualW n (x, excRay)) =
        Nat.card (Orthog.radical B (dualW n (x, excRay))) := by
    rw [central_contrib_eq]
    have hker : ∃ r0 : Fin 11 → K, E11_U *ᵥ r0 = 0 ∧ dotProduct (rEffNoDrop wDir coeff lamMat x excRay j) r0 ≠ 0 :=
      ⟨Pi.single (8 : Fin 11) (1 : K), E11_U_mulVec_single8, by
        rw [dotProduct_single, mul_one, rEffNoDrop_at_col8 wDir coeff lamMat hC8 hL8 hx excRay]
        exact hx.2 j le_rfl⟩
    have hok : ∀ v ∈ Orthog.radical B (dualW n (x, excRay)), v.2.2.1 = 0 :=
      (radical_noDrop_zeta_iff wDir coeff lamMat hx excRay).mpr (coreSys_exc_ker_nz hker).2
    rw [ite_eq_left (Or.inr hok)]
  have hord_0 (k : Fin 12) :
      2 * Orthog.contribution B (centralH n) 1 (dualW n (0, ordRay k)) +
        18 * (if ¬k.val < 4 then if lamVec lamMat (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ n else 0 else 0) =
      2 * Nat.card (Orthog.radical B (dualW n (0, ordRay k))) := by
    rw [central_contrib_eq, card_radical_zero_x]
    have hco := coreSys_ord k (lamVec lamMat (ordRay k))
    by_cases hk : k.val < 4
    · rw [ite_eq_left (Or.inl ((ordRay_u_zero k).mpr hk)), ite_eq_right (not_not.mpr hk)]; ring
    · rw [ite_eq_left hk]
      have hu : ordRay k 0 ≠ 0 := fun h => hk ((ordRay_u_zero k).mp h)
      by_cases hv : lamVec lamMat (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0
      · have hne : ¬(ordRay k 0 = 0 ∨ ∀ v ∈ Orthog.radical B (dualW n (0, ordRay k)), v.2.2.1 = 0) := by
          rintro (h | h)
          · exact hu h
          · have h' := (radical_zero_x_zeta_iff wDir coeff lamMat (ordRay k)).mp h
            rcases (hco.1 hv).2 with ⟨p, hp⟩; exact hp (h' p)
        rw [ite_eq_right hne, ite_eq_left hv, (hco.1 hv).1]; ring
      · have hok : ∀ v ∈ Orthog.radical B (dualW n (0, ordRay k)), v.2.2.1 = 0 :=
          (radical_zero_x_zeta_iff wDir coeff lamMat (ordRay k)).mpr (hco.2 hv).2
        rw [ite_eq_left (Or.inr hok), ite_eq_right hv]; ring
  have hord_nd (k : Fin 12) (j : Fin n) (x : Fin n → K) (hx : isNoDropNZ x j) :
      2 * Orthog.contribution B (centralH n) 1 (dualW n (x, ordRay k)) +
        18 * (if ¬k.val < 4 then if rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ j.val else 0 else 0) =
      2 * Nat.card (Orthog.radical B (dualW n (x, ordRay k))) := by
    dsimp only [B, n]
    rw [central_contrib_eq, card_radical_noDrop wDir coeff lamMat hx (ordRay k)]
    have hco := coreSys_ord k (rEffNoDrop wDir coeff lamMat x (ordRay k) j)
    by_cases hk : k.val < 4
    · rw [ite_eq_left (Or.inl ((ordRay_u_zero k).mpr hk)), ite_eq_right (not_not.mpr hk)]; ring
    · rw [ite_eq_left hk]
      have hu : ordRay k 0 ≠ 0 := fun h => hk ((ordRay_u_zero k).mp h)
      by_cases hv : rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0
      · have hne : ¬(ordRay k 0 = 0 ∨ ∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW (L + 1) (x, ordRay k)), v.2.2.1 = 0) := by
          rintro (h | h)
          · exact hu h
          · have h' := (radical_noDrop_zeta_iff wDir coeff lamMat hx (ordRay k)).mp h
            rcases (hco.1 hv).2 with ⟨p, hp⟩; exact hp (h' p)
        rw [ite_eq_right hne, ite_eq_left hv, (hco.1 hv).1]; ring
      · have hok : ∀ v ∈ Orthog.radical (pencilB wDir coeff lamMat) (dualW (L + 1) (x, ordRay k)), v.2.2.1 = 0 :=
          (radical_noDrop_zeta_iff wDir coeff lamMat hx (ordRay k)).mpr (hco.2 hv).2
        rw [ite_eq_left (Or.inr hok), ite_eq_right hv]; ring
  have hord_sum :
      (2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (0, ordRay k))) +
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (x, ordRay k))) +
      18 * (∑ k : Fin 12, if ¬k.val < 4 then ordRayZ wDir coeff lamMat k else 0) =
      (2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (0, ordRay k)))) +
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k)))) := by
    have h0_s : (2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (0, ordRay k))) +
        18 * (∑ k : Fin 12, if ¬k.val < 4 then
          if lamVec lamMat (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ n else 0 else 0) =
        2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (0, ordRay k))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hord_0 k
    have hnd_s : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
          2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (x, ordRay k))) +
        18 * (∑ k : Fin 12, if ¬k.val < 4 then
          ∑ j : Fin n, 9 ^ j.val * (Finset.univ.filter (fun x : Fin n → K =>
            isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0)).card else 0) =
        ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
          2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k))) := by
      have hreord : (∑ k : Fin 12, if ¬k.val < 4 then
            ∑ j : Fin n, 9 ^ j.val * (Finset.univ.filter (fun x : Fin n → K =>
              isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0)).card else 0) =
          ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
            ∑ k : Fin 12, if ¬k.val < 4 then
              if rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ j.val else 0 else 0 := by
        symm
        have hinner (j : Fin n) : (∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
            ∑ k : Fin 12, if ¬k.val < 4 then
              if rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ j.val else 0 else 0) =
            ∑ k : Fin 12, if ¬k.val < 4 then
              9 ^ j.val * (Finset.univ.filter (fun x : Fin n → K =>
                isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0)).card else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.val < 4
          · simp [hk]
          · simp only [ite_eq_left hk, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
            have hfilt : (Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j)).filter
                (fun x => rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0) =
                Finset.univ.filter (fun x : Fin n → K =>
                  isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0) := by
              ext x; simp
            rw [hfilt]; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.val < 4 <;> simp [hk]
      rw [hreord, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hord_nd k j x (Finset.mem_filter.mp hx).2
    have hsplitZ : (∑ k : Fin 12, if ¬k.val < 4 then ordRayZ wDir coeff lamMat k else 0) =
        (∑ k : Fin 12, if ¬k.val < 4 then
          if lamVec lamMat (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ n else 0 else 0) +
        (∑ k : Fin 12, if ¬k.val < 4 then
          ∑ j : Fin n, 9 ^ j.val * (Finset.univ.filter (fun x : Fin n → K =>
            isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0)).card else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < 4
      · simp [hk]
      · simp only [ite_eq_left hk]; rfl
    rw [hsplitZ]; linarith
  have hnd_0e : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Orthog.contribution B (centralH n) 1 (dualW n (x, 0)) +
         2 * Orthog.contribution B (centralH n) 1 (dualW n (x, excRay)))) =
      ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * Nat.card (Orthog.radical B (dualW n (x, excRay)))) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => by
      rw [hc0 x, hexc_nd j x (Finset.mem_filter.mp hx).2]
  have hnd_L : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Orthog.contribution B (centralH n) 1 (dualW n (x, 0)) +
         2 * Orthog.contribution B (centralH n) 1 (dualW n (x, excRay)) +
         2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (x, ordRay k)))) =
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Orthog.contribution B (centralH n) 1 (dualW n (x, 0)) +
         2 * Orthog.contribution B (centralH n) 1 (dualW n (x, excRay)))) +
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        2 * ∑ k : Fin 12, Orthog.contribution B (centralH n) 1 (dualW n (x, ordRay k))) := by
    simp_rw [Finset.sum_add_distrib]
  have hnd_R : (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * Nat.card (Orthog.radical B (dualW n (x, excRay))) +
         2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k))))) =
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        (Nat.card (Orthog.radical B (dualW n (x, 0))) +
         2 * Nat.card (Orthog.radical B (dualW n (x, excRay))))) +
      (∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → K => isNoDropNZ x j),
        2 * ∑ k : Fin 12, Nat.card (Orthog.radical B (dualW n (x, ordRay k)))) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hdrop_eq, hc0 0, hnd_L, hnd_R, hnd_0e]
  linarith

end MasterSum

end OddSpectrum.Upper.Block11D
