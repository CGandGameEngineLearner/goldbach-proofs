import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartMoves

/- ScoreCounts -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

theorem at_row (h : L.Fits n p) (hi : i < n) :
    row p i = L.code (down S (L.atPos i)) := h i hi

theorem has_iff (hi : i < S.card) : has (L.code A) i = true ↔ L.atPos i ∈ A := by
  rw [bit_has,L.bit_mem hi]

theorem mask_count (A : Finset P) (hn : n ≤ S.card) :
    weightOf (L.code A) n = ((L.pre n).filter fun x => x ∈ A).card := by
  induction n with
  | zero => simp [pre,weightOf]
  | succ n ih =>
    rw [weightOf,add_nat,ih (Nat.le_of_succ_le hn),Bool.cond_eq_ite,L.pre_step,filter_insert]
    have he : L.atPos n ∉ (L.pre n).filter (· ∈ A) := fun h => L.not_in_pre hn (mem_filter.mp h).1
    by_cases h : L.atPos n ∈ A
    · rw [ite_eq_left ((L.has_iff hn).mpr h),ite_eq_left h,card_insert_of_notMem he]
    rw [ite_eq_right (mt (L.has_iff hn).mp h),ite_eq_right h,add_zero]

theorem count_all (ha : A ⊆ L.pre n) (hn : n ≤ S.card) : weightOf (L.code A) n = A.card := by
  rw [L.mask_count A hn]
  apply congrArg Finset.card
  ext x
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨ha h,h⟩⟩

theorem mask_inner (A : Finset P) (hb : B ⊆ S) (hn : n ≤ S.card)
    (hf : L.Fits n p) (hi : i ≤ n) :
    innerCount p (L.code A) (L.code B) i =
    ((L.pre i).filter fun x => x ∈ A ∧ B ⊆ down S x).card := by
  induction i with
  | zero => simp [pre,innerCount]
  | succ i ih =>
    have he : i < S.card := lt_of_lt_of_le hi hn
    rw [innerCount,add_nat,ih (Nat.le_of_succ_le hi),Bool.cond_eq_ite,L.pre_step,filter_insert]
    have ht : (has (L.code A) i && holds (L.code B) (row p i)) = true ↔
        L.atPos i ∈ A ∧ B ⊆ down S (L.atPos i) := by
      rw [Bool.and_eq_true,L.has_iff he,L.at_row hf hi,L.code_holds hb (show down S (L.atPos i) ⊆ S from filter_subset _ _)]
    by_cases h : L.atPos i ∈ A ∧ B ⊆ down S (L.atPos i)
    · rw [ite_eq_left (ht.mpr h),ite_eq_left h,card_insert_of_notMem]
      exact fun e => L.not_in_pre he (mem_filter.mp e).1
    rw [ite_eq_right (mt ht.mp h),ite_eq_right h,add_zero]

theorem nest_count (hn : n ≤ S.card) (h : L.Fits n p) (hi : i < n) (hj : j < n) :
    innerCount p (row p i) (row p j) i = (Door.inner S (L.atPos i) (L.atPos j)).card := by
  rw [L.at_row h hi,L.at_row h hj,L.mask_inner _ (show down S (L.atPos j) ⊆ S from filter_subset _ _) hn h hi.le,Door.inner]
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter]
  exact ⟨And.right,fun hx => ⟨L.pre_down (hi.trans_le hn) hx.1,hx⟩⟩

theorem up_code (hn : n ≤ S.card) (h : L.Fits n p) (hi : i < S.card)
    (hm : m ≤ n) :
    raiseMask p (indexBit i) m = L.code (up (L.pre m) (L.atPos i)) := by
  induction m with
  | zero => simp [raiseMask,pre,up,L.code_empty]
  | succ m ih =>
    rw [raiseMask,add_nat,ih (Nat.le_of_succ_le hm),L.pre_step,Bool.cond_eq_ite]
    have he : holds (indexBit i) (row p m) = true ↔ L.atPos i < L.atPos m := by
      rw [L.bit_atom hi,L.at_row h hm,atom,L.code_holds (singleton_subset_iff.mpr (L.mem hi))
        (show down S (L.atPos m) ⊆ S from filter_subset _ _),singleton_subset_iff]
      simp [down,L.mem hi]
    rw [up,up,filter_insert]
    by_cases e : L.atPos i < L.atPos m
    · rw [ite_eq_left (he.mpr e),ite_eq_left e,L.code_insert,L.bit_atom (lt_of_lt_of_le hm hn)]
      exact fun hx => L.not_in_pre (lt_of_lt_of_le hm hn) (mem_filter.mp hx).1
    rw [ite_eq_right (mt he.mp e),ite_eq_right e,add_zero]

end Balance.Line
end
end

/- ScoreSetup -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

namespace Scenario
variable {L} {g : Goal} (w : L.Scenario g)
include w

theorem cap_le : g.n ≤ 12 := w.cap.trans (by decide)
theorem down_in (hi : i < g.n) : down S (L.atPos i) ⊆ L.pre g.n :=
  Subset.trans (L.pre_down (hi.trans w.enough)) (L.pre_le hi.le)

theorem miss_row (hi : i < g.n) (c : ℤ) :
    L.average g.n (Score.miss (row g.p i) c) = c * lastIn S (down S (L.atPos i)) := by
  rw [L.at_row w.fit hi,L.average_miss w.enough.le (w.down_in hi)]

theorem pair_spec (h : pairOK g i j = true) :
    i < j ∧ j < g.n ∧ Opposed S (L.atPos i) (L.atPos j) := by
  simp only [pairOK,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  have hi := h₁.trans (h₂.trans w.enough)
  refine ⟨h₁,h₂,(L.cases h₁ (h₂.trans w.enough)).resolve_left fun e => ?_⟩
  have hf : has (row g.p j) i = true := by
    rw [L.at_row w.fit h₂,L.has_iff hi]
    exact mem_filter.mpr ⟨L.mem hi,e⟩
  rw [hf] at h₃
  contradiction

theorem nested_spec (hi : i < g.n) (hj : j < g.n) (h : holds (row g.p j) (row g.p i) = true) :
    down S (L.atPos j) ⊆ down S (L.atPos i) := by
  rw [L.at_row w.fit hi,L.at_row w.fit hj] at h
  exact (L.code_holds (A := down S (L.atPos j)) (B := down S (L.atPos i))
    (filter_subset ..) (filter_subset ..)).mp h

theorem later_spec (h : has g.must a = true) : L.occurs g.n (L.decode a) := by
  obtain ⟨C,hc,rfl⟩ := w.need _ (bit_has.mp h)
  rwa [L.decode_code (L.occurs_sub hc)]

theorem clear_spec (hi : i < g.n) (he : ¬raiseMask g.p (indexBit i) g.n = 0) :
    (up (L.pre g.n) (L.atPos i)).Nonempty := by
  rw [L.up_code w.enough.le w.fit (hi.trans w.enough) le_rfl] at he
  exact nonempty_iff_ne_empty.mpr (fun e => he (by rw [e,L.code_empty]))

theorem spread (hi : i < g.n) :
    2*L.h i - lastIn S (down S (L.atPos i)) ≤ firstIn S (up (L.pre g.n) (L.atPos i)) := by
  have hx := L.mem (hi.trans w.enough)
  have hw := wait_alt hx
  have hu : up (L.pre g.n) (L.atPos i) ⊆ up S (L.atPos i) :=
    filter_subset_filter _ (L.pre_sub w.enough.le)
  have he : firstIn S (up S (L.atPos i)) ≤ firstIn S (up (L.pre g.n) (L.atPos i)) :=
    av_mono fun z _ => Nat.cast_le.mpr (entry_mono hu z)
  unfold Line.h
  unfold wait at hw
  linarith only [hw,he]

end Scenario

end Balance.Line
end
end

/- ScoreLaws -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

namespace Scenario
variable {L} {g : Goal} (w : L.Scenario g)
include w

omit w in
theorem isolated_bound (h : isolated p n = true) (hi : i < n) (hr : row p i = 0) : i ≤ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [isolated,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
    by_cases e : i = n
    · subst i
      exact h.2.resolve_right (by rw [hr];decide)
    exact ih h.1 (by omega)

theorem two_law (h : has g.f 0 = true) (hs : isolated g.p g.n = true) : L.h 0 ≤ 3/2 := by
  have he : 1 < S.card := lt_of_lt_of_le (by decide) w.many
  have hi : 0 < S.card := Nat.zero_lt_of_lt he
  apply two_mean (L.mem hi) (L.mem he) (L.ne (by decide) he) _ (L.inverse (by decide) he)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := L.onto hz.1
  have hx := (available_iff hz.1).mp hz
  have hm : i < g.n := by
    by_contra! h'
    have ht := w.absent ∅ ⟨_,h',hi,hx⟩
    rw [L.code_empty,bit_has.mp h] at ht
    contradiction
  have hl := isolated_bound hs hm (by rw [L.at_row w.fit hm,hx,L.code_empty])
  interval_cases i <;> simp

theorem mild_law (hi : i < g.n) (h : has g.must 0 = true) :
    L.h i ≤ Later.slope*(i+1:ℝ) + Later.offset :=
  L.later_min hi w.cap_le (L.later_zero.mp (w.need _ (bit_has.mp h)))

theorem nest_law (hij : i < j) (hj : j < g.n) (o : Opposed S (L.atPos i) (L.atPos j))
    (h : holds (row g.p j) (row g.p i) = true) :
    1/3 + (L.h i - lastIn S (down S (L.atPos j)) +
      innerCount g.p (row g.p i) (row g.p j) i)/4 ≤ L.h j - L.h i := by
  rw [L.nest_count w.enough.le w.fit (hij.trans hj) hj]
  exact Door.nested o (w.nested_spec (hij.trans hj) hj h)

theorem late_law (hi : i < g.n) (hm : has g.must j = true)
    (hj : j < indexBit (g.n - 1)) (hc : weightOf j g.n + 3 ≤ i + 1) :
    L.h i ≤ Later.slope*(i+1:ℝ) + Later.offset + (1-Later.slope)*lastIn S (L.decode j) +
      Later.rate (i+1-weightOf j g.n) * Later.missing S (L.decode j) (L.pre (g.n-1)) := by
  rw [bit_index] at hj
  have hs := L.decode_pre hj
  have he : weightOf j g.n = (L.decode j).card := by
    have ht := L.count_all (Subset.trans hs (L.pre_le (Nat.sub_le g.n 1))) w.enough.le
    rwa [L.code_decode (bits_lo hj ((Nat.sub_le _ _).trans w.enough.le))] at ht
  exact L.later_code hi w.cap_le (w.later_spec hm) hs (by omega) (by omega)

end Scenario

end Balance.Line
end
end

/- ScoreBasic -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

namespace Scenario
variable {L} {g : Goal} (w : L.Scenario g)
include w

omit w in
theorem value_amount (a b : ℕ) : (amount a b:ℝ) = (a:ℝ)*b := by
  change ((↑(a*b):ℤ):ℝ) = _
  rw [Int.cast_natCast,Nat.cast_mul]

theorem score_high (hi : i < g.n) (j k : ℕ) :
    L.average g.n (ticket g .high i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le hi,L.average_const,Int.cast_neg,
    value_amount,tallPrice,add_nat,mul_nat]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (L.high (hi.trans w.enough)) (Nat.cast_nonneg (α := ℝ) k)]

theorem score_mild (hi : i < g.n) (h : has g.must 0 = true) (j k : ℕ) :
    L.average g.n (ticket g .mild i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le hi,L.average_const,Int.cast_neg,
    value_amount,mildPrice,add_nat,mul_nat]
  have ht := w.mild_law hi h
  unfold Later.slope Later.offset at ht
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]

theorem score_two (h : has g.f 0 = true) (hs : isolated g.p g.n = true) (j k : ℕ) :
    L.average g.n (ticket g .two 0 j k) ≤ 0 := by
  have hi : 0 < g.n := w.nz
  simp only [ticket,L.average_plus,L.average_mark w.enough.le hi,L.average_const,Int.cast_neg,
    value_amount]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (w.two_law h hs) (Nat.cast_nonneg (α := ℝ) k)]

theorem score_inv (hij : i < j) (hj : j < g.n) (k : ℕ) :
    L.average g.n (ticket g .inv i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_turn w.enough.le hij hj,L.average_const,Int.cast_neg,
    value_amount]
  push_cast
  have he := L.inverse hij (hj.trans w.enough)
  linarith only [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) k)]

theorem score_spread (hi : i < g.n) (he : ¬raiseMask g.p (indexBit i) g.n = 0) (j k : ℕ) :
    L.average g.n (ticket g .spread i j k) ≤ 0 := by
  have hu : up (L.pre g.n) (L.atPos i) ⊆ L.pre g.n := filter_subset _ _
  simp only [ticket,L.average_plus,L.average_mark w.enough.le hi,w.miss_row hi,
    L.up_code w.enough.le w.fit (hi.trans w.enough) le_rfl,
    L.average_clear w.enough.le hu (w.clear_spec hi he),Int.cast_neg,value_amount]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (w.spread hi) (Nat.cast_nonneg (α := ℝ) k)]

end Scenario

end Balance.Line
end
end

/- ScorePair -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

namespace Scenario
variable {L} {g : Goal} (w : L.Scenario g)
include w

theorem score_nest (hij : i < j) (hj : j < g.n) (o : Opposed S (L.atPos i) (L.atPos j))
    (h : holds (row g.p j) (row g.p i) = true) (k : ℕ) :
    L.average g.n (ticket g .nest i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le (hij.trans hj),
    L.average_mark w.enough.le hj,w.miss_row hj,L.average_const,Int.cast_neg,
    value_amount,add_nat,mul_nat]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (w.nest_law hij hj o h) (Nat.cast_nonneg (α := ℝ) k)]

theorem score_both (hij : i < j) (hj : j < g.n) (k : ℕ) :
    L.average g.n (ticket g .both i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le (hij.trans hj),
    L.average_mark w.enough.le hj,w.miss_row (hij.trans hj),w.miss_row hj,
    L.average_const,Int.cast_neg,value_amount]
  push_cast
  have he := (L.pair hij (hj.trans w.enough)).b2_0
  unfold Line.w wait Line.h at he
  unfold Line.h
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]

theorem score_lft (hij : i < j) (hj : j < g.n) (k : ℕ) :
    L.average g.n (ticket g .lft i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le (hij.trans hj),
    L.average_mark w.enough.le hj,w.miss_row (hij.trans hj),L.average_const,
    Int.cast_neg,value_amount]
  push_cast
  have he := (L.pair hij (hj.trans w.enough)).b1_0
  have hl : 0.453 + 0.0938 * L.w i ≤ L.h j - L.h i := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ (L.w j)) (by norm_num)) _) he
  unfold Line.w wait Line.h at hl
  unfold Line.h
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

theorem score_rgt (hij : i < j) (hj : j < g.n) (k : ℕ) :
    L.average g.n (ticket g .rgt i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le (hij.trans hj),
    L.average_mark w.enough.le hj,w.miss_row hj,L.average_const,
    Int.cast_neg,value_amount]
  push_cast
  have he := (L.pair hij (hj.trans w.enough)).b1_0
  have hl : 0.453 + 0.0938 * L.w j ≤ L.h j - L.h i := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right (L.w i) _) (by norm_num)) _) he
  unfold Line.w wait Line.h at hl
  unfold Line.h
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

theorem score_five (hij : i < j) (hj : j < g.n) (o : Opposed S (L.atPos i) (L.atPos j)) (k : ℕ) :
    L.average g.n (ticket g .five i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le (hij.trans hj),
    L.average_mark w.enough.le hj,L.average_turn w.enough.le hij hj,L.average_const,
    Int.cast_neg,value_amount]
  push_cast
  have he := o.prof.comparison
  unfold Line.h
  unfold delta at he
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]

end Scenario

end Balance.Line
end
end

/- ScoreTail -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

namespace Scenario
variable {L} {g : Goal} (w : L.Scenario g)
include w

omit w in
theorem gap_price (d : ℕ) : (gapPrice d:ℝ) ≤ 54690000*phi d := by
  have h₁ : 2*(d:ℝ)/3 ≤ phi d := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : 3*(d:ℝ)/4-1/6 ≤ phi d := (le_max_right _ _).trans (le_max_left _ _)
  rw [gapPrice,Bool.cond_eq_ite]
  split
  · rw [mul_nat]
    push_cast
    linarith only [h₁]
  rename_i h
  have hl : ¬d ≤ 2 := mt Nat.ble_eq.mpr h
  rw [sub_nat,mul_nat,Nat.cast_sub (by omega)]
  push_cast
  linarith only [h₂]

theorem score_gap (hij : i < j) (hj : j < g.n) (k : ℕ) :
    L.average g.n (ticket g .gap i j k) ≤ 0 := by
  simp only [ticket,L.average_plus,L.average_mark w.enough.le (hij.trans hj),
    L.average_mark w.enough.le hj,L.average_const,Int.cast_neg,value_amount,sub_nat]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (gap_price (j-i)) (Nat.cast_nonneg (α := ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_left (L.phi_bound hij.le (hj.trans w.enough))
    (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h₁,h₂]

theorem score_late (hi : i < g.n) (hm : has g.must j = true)
    (hj : j < indexBit (g.n - 1)) (hc : weightOf j g.n + 3 ≤ i + 1) (k : ℕ) :
    L.average g.n (ticket g .late i j k) ≤ 0 := by
  have ht := w.late_law hi hm hj hc
  rw [bit_index] at hj
  have hs := Subset.trans (L.decode_pre hj) (L.pre_le (Nat.sub_le g.n 1))
  have he := L.code_decode (bits_lo hj ((Nat.sub_le _ _).trans w.enough.le))
  have ha := fun c => L.average_miss w.enough.le hs c
  have hb := fun c => L.average_late w.nz w.enough.le hs c
  simp only [he] at ha hb
  simp only [ticket,L.average_plus,L.average_mark w.enough.le hi,ha,hb,L.average_const,
    value_amount,Int.cast_neg,mildPrice,add_nat,mul_nat,sub_nat]
  push_cast
  unfold Later.slope Later.offset Later.rate at ht
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]

end Scenario

end Balance.Line
end
end

/- ScoreValid -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

namespace Scenario
variable {L} {g : Goal} (w : L.Scenario g)
include w

theorem score_valid {t : Kind} (h : validKind g t i j = true) (k : ℕ) :
    L.average g.n (ticket g t i j k) ≤ 0 := by
  unfold validKind at h
  rw [Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨hi,h⟩ := h
  cases t
  · obtain ⟨h₁,h₂,_⟩ := w.pair_spec h
    exact w.score_inv h₁ h₂ k
  · refine w.score_spread hi ?_ j k
    intro he
    change (!Nat.beq (raiseMask g.p (indexBit i) g.n) 0) = true at h
    rw [he] at h
    contradiction
  · exact w.score_high hi j k
  · exact w.score_mild hi h j k
  · simp only [Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨rfl,_⟩,hf⟩,_⟩,hs⟩ := h
    exact w.score_two hf hs j k
  · simp only [Bool.and_eq_true] at h
    obtain ⟨h₁,h₂,h₃⟩ := w.pair_spec h.1
    exact w.score_nest h₁ h₂ h₃ h.2 k
  · obtain ⟨h₁,h₂,_⟩ := w.pair_spec h
    exact w.score_both h₁ h₂ k
  · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
    exact w.score_late hi h.1.1 h.1.2 h.2 k
  · obtain ⟨h₁,h₂,_⟩ := w.pair_spec h
    exact w.score_lft h₁ h₂ k
  · obtain ⟨h₁,h₂,_⟩ := w.pair_spec h
    exact w.score_rgt h₁ h₂ k
  · obtain ⟨h₁,h₂,_⟩ := w.pair_spec h
    exact w.score_gap h₁ h₂ k
  · obtain ⟨h₁,h₂,h₃⟩ := w.pair_spec h
    exact w.score_five h₁ h₂ h₃ k

theorem bundle_ok {q : ℕ} (h : inspectAll g m q = true) :
    L.average g.n (bundle g m q) ≤ 0 := by
  induction m generalizing q with
  | zero => rw [bundle,L.average_const];simp
  | succ m ih =>
    rw [inspectAll,Bool.and_eq_true] at h
    rw [bundle,L.average_plus]
    exact add_nonpos (w.score_valid h.1 _) (ih h.2)

theorem reject {v : Witness} (h : confirm g v = true) : False := by
  rw [confirm,Bool.and_eq_true] at h
  exact (L.positive_check w h.2).not_ge (w.bundle_ok h.1)

end Scenario

end Balance.Line
end
end

/- ScenarioPath -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

theorem compelled (w : L.Scenario childGoal) : L.Scenario (requireCode childGoal 1) := by
  have hm := w.many
  have hc : 2 < S.card := by omega
  have h₁ : L.code (down S (L.atPos 1)) = 0 :=
    (w.fit 1 (by decide)).symm.trans (by decide +kernel)
  have h₂ : L.code (down S (L.atPos 2)) = 1 :=
    (w.fit 2 (by decide)).symm.trans (by decide +kernel)
  have h₃ : L.code {L.atPos 0} = 1 := (L.atom_at (by omega : 0 < S.card)).trans (by decide)
  have he := (L.code_eq (show down S (L.atPos 1) ⊆ S from filter_subset _ _) (empty_subset _)).mp
    (h₁.trans L.code_empty.symm)
  have hf := (L.code_eq (show down S (L.atPos 2) ⊆ S from filter_subset _ _)
    (singleton_subset_iff.mpr (L.mem (by omega : 0 < S.card)))).mp (h₂.trans h₃.symm)
  have hn : ¬L.occurs 3 ∅ := by
    intro h
    have ht := w.absent ∅ h
    rw [L.code_empty] at ht
    contradiction
  exact w.require ⟨_,L.child hc he hf hn,h₃⟩

def reachable (s : List Goal) := ∃ g ∈ s, L.Scenario g

theorem one_reachable {s : List Goal} {g : Goal} :
    L.reachable (g::s) ↔ L.Scenario g ∨ L.reachable s := by
  unfold reachable
  simp only [List.exists_mem_cons_iff]

theorem follow (done : ∀ g w, L.Scenario g → confirm g w = true → False)
    {s t : List Goal} {l : List Move} (h : walk t l s = true) (hv : verified l = true)
    (hs : L.reachable s) : L.reachable t := by
  induction l generalizing s with
  | nil =>
    rw [walk] at h
    exact same_list h ▸ hs
  | cons a l ih =>
    cases s with
    | nil => simp [reachable] at hs
    | cons g s =>
      rw [one_reachable] at hs
      cases a with
      | fork =>
        rw [walk,Bool.and_eq_true,Nat.blt_eq] at h
        apply ih h.2 hv
        rcases hs with hg|⟨g,hg,hg'⟩
        · obtain ⟨a,ha,he⟩ := hg.fork h.1
          exact ⟨a,List.mem_append_left _ ha,he⟩
        exact ⟨g,List.mem_append_right _ hg,hg'⟩
      | split a =>
        rw [walk] at h
        apply ih h hv
        rw [one_reachable,one_reachable]
        rcases hs with hg|hs
        · by_cases hm : L.later g.n a
          · exact .inl (hg.require hm)
          exact .inr (.inl (hg.forbid hm))
        exact .inr (.inr hs)
      | force =>
        rw [walk,Bool.and_eq_true,same_eq] at h
        apply ih h.2 hv
        rw [one_reachable]
        exact hs.imp_left (fun hg => by rw [h.1] at hg ⊢;exact L.compelled hg)
      | done g' w =>
        rw [walk,Bool.and_eq_true,same_eq] at h
        rw [verified,Bool.and_eq_true] at hv
        exact ih h.2 hv.2 (hs.resolve_left (fun hg => done _ _ (h.1 ▸ hg) hv.1))

theorem traverse (done : ∀ g w, L.Scenario g → confirm g w = true → False)
    {s t : List Goal} (route : Route s t) : L.reachable s → L.reachable t := by
  induction route with
  | batch l h hv => exact L.follow done h hv
  | chain _ _ i j => exact j ∘ i

theorem impossible (route : Route [firstGoal] []) (hc : 12 ≤ S.card)
    (he : L.occurs 1 ∅) (done : ∀ g w, L.Scenario g → confirm g w = true → False) : False := by
  have h := L.traverse done route ⟨_,List.mem_cons_self,L.initial hc he⟩
  simp [reachable] at h

end Balance.Line
end
end

/- Conclusion -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y z : P} {u v w : List P} {i j k m n : ℕ}

open Packet

/-- The branch proof rules out every long separated poset with the requisite initial segment. -/
theorem total_of_separated (path : Route [firstGoal] []) (h : separated S) :
    ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a := by
  apply by_long_line _ h
  intro Q _ _ T L hc he
  exact L.impossible path hc he fun _ _ w hh => w.reject hh

/-- Balance in the order-homomorphism formulation, parametrized by the finite proof. -/
theorem balanced (path : Route [firstGoal] []) (Q : Type) [Finite Q] [PartialOrder Q]
    (hne : ¬ Std.Total (α := Q) (· ≤ ·)) (E : Set (OrderHom Q ℕ))
    (he : ∀ f : OrderHom Q ℕ, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q, (({f ∈ E | f x < f y}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3) (2/3) := by
  classical
  letI := Fintype.ofFinite Q
  apply balance_maps _ E he
  intro h
  exact hne ⟨fun x y => total_of_separated path h x (mem_univ _) y (mem_univ _)⟩

end Balance
end
end
