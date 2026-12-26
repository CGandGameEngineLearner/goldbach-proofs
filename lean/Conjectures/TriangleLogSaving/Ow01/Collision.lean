import Conjectures.TriangleLogSaving.Ow01.Frame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset

/- Two independent directions annihilated off rows 113, 148 and 163.
   The center has weight 162 at point 37 and unit weight elsewhere. -/
private def owcX (i : ℕ) : ℤ :=
  (((0x7fff21e77fff96418000de1980007430800069bf7fffc46980003b977ffec8f1800058c97fff8bd07fffc0c07fffc20380003f408001153a800096bd80003dfd8001370f7fff8dee800069f6800000007fff960a800000008000721280002bf9800052c87fffad387ffeeac67fffa737800110727ffda3bc7fffd40780016cae8001370f7fff437f800039697fff5eac7fffd54a7fff8bd07fff1f6c7ffff1cf7ffdd1fc8000000080003dfd7ffec8f1800112f57ffeeac67fff56ca800074307fff694380000e418000000080003f408000de197fff21e7800000007fff964180003b977ffe93527fffc0c07fff960a8001370f800069f67ffec8f17fff69438000721280002ab67fffc2037fff8bd08001153a8000bc817fff8dee7fffc4697fffd4077fffa7378000743080022e04800058c980025c4480003f407ffe541280002bf980000e317fffc697800096bd80003dfd7ffec8f18001370f8000a1548000de19800069bf7fff960a7fffad38800052c87fff9641800000007ffeeac67ffeef8e8001370f7ffff1bf7fffc2037fff21e77ffec8f18001153a8000e0947fff694380003b978000a936800069f6800096bd800072128000bc817fffc6978001a306800105df80025c447fffb8a47fffad388000a1548002cb127fffd4077fff68e680000000800000007ffffc677fffc459800052c87fff74af80000b587ffeada07ffeef8e80002bf97fffa737800058c97ffff4a880000e317fffe5677fffec858000e0947ffe93527ffec8f180003ae88000223280002ab6800072227ffff1bf8001370f80015b81800055118000b87a7ffff5377fffe4378000f50f7fff64af80022e047ffe519480000c0c7fffe5078001e2ed7ffeef8e7fffd43b7ffdb87b7ffddd3b800000007fff29ce7ffe45257fffa7377fff31427fff78258000a9367fff108180002ab6 >>> (32*i)) % 2^32 : ℕ) : ℤ) - 2147483648

private def owcY (i : ℕ) : ℤ :=
  (((0x800003658000027b7ffffc9b7ffffe0e7ffffd85800000d77fffff29800004af7ffffe1f800001f2800001e2800001237ffffe1e7ffffb8a7ffffdc17ffffedd7ffffb51800001b47ffffe1e800000007fffffaa800000007ffffe4c7fffff417ffffeb28000014e80000476800001e17fffface8000099c800000bf7ffffa487ffffb51800002597fffffb98000019280000000800001f2800003748000017d800008e0800000007ffffedd800004af7ffffbf9800004768000018c7ffffe0e8000023f7ffffe31800000007ffffe1e7ffffc9b80000365800000008000027b7fffff29800005b8800001e2800001e27ffffb5180000056800004af8000023f7ffffe4c8000000080000123800001f27ffffb8a7ffffda7800001b4800000d7800000bf800001e17ffffe0e7ffff7207ffffe1f7ffff6647ffffe1e8000079a7fffff417ffffe83800000477ffffdc17ffffedd800004af7ffffb517ffffe6e7ffffc9b7ffffd85800001e28000014e7ffffeb28000027b8000000080000476800005327ffffb51800001cf8000012380000365800004af7ffffb8a7ffffc8c8000023f7fffff297ffffe74800000567ffffdc17ffffe4c7ffffda7800000477ffff9647ffffa777ffff664800001b48000014e7ffffe6e7ffff2b4800000bf800001828000000080000000800000b9800001297ffffeb2800002177fffffd48000076e800005327fffff41800001e17ffffe1f8000002c7ffffe838000021d7ffffe6f7ffffc8c800005b8800004af7ffffd5c80000084800000007ffffe88800001cf7ffffb517ffff8117fffffb57ffffca07fffffd78000006f7ffffb358000031b7ffff720800004c67fffff6a800000277ffff815800005328000013b8000098b8000082180000000800002508000069d800001e180000478800001577ffffe74800001cd80000000 >>> (32*i)) % 2^32 : ℕ) : ℤ) - 2147483648

private def owcM (i : ℕ) : ℤ := if i = 37 then 162 else 1

private def owcSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => owcSum f n + f n

private def owcSparse (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, a =>
    if a = 0 then 0 else
    let i := a.log2
    f i + owcSparse f n (a - (1 <<< i))

private def owcTest : Bool :=
  ((owcSum owcX 171 == 0) && (owcSum owcY 171 == 0) && (owcSum owcM 171 == 332)) &&
  (List.range 181).all fun i =>
    (owcSparse owcM 171 (ouRM i) == 166) ||
    ((owcSparse owcX 171 (ouRM i) == 0) && (owcSparse owcY 171 (ouRM i) == 0))

set_option maxRecDepth 120000 in
set_option maxHeartbeats 5000000 in
private theorem owcChecked : owcTest = true := by decide +kernel

private theorem owcSum_eq (f : ℕ → ℤ) (n : ℕ) :
    owcSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [owcSum]
  | succ n ih => rw [owcSum,ih,sum_range_succ]

private theorem owcSparse_sum (f : ℕ → ℤ) (n a : ℕ) (hn : n ≤ 171) (ha : a < 2^n) :
    owcSparse f n a = ∑ i ∈ range 171, if a.testBit i then f i else 0 := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    simp [ha0,owcSparse]
  | succ n ih =>
    by_cases ha0 : a = 0
    · simp [ha0,owcSparse]
    let k := a.log2
    let b := a - 2^k
    have hk : k < n+1 := (Nat.log2_lt ha0).mpr ha
    have hle : 2^k ≤ a := Nat.log2_self_le ha0
    have hlt : a < 2^(k+1) := Nat.lt_log2_self
    have hbl : b < 2^k := by
      rw [Nat.two_pow_succ] at hlt
      dsimp only [b]
      omega
    have hb : b < 2^n := lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by decide) (by omega))
    have hkm : k ∈ range 171 := mem_range.mpr (by omega)
    have heq : f k = ∑ i ∈ range 171, if i = k then f i else 0 := by
      simp [hkm]
    rw [owcSparse, ite_eq_right ha0]
    simp only [Nat.shiftLeft_eq, one_mul]
    change f k + owcSparse f n b = _
    rw [heq, ih b (by omega) hb, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i k with h|h|h
    · have ha' : a.testBit i = b.testBit i := by
        have ht := Nat.testBit_two_pow_add_gt h b
        rwa [show 2^k + b = a from Nat.add_sub_of_le hle] at ht
      rw [ha', ite_eq_right (ne_of_lt h), zero_add]
    · subst i
      rw [ite_eq_left rfl, Nat.testBit_lt_two_pow hbl, Nat.testBit_log2 ha0]
      simp
    · have ha' : a < 2^i := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h)
      have hb' : b < 2^i := lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by decide) h.le)
      simp [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb', ne_of_gt h]

private def owcR (f : ℕ → ℤ) (x : ℕ) : ℝ := f x

private theorem owcEval_real {i : ℕ} {f : ℕ → ℤ} {s t : ℤ}
    (hs : ∑ j ∈ range 171, f j = s)
    (ht : owcSparse f 171 (ouRM i) = t) (hst : s = 2 * t) :
    ouLin (ouRow i) (owcR f) = 0 := by
  have hb : ouRM i < 2^171 := Nat.mod_lt _ (by decide)
  rw [owcSparse_sum f _ _ le_rfl hb] at ht
  have h : ∑ x ∈ range 171, (if (ouRM i).testBit x then -f x else f x) = 0 := by
    calc
      _ = (∑ x ∈ range 171, f x) - 2 *
          (∑ x ∈ range 171, if (ouRM i).testBit x then f x else 0) := by
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        split <;> ring
      _ = 0 := by rw [hs,ht,hst,sub_self]
  have h' := congrArg (fun a : ℤ => (a : ℝ)) h
  simp only [Int.cast_sum,Int.cast_zero] at h'
  refine Eq.trans ?_ h'
  refine sum_congr rfl fun x hx => ?_
  by_cases hm : (ouRM i).testBit x = true
  · simp only [owcR,ouRow,mem_filter,hx,hm,and_self,ite_true,Int.cast_neg]
  · simp [owcR,ouRow,hx,hm]

private theorem owcFacts :
    ((∑ x ∈ range 171, owcR owcX x) = 0 ∧ (∑ x ∈ range 171, owcR owcY x) = 0) ∧
    ∀ C ∈ (range 181).image ouRow, ouLin C (owcR owcM) = 0 ∨
      (ouLin C (owcR owcX) = 0 ∧ ouLin C (owcR owcY) = 0) := by
  have h := owcChecked
  simp only [owcTest,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.mem_range,beq_iff_eq,owcSum_eq] at h
  refine ⟨?_,?_⟩
  · simp only [owcR,← Int.cast_sum,h.1.1.1,h.1.1.2,Int.cast_zero,and_self]
  · intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    rcases h.2 i (mem_range.mp hi) with h0|⟨h1,h2⟩
    · exact Or.inl (owcEval_real h.1.2 h0 (by decide))
    · exact Or.inr ⟨owcEval_real h.1.1.1 h1 (by decide),owcEval_real h.1.1.2 h2 (by decide)⟩

private theorem owcMix (C : Finset ℕ) (f g : ℕ → ℝ) (p q : ℝ) :
    ouLin C (fun i => p * f i + q * g i) = p * ouLin C f + q * ouLin C g := by
  unfold ouLin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

private theorem owcDot (a f g : ℕ → ℝ) (p q : ℝ) :
    (∑ x ∈ range 171, a x * (p * f x + q * g x)) =
      p * (∑ x ∈ range 171, a x * f x) + q * (∑ x ∈ range 171, a x * g x) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

private theorem owcIndependent {p q : ℝ} (hne : p ≠ 0 ∨ q ≠ 0) :
    ¬ (∀ i ∈ range 171, p * owcR owcX i + q * owcR owcY i = 0) := by
  intro h
  have hs : owcX 0 = 10934 ∧ owcY 0 = 0 ∧ owcX 1 = -61311 ∧ owcY 1 = 461 := by
    decide +kernel
  have u := h 0 (by decide)
  have v := h 1 (by decide)
  simp only [owcR,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2] at u v
  norm_num at u v
  rcases hne with hne|hne
  · apply hne
    linarith
  · apply hne
    linarith

theorem owCollision (a : ℕ → ℝ) :
    ∃ w v : ℕ → ℝ, (∀ x ∈ range 171, 0 < w x) ∧ (∀ x ∈ range 171, 0 < v x) ∧
      ¬ (∀ x ∈ range 171, w x = v x) ∧
      (∀ C ∈ (range 181).image ouRow, (ouLin C w)^2 = (ouLin C v)^2) ∧
      (∑ x ∈ range 171, w x) = (∑ x ∈ range 171, v x) ∧
      (∑ x ∈ range 171, a x * w x) = (∑ x ∈ range 171, a x * v x) := by
  let X := owcR owcX
  let Y := owcR owcY
  let m := owcR owcM
  let A := ∑ x ∈ range 171, a x * X x
  let B := ∑ x ∈ range 171, a x * Y x
  obtain ⟨p,q,hne,hpq⟩ : ∃ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧ p * A + q * B = 0 := by
    by_cases h : A = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by rw [h]; ring⟩
    · exact ⟨-B,A,Or.inr h,by ring⟩
  let d : ℕ → ℝ := fun i => p * X i + q * Y i
  have htot : ∑ x ∈ range 171, d x = 0 := by
    dsimp only [d,X,Y]
    rw [sum_add_distrib,← mul_sum,← mul_sum,owcFacts.1.1,owcFacts.1.2]
    ring
  have hdot : ∑ x ∈ range 171, a x * d x = 0 := by
    rw [show (∑ x ∈ range 171, a x * d x) = p * A + q * B from owcDot a X Y p q]
    exact hpq
  obtain ⟨k,_,hk⟩ := exists_max_image (range 171) (fun i => |d i|) ⟨0,by decide⟩
  let b := |d k| + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hlarge (x : ℕ) (hx : x ∈ range 171) : |d x| < b * m x := by
    have hxm : 1 ≤ m x := by
      dsimp only [m,owcR,owcM]
      split <;> norm_num
    have hxb : |d x| < b := lt_of_le_of_lt (hk x hx) (lt_add_one _)
    exact lt_of_lt_of_le hxb (le_mul_of_one_le_right hb.le hxm)
  refine ⟨fun x => b * m x + 1 * d x, fun x => b * m x + (-1) * d x,
    ?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h := (abs_lt.mp (hlarge x hx)).1
    linarith
  · intro x hx
    have h := (abs_lt.mp (hlarge x hx)).2
    linarith
  · intro he
    apply owcIndependent hne
    intro x hx
    change d x = 0
    have h := he x hx
    linarith
  · intro C hC
    rw [owcMix C m d b 1,owcMix C m d b (-1)]
    rcases owcFacts.2 C hC with hm|⟨hX,hY⟩
    · change ouLin C m = 0 at hm
      rw [hm]
      ring
    · have hd : ouLin C d = 0 := by
        dsimp only [d,X,Y]
        rw [owcMix,hX,hY]
        ring
      rw [hd]
      ring
  · rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,htot]
    ring
  · rw [owcDot a m d b 1,owcDot a m d b (-1),hdot]
    ring
