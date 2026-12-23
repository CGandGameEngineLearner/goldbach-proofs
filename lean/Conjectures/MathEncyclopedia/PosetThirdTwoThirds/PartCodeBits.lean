import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartExteriorWords

/- CodeBits -/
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

def prefixCode (A : Finset P) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixCode A n + if L.atPos n ∈ A then 2^n else 0

def code (A : Finset P) := L.prefixCode A S.card
def decode (a : ℕ) := ((range S.card).filter fun i => a.testBit i = true).image L.atPos
def atom (x : P) := L.code {x}

theorem prefix_lt (A : Finset P) (n : ℕ) : L.prefixCode A n < 2^n := by
  induction n with
  | zero => simp [prefixCode]
  | succ n ih =>
    rw [prefixCode,pow_succ,mul_two]
    split <;> omega

theorem prefix_bit (A : Finset P) (n i : ℕ) :
    (L.prefixCode A n).testBit i = true ↔ i < n ∧ L.atPos i ∈ A := by
  induction n with
  | zero => simp [prefixCode]
  | succ n ih =>
    rw [prefixCode]
    by_cases h : L.atPos n ∈ A
    · rw [ite_eq_left h,← Nat.or_two_pow_eq_add_of_lt (L.prefix_lt _ _),
        Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
      by_cases e : n = i
      · subst i;simp [h]
      simp only [e,or_false,show (i < n+1) = (i < n) from propext (by omega)]
    rw [ite_eq_right h,add_zero,ih]
    by_cases e : n = i
    · subst i;simp [h]
    rw [show (i < n+1) = (i < n) from propext (by omega)]

theorem code_lt (A : Finset P) : L.code A < 2^S.card := L.prefix_lt _ _
theorem code_bit (A : Finset P) (i : ℕ) :
    (L.code A).testBit i = true ↔ i < S.card ∧ L.atPos i ∈ A := L.prefix_bit _ _ _

theorem bit_mem (hi : i < S.card) : (L.code A).testBit i = true ↔ L.atPos i ∈ A := by
  rw [L.code_bit,and_iff_right hi]

theorem decode_mem : x ∈ L.decode a ↔ ∃ i, i < S.card ∧ a.testBit i = true ∧ L.atPos i = x := by
  simp only [decode,mem_image,mem_filter,mem_range,and_assoc]

theorem decode_inside (a : ℕ) : L.decode a ⊆ S := by
  intro x hx
  obtain ⟨i,hi,_,rfl⟩ := L.decode_mem.mp hx
  exact L.mem hi

theorem decode_bit (hi : i < S.card) : L.atPos i ∈ L.decode a ↔ a.testBit i = true := by
  rw [decode_mem]
  refine ⟨?_,fun h => ⟨i,hi,h,rfl⟩⟩
  rintro ⟨j,hj,h,e⟩
  rwa [← L.unique hj hi e]

theorem decode_code (ha : A ⊆ S) : L.decode (L.code A) = A := by
  ext x
  rw [decode_mem]
  constructor
  · rintro ⟨i,hi,h,rfl⟩
    exact (L.bit_mem hi).mp h
  intro hx
  obtain ⟨i,hi,rfl⟩ := L.onto (ha hx)
  exact ⟨i,hi,(L.bit_mem hi).mpr hx,rfl⟩

theorem code_decode (ha : a < 2^S.card) : L.code (L.decode a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < S.card
  · exact Bool.eq_iff_iff.mpr ((L.bit_mem hi).trans (L.decode_bit hi))
  have he := two_pow (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((L.code_lt _).trans_le he),
    Nat.testBit_lt_two_pow (ha.trans_le he)]

end Balance.Line
end
end

/- CodeSet -/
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

theorem code_eq (ha : A ⊆ S) (hb : B ⊆ S) : L.code A = L.code B ↔ A = B :=
  ⟨fun h => by rw [← L.decode_code ha,h,L.decode_code hb],fun h => congrArg _ h⟩

theorem code_empty : L.code ∅ = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [code_bit]

theorem code_and (A B : Finset P) : L.code A &&& L.code B = L.code (A ∩ B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,code_bit,code_bit,code_bit,mem_inter]
  tauto

theorem code_holds (ha : A ⊆ S) (_hb : B ⊆ S) :
    holds (L.code A) (L.code B) = true ↔ A ⊆ B := by
  rw [val_holds,L.code_and,L.code_eq (Subset.trans inter_subset_left ha) ha,inter_eq_left]

theorem code_dis (ha : A ⊆ S) (B : Finset P) :
    dis (L.code A) (L.code B) = true ↔ Disjoint A B := by
  rw [val_dis,L.code_and,← L.code_empty,L.code_eq (Subset.trans inter_subset_left ha)
    (empty_subset _),disjoint_iff_inter_eq_empty]

theorem code_le (ha : A ⊆ B) (hb : B ⊆ S) : L.code A ≤ L.code B := by
  have ht := val_holds.mp ((L.code_holds (Subset.trans ha hb) hb).mpr ha)
  exact ht ▸ Nat.and_le_right (n := L.code A)

theorem code_strict (ha : A ⊂ B) (hb : B ⊆ S) : L.code A < L.code B :=
  lt_of_le_of_ne (L.code_le ha.1 hb)
    (fun he => ha.2 ((L.code_eq (Subset.trans ha.1 hb) hb).mp he).symm.subset)

theorem prefix_plus (ha : Disjoint A B) (n : ℕ) :
    L.prefixCode (A ∪ B) n = L.prefixCode A n + L.prefixCode B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixCode,prefixCode,prefixCode,ih]
    by_cases hx : L.atPos n ∈ A
    · have hy := disjoint_left.mp ha hx
      simp [hx,hy]
      omega
    simp [hx,Nat.add_assoc]

theorem code_plus (ha : Disjoint A B) : L.code (A ∪ B) = L.code A + L.code B :=
  L.prefix_plus ha _

theorem code_diff (ha : A ⊆ B) : L.code B - L.code A = L.code (B \ A) := by
  have h := L.code_plus (show Disjoint A (B \ A) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset ha] at h
  omega

theorem code_insert (hx : x ∉ A) : L.code (insert x A) = L.code A + L.atom x := by
  rw [← union_singleton]
  exact L.code_plus (disjoint_singleton_right.mpr hx)

theorem atom_at (hi : i < S.card) : L.atom (L.atPos i) = 2^i := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [atom,code_bit,mem_singleton,Nat.testBit_two_pow,decide_eq_true_eq]
  exact ⟨fun h => L.unique hi h.1 h.2.symm,fun h => h ▸ ⟨hi,rfl⟩⟩

theorem atom_eq (hx : x ∈ S) (hy : y ∈ S) : L.atom x = L.atom y ↔ x = y := by
  rw [atom,atom,L.code_eq (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy),
    singleton_inj]

end Balance.Line
end
end

/- CodePre -/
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

theorem code_pre (hn : n ≤ S.card) : L.code (L.pre n) = lo n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [code_bit,val_lo,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨fun h => (L.pre_iff h.1 hn).mp h.2,fun h =>
    ⟨h.trans_le hn,L.in_pre h⟩⟩

theorem pre_le (hm : m ≤ n) : L.pre m ⊆ L.pre n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := L.pre_mem.mp hx
  exact L.in_pre (hi.trans_le hm)

theorem code_bound (ha : A ⊆ L.pre n) (hn : n ≤ S.card) : L.code A < 2^n := by
  have h := L.code_le ha (L.pre_sub hn)
  rw [L.code_pre hn] at h
  exact h.trans_lt (lo_lt n)

theorem decode_pre (ha : a < 2^n) : L.decode a ⊆ L.pre n := by
  intro x hx
  obtain ⟨i,_,he,rfl⟩ := L.decode_mem.mp hx
  apply L.in_pre
  by_contra! h
  rw [Nat.testBit_lt_two_pow (ha.trans_le (two_pow h))] at he
  contradiction

theorem pre_down (hi : i < S.card) : down S (L.atPos i) ⊆ L.pre i := by
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨j,hj,rfl⟩ := L.onto hx
  exact L.in_pre (L.index_lt hj hi h)

theorem lower_down (hi : i < S.card) : Lower (L.pre i) (down S (L.atPos i)) := by
  refine ⟨L.pre_down hi,?_⟩
  intro x hx y hy e
  exact mem_filter.mpr ⟨L.pre_sub hi.le hx,lt_of_le_of_lt e (mem_filter.mp hy).2⟩

theorem pre_step (n : ℕ) : L.pre (n+1) = insert (L.atPos n) (L.pre n) := by
  rw [pre,pre,range_add_one,image_insert]

theorem not_in_pre (hn : n < S.card) : L.atPos n ∉ L.pre n := by
  rw [L.pre_iff hn hn.le]
  exact lt_irrefl _

theorem pre_erase (hn : 0 < n) (hl : n ≤ S.card) :
    (L.pre n).erase (L.atPos (n-1)) = L.pre (n-1) := by
  obtain _|n := n
  · omega
  rw [pre_step,Nat.add_sub_cancel,erase_insert (L.not_in_pre hl)]

theorem code_power (ha : A ⊆ S) (he : L.code A = 2^i) : A = {L.atPos i} := by
  have hi : i < S.card := by
    by_contra! h
    exact (L.code_lt A).not_ge (he.symm ▸ two_pow h)
  exact (L.code_eq ha (singleton_subset_iff.mpr (L.mem hi))).mp (he.trans (L.atom_at hi).symm)

theorem single_iff (hj : Lower I J) (hh : Lower I H) (hi : I ⊆ S) (hs : J ⊂ H) :
    single (L.code H - L.code J) = true ↔ ∃ x ∈ choices I J, insert x J = H := by
  have h₁ := Subset.trans hh.1 hi
  have he := L.code_strict hs h₁
  unfold single
  rw [Nat.beq_eq]
  change (L.code H - L.code J) &&& (L.code H - L.code J - 1) = 0 ↔ _
  rw [Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega),Nat.isPowerOfTwo]
  constructor
  · rintro ⟨i,he'⟩
    rw [L.code_diff hs.1] at he'
    have h := L.code_power (Subset.trans sdiff_subset h₁) he'
    have hm : L.atPos i ∈ H \ J := by rw [h];simp
    have ht : insert (L.atPos i) J = H := by
      rw [← singleton_union,← h,sdiff_union_of_subset hs.1]
    exact ⟨_,(choice_spec hj (mem_sdiff.mp hm).2).mpr (ht.symm ▸ hh),ht⟩
  rintro ⟨x,hx,rfl⟩
  have ht := mem_sdiff.mp (choice_iff.mp hx).1
  obtain ⟨i,hi',rfl⟩ := L.onto (hi ht.1)
  exact ⟨i,by rw [L.code_insert ht.2,Nat.add_sub_cancel_left,L.atom_at hi']⟩

end Balance.Line
end
end

/- CodeStep -/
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

theorem pre_subset (h : A ⊆ L.pre (n+1)) (hx : L.atPos n ∉ A) : A ⊆ L.pre n := by
  rw [L.pre_step] at h
  intro x hx'
  exact (mem_insert.mp (h hx')).resolve_left fun he => hx (he ▸ hx')

theorem earlier (h : Lower (L.pre n) A) (hn : n ≤ S.card) : Lower S A := by
  have he := L.lower hn
  exact ⟨Subset.trans h.1 he.1,fun _ ha _ hb hl => h.2 (he.2 ha (h.1 hb) hl) hb hl⟩

theorem extend_left (h : Lower (L.pre n) A) (hn : n < S.card) :
    Lower (L.pre (n+1)) A := by
  have he := L.earlier h hn.le
  exact ⟨Subset.trans h.1 (L.pre_le (Nat.le_succ _)),
    fun _ ha _ hb hl => he.2 (L.pre_sub hn ha) hb hl⟩

theorem extend_right (h : Lower (L.pre n) A) (hn : n < S.card)
    (hh : down S (L.atPos n) ⊆ A) : Lower (L.pre (n+1)) (insert (L.atPos n) A) := by
  have he := L.extend_left h hn
  refine ⟨insert_subset (L.in_pre (Nat.lt_succ_self n)) he.1,?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hy with rfl|hy
  · rcases e.eq_or_lt with e|e
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (hh (mem_filter.mpr ⟨L.pre_sub hn hx,e⟩))
  exact mem_insert_of_mem (he.2 hx hy e)

theorem reduce_left (h : Lower (L.pre (n+1)) A) (hx : L.atPos n ∉ A) :
    Lower (L.pre n) A :=
  ⟨L.pre_subset h.1 hx,fun _ ha _ hb e => h.2 (L.pre_le (Nat.le_succ _) ha) hb e⟩

theorem reduce_right (h : Lower (L.pre (n+1)) A) (hn : n < S.card)
    (hx : L.atPos n ∈ A) :
    Lower (L.pre n) (A.erase (L.atPos n)) ∧ down S (L.atPos n) ⊆ A.erase (L.atPos n) := by
  have hm := L.pre_le (Nat.le_succ n)
  refine ⟨⟨L.pre_subset (Subset.trans (erase_subset ..) h.1) (by simp),?_⟩,?_⟩
  · intro x ha y hb e
    exact mem_erase.mpr ⟨fun eq => L.not_in_pre hn (eq ▸ ha),h.2 (hm ha) (mem_erase.mp hb).2 e⟩
  intro x ha
  have hl := (mem_filter.mp ha).2
  exact mem_erase.mpr ⟨hl.ne,h.2 (hm (L.pre_down hn ha)) hx hl.le⟩

end Balance.Line
end
end

/- CodeIdeal -/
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
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

def preds (p i : ℕ) := Nat.land (Nat.shiftRight p (Nat.mul 12 i)) 4095

theorem more_eq (k c : ℕ) (s : List ℕ) :
    more k c s = (s.filter fun a => holds c a).map (fun a => a + k) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [more,Bool.cond_eq_ite,ih,List.filter_cons]
    split <;> rfl

theorem ideals_step (n p : ℕ) :
    ideals (n+1) p = ideals n p ++
      ((ideals n p).filter (fun a => holds (preds p n) a)).map (fun a => a+2^n) := by
  rw [ideals,more_eq]
  have he : Nat.shiftLeft 1 n = 2^n := by change 1 <<< n = _;rw [Nat.shiftLeft_eq,one_mul]
  rw [he]
  rfl

theorem ideals_mem {p : ℕ} :
    a ∈ ideals (n+1) p ↔
    a ∈ ideals n p ∨ ∃ b ∈ ideals n p, holds (preds p n) b = true ∧ b + 2^n = a := by
  simp only [ideals_step,List.mem_append,List.mem_map,List.mem_filter,and_assoc]

theorem ideals_small {p : ℕ} (ha : a ∈ ideals n p) : a < 2^n := by
  induction n generalizing a with
  | zero => simp only [ideals,List.mem_singleton] at ha;simp [ha]
  | succ n ih =>
    rw [pow_succ,mul_two]
    rcases ideals_mem.mp ha with ha|⟨b,hb,_,rfl⟩
    · exact (ih ha).trans_le (Nat.le_add_right ..)
    exact Nat.add_lt_add_right (ih hb) _

theorem ideals_sorted (n p : ℕ) : (ideals n p).Pairwise (· < ·) := by
  induction n with
  | zero => simp [ideals]
  | succ n ih =>
    rw [ideals_step,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · rw [List.pairwise_map]
      exact (ih.sublist (List.filter_sublist ..)).imp (fun {_ _} h => Nat.add_lt_add_right h _)
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact (ideals_small hx).trans_le (Nat.le_add_left ..)

theorem preds_eq (p i : ℕ) : preds p i = p / 2^(12*i) % 2^12 := by
  change (p >>> (12*i)) &&& (2^12-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

end Balance.Packet
end
end

/- CodeList -/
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

def Fits (n p : ℕ) := ∀ i < n, preds p i = L.code (down S (L.atPos i))

theorem fits_prev (h : L.Fits (n+1) p) : L.Fits n p :=
  fun i hi => h i (hi.trans (Nat.lt_succ_self _))

theorem ideal_codes (hn : n ≤ S.card) (h : L.Fits n p) :
    a ∈ ideals n p ↔ ∃ A, Lower (L.pre n) A ∧ L.code A = a := by
  induction n generalizing a with
  | zero =>
    constructor
    · intro ha
      exact ⟨∅,lower_nil _,L.code_empty.trans (List.mem_singleton.mp ha).symm⟩
    rintro ⟨A,hA,rfl⟩
    have ht := hA.1
    simp [pre] at ht
    rw [ht,L.code_empty]
    exact List.mem_singleton_self 0
  | succ n ih =>
    have hs : n < S.card := hn
    have he := fun a => ih (a := a) hs.le (L.fits_prev h)
    have ht := L.pre_sub hs.le
    have hd := Subset.trans (L.pre_down hs) ht
    rw [ideals_mem,he,h n (Nat.lt_succ_self _)]
    constructor
    · rintro (⟨A,hA,rfl⟩|⟨b,hb,hc,rfl⟩)
      · exact ⟨A,L.extend_left hA hs,rfl⟩
      obtain ⟨B,hB,rfl⟩ := (he b).mp hb
      have hc' := (L.code_holds hd (Subset.trans hB.1 ht)).mp hc
      have hm : L.atPos n ∉ B := fun h => L.not_in_pre hs (hB.1 h)
      exact ⟨insert (L.atPos n) B,L.extend_right hB hs hc',by rw [L.code_insert hm,L.atom_at hs]⟩
    rintro ⟨A,hA,rfl⟩
    by_cases hx : L.atPos n ∈ A
    · obtain ⟨hb,hc⟩ := L.reduce_right hA hs hx
      refine .inr ⟨_,(he _).mpr ⟨_,hb,rfl⟩,(L.code_holds hd (Subset.trans hb.1 ht)).mpr hc,?_⟩
      rw [← L.atom_at hs,← L.code_insert (by simp : L.atPos n ∉ A.erase (L.atPos n)),insert_erase hx]
    exact .inl ⟨A,L.reduce_left hA hx,rfl⟩

theorem decoded_ideals (hn : n ≤ S.card) (h : L.Fits n p) :
    A ∈ (ideals n p).map L.decode ↔ Lower (L.pre n) A := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨A,hA,rfl⟩ := (L.ideal_codes hn h).mp ha
    rwa [L.decode_code (Subset.trans hA.1 (L.pre_sub hn))]
  intro hA
  exact ⟨L.code A,(L.ideal_codes hn h).mpr ⟨A,hA,rfl⟩,L.decode_code (Subset.trans hA.1 (L.pre_sub hn))⟩

theorem keys_back (hn : n ≤ S.card) (p : ℕ) :
    ((ideals n p).map L.decode).map L.code = ideals n p := by
  rw [List.map_map]
  nth_rw 2 [← List.map_id (ideals n p)]
  exact List.map_congr_left fun _ ha => L.code_decode (bits_lo (ideals_small ha) hn)

end Balance.Line
end
end

/- FareLinear -/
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
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

namespace Tariff

def flat (P : Type) (c : ℝ) : Tariff P :=
  ⟨c,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩

def plus (r t : Tariff P) : Tariff P :=
  ⟨r.start+t.start,fun j => r.rate j+t.rate j,fun j x => r.move j x+t.move j x,
    fun j x => r.take j x+t.take j x,fun j => r.stop j+t.stop j⟩

def times (a : ℝ) (t : Tariff P) : Tariff P :=
  ⟨a*t.start,fun j => a*t.rate j,fun j x => a*t.move j x,
    fun j x => a*t.take j x,fun j => a*t.stop j⟩

def expect (S I : Finset P) (t : Tariff P) := av (orders S) (t.total I)

def Agree (I : Finset P) (r t : Tariff P) :=
  r.start = t.start ∧ ∀ J ⊆ I, r.rate J = t.rate J ∧ r.stop J = t.stop J ∧
    ∀ x ∈ I, r.move J x = t.move J x ∧ r.take J x = t.take J x

variable (r t : Tariff P) (a : ℝ) (b : Bool)

omit [PartialOrder P] in
theorem bill_agree (he : Agree I r t) (hj : J ⊆ I) (w : List P) :
    r.bill I b J w = t.bill I b J w := by
  induction w generalizing b J with
  | nil => rw [bill,bill,(he.2 J hj).2.1]
  | cons x w ih =>
    obtain ⟨hr,hs,hm⟩ := he.2 J hj
    rw [bill,bill]
    by_cases hx : x ∈ I
    · rw [ite_eq_left hx,ite_eq_left hx,named,named,hr,(hm x hx).1,(hm x hx).2,
        ih b (insert_subset hx hj)]
    rw [ite_eq_right hx,ite_eq_right hx,hr,hs,ih false hj]

theorem expect_agree (he : Agree I r t) : expect S I r = expect S I t :=
  av_congr fun w _ => by rw [total,total,he.1,r.bill_agree t true he (empty_subset _) w]

omit [PartialOrder P] in
theorem bill_flat (I J : Finset P) (w : List P) : (flat P a).bill I b J w = 0 := by
  induction w generalizing b J with
  | nil => simp [bill,flat]
  | cons x w ih =>
    rw [bill,ih,ih]
    simp [flat,named]

theorem expect_flat (S I : Finset P) : expect S I (flat P a) = a := by
  refine (av_congr (f := (flat P a).total I) (g := fun _ => a) ?_).trans (av_const (orders_nonempty _) _)
  intro w _
  rw [total,bill_flat,add_zero]
  rfl

omit [PartialOrder P] in
theorem bill_plus (I J : Finset P) (w : List P) :
    (r.plus t).bill I b J w = r.bill I b J w + t.bill I b J w := by
  induction w generalizing b J with
  | nil => cases b <;> simp [bill,plus,add_comm]
  | cons x w ih =>
    rw [bill,bill,bill,ih,ih]
    by_cases hx : x ∈ I <;> cases b <;> simp [named,plus,hx] <;> ring

theorem expect_plus (S I : Finset P) : expect S I (r.plus t) = expect S I r + expect S I t := by
  rw [expect,expect,expect,← av_add]
  apply av_congr
  intro w _
  rw [total,total,total,r.bill_plus]
  simp only [plus]
  ring

omit [PartialOrder P] in
theorem bill_times (I J : Finset P) (w : List P) :
    (times a t).bill I b J w = a * t.bill I b J w := by
  induction w generalizing b J with
  | nil => cases b <;> simp [bill,times]
  | cons x w ih =>
    rw [bill,bill,ih,ih]
    by_cases hx : x ∈ I <;> cases b <;> simp [named,times,hx] <;> ring

theorem expect_times (S I : Finset P) : expect S I (times a t) = a * expect S I t := by
  rw [expect,expect,← av_smul]
  apply av_congr
  intro w _
  rw [total,total,t.bill_times]
  simp only [times,mul_add]

end Tariff

end Balance.Exterior
end
end
