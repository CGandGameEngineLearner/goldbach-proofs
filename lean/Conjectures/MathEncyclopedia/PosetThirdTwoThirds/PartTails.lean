import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartPolar

/- Tails -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {x y : P}

def count (S : Finset P) : ℝ := (orders S).card
theorem count_pos (S : Finset P) : 0 < count S := Nat.cast_pos.mpr (orders_nonempty S).card_pos

def mass (S : Finset P) (x y : P) (j : ℕ) : ℝ := number S x y j / count S
def tail (S : Finset P) (x y : P) (j : ℕ) :=
  av (orders S) fun w => hit (w.idxOf x + j < w.idxOf y)

def area (S : Finset P) (x y : P) (j : ℕ) :=
  av (orders S) fun w => ((w.idxOf y - (w.idxOf x + j) : ℕ) : ℝ)

def delta (S : Finset P) (x y : P) := mean S y - mean S x
def loss (S : Finset P) (x y : P) (j : ℕ) := area S x y j + j - delta S x y

theorem mass_av (S : Finset P) (x y : P) (j : ℕ) :
    mass S x y j = av (orders S) (fun w => hit (w.idxOf x + j = w.idxOf y)) :=
  (av_hit _ _).symm

theorem mass_nonneg (S : Finset P) (x y : P) (j : ℕ) : 0 ≤ mass S x y j :=
  div_nonneg (num_nonneg _ _ _ _) (count_pos _).le

theorem mass_pos {j : ℕ} : 0 < mass S x y j ↔ 0 < number S x y j :=
  div_pos_iff_of_pos_right (count_pos _)

theorem mass_first (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    0 < mass S x y 1 := mass_pos.mpr (num_first hx hy hxy hyx)

theorem mass_exchange (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    mass S x y 1 = mass S y x 1 := by
  rw [mass,mass,first_eq hx hy hxy hyx]

theorem mass_sides (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    mass S x y 2 + mass S y x 2 ≤ 2 * mass S x y 1 := by
  unfold mass
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (two_sides hx hy hxy hyx) (count_pos _).le

theorem mass_three (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬x ≤ y) :
    mass S x y 2 ≤ mass S x y 1 + mass S x y 3 := by
  unfold mass
  rw [← add_div]
  exact div_le_div_of_nonneg_right (two_three hx hy hxy) (count_pos _).le

theorem tail_nonneg (S : Finset P) (x y : P) (j : ℕ) : 0 ≤ tail S x y j :=
  av_nonneg fun _ _ => hit_nonneg _

theorem area_nonneg (S : Finset P) (x y : P) (j : ℕ) : 0 ≤ area S x y j :=
  av_nonneg fun _ _ => Nat.cast_nonneg _

theorem tail_zero (S : Finset P) (x y : P) : tail S x y 0 = prob S x y := by
  simp only [tail,prob,add_zero]

theorem tail_end (hy : y ∈ S) {j : ℕ} (hj : S.card ≤ j) : tail S x y j = 0 := by
  rw [tail,← av_const (orders_nonempty S) 0]
  exact av_congr fun w hw => hit_no (by have := (mem_orders.mp hw).lt hy;omega)

theorem area_end (hy : y ∈ S) {j : ℕ} (hj : S.card ≤ j) : area S x y j = 0 := by
  rw [area,← av_const (orders_nonempty S) 0]
  apply av_congr
  intro w hw
  have := (mem_orders.mp hw).lt hy
  exact Nat.cast_eq_zero.mpr (by omega)

theorem tail_add (S : Finset P) (x y : P) (j : ℕ) :
    tail S x y j = mass S x y (j+1) + tail S x y (j+1) := by
  rw [tail,mass_av,tail,← av_add]
  apply av_congr
  intro w _
  by_cases he : w.idxOf x + (j+1) = w.idxOf y
  · rw [hit_yes he,hit_yes (by omega),hit_no (by omega),add_zero]
  · rw [hit_no he,zero_add,show (w.idxOf x + j < w.idxOf y) =
      (w.idxOf x + (j+1) < w.idxOf y) by exact propext (by omega)]

theorem area_add (S : Finset P) (x y : P) (j : ℕ) :
    area S x y j = tail S x y j + area S x y (j+1) := by
  rw [area,tail,area,← av_add]
  apply av_congr
  intro w _
  by_cases he : w.idxOf x + j < w.idxOf y
  · rw [hit_yes he]
    exact_mod_cast (show w.idxOf y - (w.idxOf x + j) =
        1 + (w.idxOf y - (w.idxOf x + (j+1))) by omega)
  · rw [hit_no he,zero_add]
    congr 1;omega

theorem area_zero (S : Finset P) (x y : P) :
    area S x y 0 - area S y x 0 = delta S x y := by
  rw [area,area,← av_sub,delta,mean,mean,← av_sub]
  apply av_congr
  intro w _
  simp only [rank,add_zero]
  rcases le_total (w.idxOf x) (w.idxOf y) with h|h
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero];ring
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero];ring

theorem loss_zero (S : Finset P) (x y : P) : loss S x y 0 = area S y x 0 := by
  rw [loss,Nat.cast_zero,← area_zero];ring

theorem loss_add (S : Finset P) (x y : P) (j : ℕ) :
    loss S x y (j+1) = loss S x y j + (1 - tail S x y j) := by
  rw [loss,loss,area_add S x y j,Nat.cast_succ];ring

theorem area_le_sum (S : Finset P) (x y : P) (j : ℕ) : tail S x y j ≤ area S x y j := by
  rw [area_add]
  exact le_add_of_nonneg_right (area_nonneg ..)

theorem mass_le_prob (S : Finset P) (x y : P) (j : ℕ) : mass S x y (j+1) ≤ prob S x y := by
  rw [mass_av,prob]
  exact av_mono fun w _ => hit_mono fun h => by omega

end Balance
end
end

/- Heads -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S B A : Finset P} {x y : P} {w : List P}

def opensWith (x : P) (w : List P) := ∃ v, w = x :: v

def startP (S : Finset P) (x : P) : ℝ :=
  if available S x then count (S.erase x) / count S else 0

theorem startP_pos (h : available S x) : 0 < startP S x := by
  rw [startP,ite_eq_left h]
  exact div_pos (count_pos _) (count_pos _)

theorem startP_nonneg (S : Finset P) (x : P) : 0 ≤ startP S x := by
  by_cases h : available S x
  · exact (startP_pos h).le
  · simp [startP,h]

theorem startP_zero (h : ¬available S x) : startP S x = 0 := ite_eq_right h

theorem startP_supp (h : 0 < startP S x) : available S x := by
  by_contra hn
  rw [startP_zero hn] at h
  exact h.false

theorem startP_eq (h : available S x) :
    startP S x * count S = count (S.erase x) := by
  rw [startP,ite_eq_left h,div_mul_cancel₀ _ (count_pos _).ne']

theorem av_start (S : Finset P) (x : P) (f : List P → ℝ) :
    av (orders S) (fun w => hit (opensWith x w) * f w) =
      startP S x * av (orders (S.erase x)) (fun v => f (x::v)) := by
  by_cases hx : available S x
  · have eq : ∑ w ∈ (orders S).filter (opensWith x), f w =
        ∑ v ∈ orders (S.erase x), f (x::v) := by
      symm
      apply sum_bij (fun v _ => x :: v)
      · exact fun v hv => mem_filter.mpr ⟨mem_orders.mpr (Ext.prepend hx (mem_orders.mp hv)),v,rfl⟩
      · exact fun _ _ _ _ he => (List.cons.inj he).2
      · intro w hw
        obtain ⟨hw, v,rfl⟩ := mem_filter.mp hw
        exact ⟨v,mem_orders.mpr (mem_orders.mp hw).drop_head.2,rfl⟩
      · exact fun _ _ => rfl
    rw [av,sum_hit_mul,eq,startP,ite_eq_left hx,div_mul_eq_mul_div]
    exact congrArg (fun n : ℝ => n / count S) (av_eq' _ _)
  · rw [startP_zero hx,zero_mul,← av_const (orders_nonempty S) 0]
    apply av_congr
    intro w hw
    have hn : ¬opensWith x w := by
      rintro ⟨v,rfl⟩
      exact hx (mem_orders.mp hw).drop_head.1
    rw [hit_no hn,zero_mul]

theorem av_open (S : Finset P) (x : P) :
    av (orders S) (fun w => hit (opensWith x w)) = startP S x := by
  simpa only [av_const (orders_nonempty _),mul_one] using av_start S x (fun _ => 1)

theorem equal_chance (hx : x ∈ S) : chance S x = startP S x := by
  rw [chance,← av_open]
  apply av_congr
  intro w hw
  cases w with
  | nil => exact (List.not_mem_nil ((mem_orders.mp hw).mem.mpr hx)).elim
  | cons a w =>
    by_cases ha : a = x
    · subst a;simp [opensWith,hit]
    · simp [opensWith,hit,ha,List.idxOf_cons_ne w ha]

theorem av_head (hs : S.Nonempty) (f : List P → ℝ) :
    av (orders S) f =
      ∑ x ∈ S, startP S x * av (orders (S.erase x)) (fun v => f (x :: v)) := by
  simp_rw [← av_start]
  rw [← av_sum]
  apply av_congr
  intro w hw
  cases w with
  | nil =>
    obtain ⟨x,hx⟩ := hs
    exact (List.not_mem_nil ((mem_orders.mp hw).mem.mpr hx)).elim
  | cons a w =>
    have ha := (mem_orders.mp hw).drop_head.1.1
    rw [sum_eq_single_of_mem a ha]
    · rw [hit_yes (show opensWith a (a::w) from ⟨w,rfl⟩),one_mul]
    · intro x _ hne
      have hn : ¬opensWith x (a::w) := fun ⟨_,h⟩ => hne (List.cons.inj h).1.symm
      rw [hit_no hn,zero_mul]

theorem startP_sum (hs : S.Nonempty) : ∑ x ∈ S, startP S x = 1 := by
  simpa only [av_const (orders_nonempty _),mul_one] using (av_head hs (fun _ => 1)).symm

theorem orders_empty : orders (∅ : Finset P) = {[]} := by
  ext w
  rw [mem_orders,mem_singleton]
  exact ⟨fun h => List.length_eq_zero_iff.mp (by rw [h.len,card_empty]),
    fun e => e ▸ empty_ext⟩

theorem count_empty : count (∅ : Finset P) = 1 := by simp [count,orders_empty]

theorem dc_head (hs : S.Nonempty) :
    count S = ∑ x ∈ S, if available S x then count (S.erase x) else 0 := by
  calc
    _ = (∑ x ∈ S, startP S x) * count S := by rw [startP_sum hs,one_mul]
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases h : available S x
      · rw [startP_eq h,ite_eq_left h]
      · simp [startP_zero h,h]

end Balance
end
end

/- Arrival -/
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

variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S B A : Finset P} {x y : P} {w : List P}

def entry (A : Finset P) (w : List P) : ℕ := w.findIdx (fun a => decide (a ∈ A)) + 1

def firstIn (S A : Finset P) : ℝ := av (orders S) fun w => entry A w

def up (S : Finset P) (x : P) := S.filter fun y => x < y
def down (S : Finset P) (x : P) := S.filter fun y => y < x

omit [PartialOrder P] in
theorem entry_cons (A : Finset P) (x : P) (w : List P) :
    entry A (x::w) = 1 + if x ∈ A then 0 else entry A w := by
  by_cases h : x ∈ A <;> simp [entry,List.findIdx_cons,h,Nat.add_comm]

omit [PartialOrder P] in
theorem entry_single (x : P) (w : List P) : entry {x} w = w.idxOf x + 1 := by
  induction w with
  | nil => simp [entry]
  | cons y w ih =>
    rw [entry_cons,ih,List.idxOf_cons]
    by_cases h : y = x <;> simp [h,Nat.add_comm]

omit [PartialOrder P] in
theorem entry_pos (A : Finset P) (w : List P) : 0 < entry A w := Nat.succ_pos _

omit [PartialOrder P] in
theorem entry_le (A : Finset P) (w : List P) : entry A w ≤ w.length + 1 :=
  Nat.succ_le_succ List.findIdx_le_length

omit [PartialOrder P] in
theorem entry_mono (h : A ⊆ B) (w : List P) : entry B w ≤ entry A w := by
  induction w with
  | nil => simp [entry]
  | cons a w ih =>
    rw [entry_cons,entry_cons]
    by_cases ha : a ∈ A
    · simp [ha,h ha]
    · simp only [ite_eq_right ha];split <;> omega

theorem first_single (x : P) (S : Finset P) : firstIn S {x} = mean S x := by
  simp only [firstIn,entry_single,mean,rank,Nat.cast_add,Nat.cast_one]

theorem first_ge (S A : Finset P) : 1 ≤ firstIn S A := by
  apply le_av (orders_nonempty S)
  intro w _
  exact_mod_cast Nat.succ_le_of_lt (entry_pos A w)

theorem first_step (S A : Finset P) : firstIn S A =
    1 + ∑ x ∈ S, startP S x * (if x ∈ A then 0 else firstIn (S.erase x) A) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [firstIn,av,orders_empty,entry]
  rw [firstIn,av_head hs,← startP_sum hs,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : av (orders (S.erase x)) (fun v => (entry A (x :: v) : ℝ)) =
      1 + (if x ∈ A then 0 else firstIn (S.erase x) A) := by
    by_cases hx : x ∈ A
    · simp [entry_cons,hx,av_const (orders_nonempty _)]
    · simp only [entry_cons,ite_eq_right hx,Nat.cast_add,Nat.cast_one,av_add,
        av_const (orders_nonempty _),firstIn]
  rw [eq,mul_add,mul_one]

theorem available.restrict (hx : available S x) (hy : y ≠ x) :
    available (S.erase y) x :=
  ⟨mem_erase.mpr ⟨hy.symm,hx.1⟩, fun a ha => hx.2 a (mem_erase.mp ha).2⟩

theorem available.restore (hx : available (S.erase y) x) (hy : ¬y < x) :
    available S x := by
  refine ⟨(mem_erase.mp hx.1).2,fun a ha hl => ?_⟩
  by_cases h : a = y
  · subst a
    exact hl.eq_or_lt.resolve_right hy
  exact hx.2 a (mem_erase.mpr ⟨h,ha⟩) hl

omit [DecidableEq P] in
theorem available.blocks (hx : available S x) (hy : y ∈ S) : ¬y < x :=
  fun h => h.ne (hx.2 _ hy h.le)

theorem insertion_count (hx : available S x) (ha : ∀ y ∈ S, y ∈ A ↔ x < y) :
    count (S.erase x) * firstIn (S.erase x) A = count S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [first_step,mul_add,mul_one,Finset.mul_sum,
      dc_head (show S.Nonempty from ⟨x,hx.1⟩),← sum_erase_add _ _ hx.1,ite_eq_left hx,add_comm]
    congr 1
    apply sum_congr rfl
    intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    by_cases hs : available S y
    · have hs' := hs.restrict hne.symm
      rw [ite_eq_left hs,ite_eq_right (mt (ha y hy').mp (hs.blocks hx.1)),← mul_assoc,
        mul_comm _ (startP _ _),startP_eq hs',erase_right_comm]
      exact ih _ (erase_ssubset hy') (hx.restrict hne) (fun _ h => ha _ (mem_erase.mp h).2)
    · rw [ite_eq_right hs]
      by_cases hu : y ∈ A
      · rw [ite_eq_left hu,mul_zero,mul_zero]
      have hn : ¬available (S.erase x) y := fun h => hs (h.restore (mt (ha y hy').mpr hu))
      rw [startP_zero hn,zero_mul,mul_zero]

theorem startP_first (hx : available S x) (ha : ∀ y ∈ S, y ∈ A ↔ x < y) :
    startP S x * firstIn (S.erase x) A = 1 := by
  rw [startP,ite_eq_left hx,div_mul_eq_mul_div,insertion_count hx ha,div_self (count_pos S).ne']

theorem startP_up (hx : available S x) :
    startP S x * firstIn (S.erase x) (up S x) = 1 :=
  startP_first hx fun y hy => by simp [up,hy]

end Balance
end
end

/- Deletion -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S B A : Finset P} {x y v : P}

theorem start_compare (hx : available S x) (_hv : available S v) (hne : v ≠ x)
    (h : firstIn ((S.erase x).erase v) (up S x) ≤ firstIn (S.erase x) (up S x)) :
    startP S x ≤ startP (S.erase v) x := by
  have hp := hx.restrict hne
  have hh := startP_first (A := up S x) hp (fun y hy => by simp [up,(mem_erase.mp hy).2])
  rw [erase_right_comm] at hh
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (first_ge (S.erase x) (up S x)))
  rw [startP_up hx]
  exact hh.ge.trans (mul_le_mul_of_nonneg_left h (startP_nonneg ..))

def dropValue (S A : Finset P) (c : ℝ) (x : P) :=
  startP S x * (c - if x ∈ A then 0 else firstIn (S.erase x) A)

theorem dropSum (hs : S.Nonempty) (A : Finset P) (c : ℝ) :
    ∑ x ∈ S, dropValue S A c x = c+1-firstIn S A := by
  simp only [dropValue,mul_sub,sum_sub_distrib,← sum_mul,startP_sum hs,one_mul]
  rw [first_step S A];ring

theorem first_erase (hv : available S v) (ha : v ∉ A) :
    firstIn (S.erase v) A ≤ firstIn S A := by
  induction S using Finset.strongInductionOn generalizing A v with
  | _ S ih =>
    rcases (S.erase v).eq_empty_or_nonempty with he|hn
    · rw [he,first_step,Finset.sum_empty,add_zero]
      exact first_ge _ _
    let J := S.erase v
    let c := firstIn J A
    have h₁ : ∑ x ∈ S, dropValue S A c x = ∑ x ∈ J, dropValue S A c x := by
      rw [← sum_erase_add _ _ hv.1]
      simp [dropValue,ha,c,J]
    have h₂ : ∑ x ∈ J, dropValue S A c x ≤ ∑ x ∈ J, dropValue J A c x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hne,hx'⟩ := mem_erase.mp hx
      by_cases hj : available J x
      · have hc : 0 ≤ c - (if x ∈ A then 0 else firstIn (J.erase x) A) := by
          apply sub_nonneg.mpr
          split
          · exact zero_le_one.trans (first_ge J A)
          · exact ih J (erase_ssubset hv.1) hj ‹x ∉ A›
        by_cases hs : available S x
        · have hpe : startP S x ≤ startP J x := by
            apply start_compare hs hv hne.symm
            apply ih _ (erase_ssubset hs.1) (hv.restrict hne)
            exact fun h => hv.blocks hs.1 (mem_filter.mp h).2
          have he : firstIn (J.erase x) A ≤ firstIn (S.erase x) A := by
            dsimp [J]
            rw [erase_right_comm]
            exact ih _ (erase_ssubset hs.1) (hv.restrict hne) ha
          unfold dropValue
          apply le_trans _ (mul_le_mul_of_nonneg_right hpe hc)
          apply mul_le_mul_of_nonneg_left _ (startP_nonneg ..)
          apply sub_le_sub_left
          split
          · exact le_rfl
          · exact he
        · rw [dropValue,startP_zero hs,zero_mul]
          exact mul_nonneg (startP_nonneg ..) hc
      · have hs : ¬available S x := fun h => hj (h.restrict hne.symm)
        rw [dropValue,dropValue,startP_zero hs,startP_zero hj,zero_mul,zero_mul]
    rw [← h₁, dropSum ⟨v,hv.1⟩,dropSum hn] at h₂
    dsimp [c,J] at h₂
    linarith only [h₂]

theorem startP_erase (hx : available S x) (hv : available S v) (hne : v ≠ x) :
    startP S x ≤ startP (S.erase v) x := by
  apply start_compare hx hv hne
  apply first_erase (hv.restrict hne.symm)
  exact fun h => hv.blocks hx.1 (mem_filter.mp h).2

omit [DecidableEq P] in
theorem Lower.minimal (hb : Lower S B) (hne : B.Nonempty) :
    ∃ x ∈ B, available S x := by
  obtain ⟨x,hx,hmin⟩ := Finset.exists_minimal hne
  exact ⟨x,hx,hb.1 hx,fun y hy h => le_antisymm h (hmin (hb.2 hy hx h) h)⟩

theorem Lower.reduce (hb : Lower S B) (x : P) : Lower (S.erase x) (B.erase x) := by
  refine ⟨erase_subset_erase _ hb.1,fun a ha b hb' h => ?_⟩
  exact mem_erase.mpr ⟨(mem_erase.mp ha).1,hb.2 (mem_erase.mp ha).2 (mem_erase.mp hb').2 h⟩

omit [PartialOrder P] in
theorem erase_compl (hx : x ∈ B) :
    S.erase x \ B.erase x = S \ B := by
  ext a
  by_cases e : a = x <;> simp [mem_sdiff,mem_erase,e,hx]

theorem Lower.first (hb : Lower S B) (ha : Disjoint B A) :
    firstIn (S \ B) A ≤ firstIn S A := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨x,hx,hm⟩ := hb.minimal hn
    rw [← erase_compl hx]
    exact (ih _ (erase_ssubset hx) (hb.reduce x) (ha.mono_left (erase_subset ..))).trans
      (first_erase hm (disjoint_left.mp ha hx))

theorem Lower.start (hb : Lower S B) (ha : x ∉ B) :
    startP S x ≤ startP (S \ B) x := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨v,hv,hm⟩ := hb.minimal hn
    rw [← erase_compl hv]
    apply le_trans _ (ih _ (erase_ssubset hv) (hb.reduce v) (fun h => ha (mem_erase.mp h).2))
    by_cases h : available S x
    · exact startP_erase h hm (fun e => ha (e ▸ hv))
    · rw [startP_zero h];exact startP_nonneg _ _

theorem Lower.mean (hb : Lower S B) (ha : x ∉ B) :
    Balance.mean (S \ B) x ≤ Balance.mean S x := by
  rw [← first_single,← first_single]
  exact hb.first (by simp [ha])

end Balance
end
end

/- DualWords -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S B A : Finset P} {x y : P} {w u v : List P}

theorem Ext.rev (h : Ext S w) : Ext (P := Pᵒᵈ) S w.reverse :=
  ⟨List.pairwise_reverse.mpr h.ok, (show w.reverse.toFinset = S by rw [List.toFinset_reverse,h.letters])⟩

theorem idx_reverse (hw : Ext S w) (hx : x ∈ S) :
    w.idxOf x + w.reverse.idxOf x + 1 = w.length := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (hw.mem.mpr hx)
  have h : Ext (P := Pᵒᵈ) S (v.reverse ++ x :: u.reverse) := by simpa using hw.rev
  have hi : (u ++ x :: v).reverse.idxOf x = v.reverse.length := by
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact h.idx
  rw [hw.idx,hi,List.length_reverse,List.length_append,List.length_cons];omega

theorem Ext.rank_reverse (hw : Ext S w) (hx : x ∈ S) :
    rank w x + rank w.reverse x = S.card + 1 := by
  have he : (w.idxOf x : ℝ) + w.reverse.idxOf x + 1 = S.card := by
    exact_mod_cast (idx_reverse hw hx).trans hw.len
  unfold rank;linarith

theorem count_dual (S : Finset P) : count (P := Pᵒᵈ) S = count S := by
  unfold count
  congr 1
  symm
  apply Finset.card_bij (fun w _ => w.reverse)
  · exact fun _ h => mem_orders.mpr (mem_orders.mp h).rev
  · intro a _ b _ h
    simpa using congrArg List.reverse h
  · intro w hw
    exact ⟨_,mem_orders.mpr (mem_orders.mp hw).rev,List.reverse_reverse w⟩

theorem av_dual (S : Finset P) (f : List P → ℝ) :
    av (orders (P := Pᵒᵈ) S) f = av (orders S) fun w => f w.reverse := by
  symm
  apply av_transport List.reverse
  · exact fun _ h => mem_orders.mpr (mem_orders.mp h).rev
  · intro a _ b _ h
    simpa using congrArg List.reverse h
  · intro w hw
    exact ⟨_,mem_orders.mpr (mem_orders.mp hw).rev,List.reverse_reverse w⟩
  · exact fun _ _ => rfl

theorem mean_dual (hx : x ∈ S) :
    mean (P := Pᵒᵈ) S x + mean S x = S.card + 1 := by
  have he : mean (P := Pᵒᵈ) S x = av (orders S) (fun w => rank w.reverse x) :=
    av_dual S (fun w => rank w x)
  rw [he,mean,add_comm,← av_add]
  exact (av_congr (fun _ h => (mem_orders.mp h).rank_reverse hx)).trans
    (av_const (orders_nonempty S) _)

theorem prob_dual (hx : x ∈ S) (hy : y ∈ S) :
    prob (P := Pᵒᵈ) S x y = prob S y x := by
  apply Eq.trans (av_dual S (fun w => hit (w.idxOf x < w.idxOf y)))
  rw [prob]
  apply av_congr
  intro w hw
  have h := idx_reverse (mem_orders.mp hw) hx
  have h' := idx_reverse (mem_orders.mp hw) hy
  exact congrArg hit (propext (by omega))

theorem separated.dual (hs : separated S) : separated (P := Pᵒᵈ) S := by
  intro x hx y hy hne
  rcases hs y hy x hx hne.symm with hl|hr
  · exact .inl ((prob_dual (P := P) hx hy).trans_lt hl)
  · exact .inr ((prob_dual (P := P) hy hx).trans_lt hr)

def lastP (S : Finset P) (x : P) := startP (P := Pᵒᵈ) S x

theorem lastP_pos (h : terminal S x) : 0 < lastP S x := startP_pos (P := Pᵒᵈ) h

theorem lastP_nonneg (S : Finset P) (x : P) : 0 ≤ lastP S x := startP_nonneg (P := Pᵒᵈ) S x

theorem lastP_zero (h : ¬terminal S x) : lastP S x = 0 := startP_zero (P := Pᵒᵈ) h

theorem lastP_supp (h : 0 < lastP S x) : terminal S x := startP_supp (P := Pᵒᵈ) h

theorem lastP_eq (h : terminal S x) :
    lastP S x * count S = count (S.erase x) := by
  have he := startP_eq (P := Pᵒᵈ) h
  erw [count_dual S,count_dual (S.erase x)] at he
  exact he

theorem lastP_sum (hs : S.Nonempty) : ∑ x ∈ S, lastP S x = 1 :=
  startP_sum (P := Pᵒᵈ) hs

theorem av_last (S : Finset P) (x : P) :
    av (orders S) (fun w => hit (w.idxOf x + 1 = w.length)) = lastP S x := by
  erw [lastP, ← av_open (P := Pᵒᵈ),av_dual S (fun w => hit (opensWith x w))]
  apply av_congr
  intro w hw
  have h := mem_orders.mp hw
  apply congrArg hit
  apply propext
  constructor
  · intro he
    have hpos : w.idxOf x < w.length := by omega
    have hx := h.mem.mp (List.idxOf_lt_length_iff.mp hpos)
    have h₁ := idx_reverse h hx
    obtain ⟨u,v,huv⟩ := List.mem_iff_append.mp (show x ∈ w.reverse from h.rev.mem.mpr hx)
    rw [huv] at h₁
    have hr : Ext (P := Pᵒᵈ) S (u ++ x::v) := by rw [← huv];exact h.rev
    rw [(show (u ++ x :: v).idxOf x = u.length from hr.idx)] at h₁
    exact ⟨v,by rw [huv,List.eq_nil_of_length_eq_zero (show u.length = 0 by omega)];rfl⟩
  · rintro ⟨v,hv⟩
    have hx := h.rev.mem.mp (show x ∈ w.reverse by rw [hv];simp)
    have he := idx_reverse h hx
    rw [hv,List.idxOf_cons_self] at he
    simpa using he

theorem Lower.dual (hb : Lower S B) : Lower (P := Pᵒᵈ) S (S \ B) := by
  refine ⟨sdiff_subset,fun x hx y hy hyx => mem_sdiff.mpr ⟨hx,fun hh => ?_⟩⟩
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  exact hn (hb.2 hy hh hyx)

theorem Lower.last (hb : Lower S B) (hx : x ∈ B) : lastP S x ≤ lastP B x := by
  have he := Lower.start (P := Pᵒᵈ) hb.dual (x := x) (fun h => (mem_sdiff.mp h).2 hx)
  erw [Finset.sdiff_sdiff_eq_self hb.1] at he
  exact he

end Balance
end
end

/- Ideals -/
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

variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S B A C : Finset P} {x y : P}

namespace Lower

omit [DecidableEq P] in
theorem self (S : Finset P) : Lower S S := ⟨Subset.rfl,fun _ h _ _ _ => h⟩

omit [DecidableEq P] in
theorem empty (S : Finset P) : Lower S ∅ := ⟨empty_subset _,by simp⟩

omit [DecidableEq P] in
theorem trans (ha : Lower S A) (hb : Lower A B) : Lower S B :=
  ⟨Subset.trans hb.1 ha.1,fun _ hx _ hy h => hb.2 (ha.2 hx (hb.1 hy) h) hy h⟩

omit [DecidableEq P] in
theorem narrow (ha : Lower S A) (hb : B ⊆ S) (hab : A ⊆ B) : Lower B A :=
  ⟨hab,fun _ hx => ha.2 (hb hx)⟩

theorem inter (ha : Lower S A) (hb : Lower S B) : Lower S (A ∩ B) := by
  refine ⟨Subset.trans inter_subset_left ha.1,fun _ hx _ hy hl => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
  exact mem_inter.mpr ⟨ha.2 hx h₁ hl,hb.2 hx h₂ hl⟩

theorem union (ha : Lower S A) (hb : Lower S B) : Lower S (A ∪ B) := by
  refine ⟨union_subset ha.1 hb.1, fun _ hx _ hy hl => mem_union.mpr ?_⟩
  exact (mem_union.mp hy).imp (fun h => ha.2 hx h hl) (fun h => hb.2 hx h hl)

theorem erase (ha : Lower S A) (h : terminal A x) : Lower S (A.erase x) := by
  refine ⟨Subset.trans (erase_subset ..) ha.1, fun _ hu _ hv hl => ?_⟩
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  exact mem_erase.mpr ⟨fun e => hne (h.2 _ hv (e ▸ hl)),ha.2 hu hv hl⟩

theorem below (hb : Lower S B) (A : Finset P) :
    Lower (S \ A) (B \ A) :=
  ⟨sdiff_subset_sdiff hb.1 (Subset.refl _),fun _ hx _ hy h =>
    mem_sdiff.mpr ⟨hb.2 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 h,(mem_sdiff.mp hx).2⟩⟩

theorem count_super (ha : Lower S A) (hb : Lower S B) :
    count A * count B ≤ count (A ∩ B) * count (A ∪ B) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : A ⊆ B
    · rw [inter_eq_left.mpr hs,union_eq_right.mpr hs]
    obtain ⟨x,hx,hm⟩ := Finset.exists_maximal (sdiff_nonempty.mpr hs)
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have stop (v : P) (hv : v ∈ B) (h : x ≤ v) : False := hn (hb.2 (ha.1 hx) hv h)
    have ht : terminal A x := by
      refine ⟨hx, fun v hv hl => ?_⟩
      exact le_antisymm (hm (mem_sdiff.mpr ⟨hv,fun h => stop v h hl⟩) hl) hl
    have hu : terminal (A ∪ B) x := by
      refine ⟨mem_union_left _ hx, fun v hv hl => ?_⟩
      exact ht.2 _ ((mem_union.mp hv).resolve_right (fun h => stop v h hl)) hl
    have hj := ih _ (erase_ssubset hx) (ha.erase ht)
    have hi : A.erase x ∩ B = A ∩ B := by
      ext z
      by_cases he : z = x <;> simp [he,hn]
    have he : A.erase x ∪ B = (A ∪ B).erase x := by
      ext z
      by_cases he : z = x <;> simp [he,hn]
    rw [hi,he,← lastP_eq ht,← lastP_eq hu] at hj
    have hf := (ha.narrow (ha.union hb).1 subset_union_left).last hx
    apply le_of_mul_le_mul_left _ (lastP_pos ht)
    calc
      _ = lastP A x * count A * count B := by ring
      _ ≤ _ := hj
      _ ≤ count (A ∩ B) * (lastP A x * count (A ∪ B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (count_pos _).le) (count_pos _).le
      _ = _ := by ring

theorem compl_super (ha : Lower S A) (hb : Lower S B) :
    count (S \ A) * count (S \ B) ≤ count (S \ (A ∩ B)) * count (S \ (A ∪ B)) := by
  have h := count_super (P := Pᵒᵈ) ha.dual hb.dual
  have e₁ : (S \ A) ∩ (S \ B) = S \ (A ∪ B) := by ext; simp;tauto
  have e₂ : (S \ A) ∪ (S \ B) = S \ (A ∩ B) := by ext; simp;tauto
  erw [count_dual (S \ A), count_dual (S \ B),count_dual ((S \ A) ∩ (S \ B)),
    count_dual ((S \ A) ∪ (S \ B)),e₁,e₂,mul_comm (count (S \ (A ∪ B)))] at h
  exact h

end Lower
end Balance
end
end

/- Correlation -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {A B : Finset P} {D : Finset P → Prop}
  {f g h j : Finset P → ℝ}

structure IdealFamily (S : Finset P) (D : Finset P → Prop) : Prop where
  ideal : ∀ ⦃A⦄, D A → Lower S A
  both : ∀ ⦃A B⦄, D A → D B → D (A ∩ B)
  either : ∀ ⦃A B⦄, D A → D B → D (A ∪ B)

def wt (S : Finset P) (D : Finset P → Prop) (A : Finset P) :=
  if D A then count A * count (S \ A) else 0

def integral (S : Finset P) (D : Finset P → Prop) (f : Finset P → ℝ) :=
  ∑ A ∈ S.powerset, wt S D A * f A

theorem wt_nn (S : Finset P) (D : Finset P → Prop) (A : Finset P) : 0 ≤ wt S D A := by
  rw [wt]
  split
  · exact mul_nonneg (count_pos _).le (count_pos _).le
  · exact le_rfl

theorem safe_weight (S : Finset P) (hf : ∀ A, D A → 0 ≤ f A) (A : Finset P) :
    0 ≤ wt S D A * f A := by
  by_cases h : D A
  · exact mul_nonneg (wt_nn ..) (hf _ h)
  · simp [wt,h]

namespace IdealFamily

theorem super (hd : IdealFamily S D) (ha : D A) (hb : D B) :
    wt S D A * wt S D B ≤ wt S D (A ∩ B) * wt S D (A ∪ B) := by
  have h₁ := (hd.ideal ha).count_super (hd.ideal hb)
  have h₂ := (hd.ideal ha).compl_super (hd.ideal hb)
  rw [wt,wt,wt,wt,ite_eq_left ha,ite_eq_left hb,ite_eq_left (hd.both ha hb),
    ite_eq_left (hd.either ha hb),mul_mul_mul_comm,mul_mul_mul_comm (count (A ∩ B))]
  exact mul_le_mul h₁ h₂ (mul_nonneg (count_pos _).le (count_pos _).le)
    (mul_nonneg (count_pos _).le (count_pos _).le)

theorem four (hd : IdealFamily S D)
    (hf : ∀ A, D A → 0 ≤ f A) (hg : ∀ A, D A → 0 ≤ g A)
    (hh : ∀ A, D A → 0 ≤ h A) (hj : ∀ A, D A → 0 ≤ j A)
    (cmp : ∀ A B, D A → D B → f A * g B ≤ h (A ∩ B) * j (A ∪ B)) :
    integral S D f * integral S D g ≤ integral S D h * integral S D j := by
  have hc : ∀ ⦃A⦄, A ⊆ S → ∀ ⦃B⦄, B ⊆ S →
      (wt S D A * f A) * (wt S D B * g B) ≤
      (wt S D (A ∩ B) * h (A ∩ B)) * (wt S D (A ∪ B) * j (A ∪ B)) := by
    intro A _ B _
    by_cases ha : D A
    · by_cases hb : D B
      · rw [mul_mul_mul_comm,mul_mul_mul_comm (wt S D (A ∩ B))]
        exact mul_le_mul (hd.super ha hb) (cmp _ _ ha hb) (mul_nonneg (hf _ ha) (hg _ hb))
          (mul_nonneg (wt_nn ..) (wt_nn ..))
      rw [show wt S D B = 0 by simp [wt,hb],zero_mul,mul_zero]
      exact mul_nonneg (safe_weight S hh _) (safe_weight S hj _)
    rw [show wt S D A = 0 by simp [wt,ha],zero_mul,zero_mul]
    exact mul_nonneg (safe_weight S hh _) (safe_weight S hj _)
  have hb := Finset.four_functions_theorem
    (f₁ := fun A => wt S D A * f A) (f₂ := fun A => wt S D A * g A)
    (f₃ := fun A => wt S D A * h A) (f₄ := fun A => wt S D A * j A)
    S (safe_weight S hf) (safe_weight S hg) (safe_weight S hh) (safe_weight S hj)
    hc Subset.rfl Subset.rfl
  simpa [integral] using hb

theorem negative (hd : IdealFamily S D)
    (hf : ∀ A, D A → 0 ≤ f A) (hg : ∀ A, D A → 0 ≤ g A)
    (fi : ∀ A B, D A → D B → A ⊆ B → f A ≤ f B)
    (gd : ∀ A B, D A → D B → A ⊆ B → g B ≤ g A) :
    integral S D (fun A => f A * g A) * integral S D (fun _ => 1) ≤
      integral S D g * integral S D f := by
  apply hd.four (fun a ha => mul_nonneg (hf a ha) (hg a ha)) (fun _ _ => zero_le_one) hg hf
  intro a b ha hb
  rw [mul_one,mul_comm]
  exact mul_le_mul (gd _ _ (hd.both ha hb) ha inter_subset_left)
    (fi _ _ ha (hd.either ha hb) subset_union_left) (hf _ ha) (hg _ (hd.both ha hb))

theorem positive (hd : IdealFamily S D)
    (hf : ∀ A, D A → 0 ≤ f A) (hg : ∀ A, D A → 0 ≤ g A)
    (fd : ∀ A B, D A → D B → A ⊆ B → f B ≤ f A)
    (gd : ∀ A B, D A → D B → A ⊆ B → g B ≤ g A) :
    integral S D f * integral S D g ≤
      integral S D (fun A => f A * g A) * integral S D (fun _ => 1) := by
  apply hd.four hf hg (fun a ha => mul_nonneg (hf a ha) (hg a ha)) (fun _ _ => zero_le_one)
  intro a b ha hb
  rw [mul_one]
  exact mul_le_mul (fd _ _ (hd.both ha hb) ha inter_subset_left)
    (gd _ _ (hd.both ha hb) hb inter_subset_right) (hg _ hb) (hf _ (hd.both ha hb))

end IdealFamily
end Balance
end
end

/- Partition -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S A B : Finset P} {x y : P} {w u v : List P}

theorem sum_code {α β : Type} [DecidableEq β]
    (I : Finset α) (J : Finset β) (r : α → β) (hr : ∀ a ∈ I, r a ∈ J) (f : α → ℝ) :
    ∑ a ∈ I, f a = ∑ b ∈ J, ∑ a ∈ I.filter (fun a => r a = b), f a := by
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => (sum_ite_eq_of_mem J (r a) (fun _ => f a) (hr a ha)).symm

def blockAvg (S B : Finset P) (f : List P → List P → ℝ) :=
  av (orders B) fun u => av (orders (S \ B)) (f u)

theorem sum_partition {W : Type} (S : Finset P) (I : Finset W)
    (D : Finset P → Prop) (r : W → Finset P) (combine : List P → List P → W)
    (code_mem : ∀ w ∈ I, r w ⊆ S ∧ D (r w))
    (joinPart : ∀ B, B ⊆ S → D B → ∀ u v, Ext B u → Ext (S \ B) v →
        combine u v ∈ I ∧ r (combine u v) = B)
    (decomp : ∀ w ∈ I, ∃ u v, Ext (r w) u ∧ Ext (S \ r w) v ∧ combine u v = w)
    (inj : ∀ B, B ⊆ S → D B → ∀ u v t l,
        Ext B u → Ext (S \ B) v → Ext B t → Ext (S \ B) l →
        combine u v = combine t l → u = t ∧ v = l)
    (f : W → ℝ) :
    ∑ w ∈ I, f w = integral S D (fun B => blockAvg S B (fun u v => f (combine u v))) := by
  rw [sum_code I S.powerset r (fun w hw => mem_powerset.mpr (code_mem w hw).1),integral]
  apply sum_congr rfl
  intro B hB
  have hb := mem_powerset.mp hB
  by_cases hd : D B
  · have he : ∑ z ∈ orders B ×ˢ orders (S \ B), f (combine z.1 z.2) =
        ∑ w ∈ I.filter (fun w => r w = B), f w := by
      apply sum_bij (fun z _ => combine z.1 z.2)
      · rintro ⟨u,v⟩ hv
        obtain ⟨hu,hv⟩ := mem_product.mp hv
        exact mem_filter.mpr (joinPart B hb hd _ _ (mem_orders.mp hu) (mem_orders.mp hv))
      · rintro ⟨u,v⟩ hp ⟨t,l⟩ hq e
        obtain ⟨hu,hv⟩ := mem_product.mp hp
        obtain ⟨ht,hl⟩ := mem_product.mp hq
        exact Prod.ext_iff.mpr (inj B hb hd _ _ _ _
          (mem_orders.mp hu) (mem_orders.mp hv) (mem_orders.mp ht) (mem_orders.mp hl) e)
      · intro w hw
        obtain ⟨hwi,rfl⟩ := mem_filter.mp hw
        obtain ⟨u,v,hu,hv,e⟩ := decomp w hwi
        exact ⟨(u,v),mem_product.mpr ⟨mem_orders.mpr hu,mem_orders.mpr hv⟩,e⟩
      · exact fun _ _ => rfl
    rw [← he,av_eq',card_product,Nat.cast_mul,av_prod,wt,ite_eq_left hd]
    rfl
  · rw [wt,ite_eq_right hd,zero_mul]
    apply sum_eq_zero
    intro w hw
    obtain ⟨hwi,rfl⟩ := mem_filter.mp hw
    exact (hd (code_mem _ hwi).2).elim

def initial (k : ℕ) (w : List P) := (w.take k).toFinset

theorem Ext.prefix_eq (h : Ext B u) (v : List P) :
    initial B.card (u ++ v) = B := by
  rw [initial, ← h.len,List.take_append_of_le_length (le_refl _),List.take_length,h.letters]

theorem Ext.piece (h : Ext S w) (k : ℕ) :
    Lower S (initial k w) ∧ Ext (initial k w) (w.take k) ∧
    Ext (S \ initial k w) (w.drop k) := by
  have he : Ext S (w.take k ++ w.drop k) := by rwa [List.take_append_drop]
  exact he.parts

theorem Ext.prefix_card (h : Ext S w) {k : ℕ} (hk : k ≤ S.card) :
    (initial k w).card = k := by
  rw [← (h.piece k).2.1.len, List.length_take,h.len,min_eq_left hk]

theorem Ext.mem_prefix (h : Ext S w) (hx : x ∈ S) (k : ℕ) :
    x ∈ initial k w ↔ w.idxOf x < k := by
  rw [initial,List.mem_toFinset,List.mem_take_iff_idxOf_lt (h.mem.mpr hx)]

theorem split_sum (S : Finset P) {k : ℕ} (hk : k ≤ S.card) (f : List P → ℝ) :
    ∑ w ∈ orders S, f w =
      integral S (fun B => Lower S B ∧ B.card = k) (fun B => blockAvg S B (fun u v => f (u ++ v))) := by
  apply sum_partition S (orders S) _ (initial k) (· ++ ·) _ _ _ _ f
  · intro w hw
    have h := mem_orders.mp hw
    exact ⟨(h.piece k).1.1,(h.piece k).1,h.prefix_card hk⟩
  · rintro B _ ⟨hb,rfl⟩ u v hu hv
    exact ⟨mem_orders.mpr (Ext.append hb hu hv),hu.prefix_eq v⟩
  · intro w hw
    have h := (mem_orders.mp hw).piece k
    exact ⟨_,_,h.2.1,h.2.2,List.take_append_drop k w⟩
  · exact fun _ _ _ _ _ _ _ hu _ ht _ he => List.append_inj he (hu.len.trans ht.len.symm)

end Balance
end
end

/- Before -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S A B C : Finset P} {x y : P} {w u v : List P}

def prior (x : P) (w : List P) := initial (w.idxOf x) w

structure Before (S : Finset P) (x : P) (B : Finset P) : Prop where
  closed : Lower S B
  outside : x ∉ B
  forces : down S x ⊆ B

theorem Ext.mem_prior (h : Ext S w) (hy : y ∈ S) (x : P) :
    y ∈ prior x w ↔ w.idxOf y < w.idxOf x := h.mem_prefix hy _

theorem Before.sub (h : Before S x B) : B ⊆ S.erase x :=
  fun _ ha => mem_erase.mpr ⟨fun e => h.outside (e ▸ ha),h.closed.1 ha⟩

theorem Before.low (h : Before S x B) : Lower (S.erase x) B :=
  h.closed.narrow (Finset.erase_subset ..) h.sub

theorem Before.inter (h : Before S x A) (h' : Before S x B) : Before S x (A ∩ B) :=
  ⟨h.closed.inter h'.closed,fun he => h.outside (mem_inter.mp he).1,subset_inter h.forces h'.forces⟩

theorem Before.union (h : Before S x A) (h' : Before S x B) : Before S x (A ∪ B) :=
  ⟨h.closed.union h'.closed,fun he => (mem_union.mp he).elim h.outside h'.outside,
    Subset.trans h.forces subset_union_left⟩

theorem before_lattice (S : Finset P) (x : P) : IdealFamily (S.erase x) (Before S x) :=
  ⟨fun _ h => h.low,fun _ _ h h' => h.inter h',fun _ _ h h' => h.union h'⟩

theorem IdealFamily.constrain {D : Finset P → Prop} (hd : IdealFamily S D) (A B : Finset P) :
    IdealFamily S (fun I => D I ∧ A ⊆ I ∧ Disjoint I B) := by
  refine ⟨fun _ h => hd.ideal h.1,?_,?_⟩
  · rintro I J ⟨hi,ha,hb⟩ ⟨hj,hc,_⟩
    exact ⟨hd.both hi hj,subset_inter ha hc,hb.mono_left inter_subset_left⟩
  · rintro I J ⟨hi,ha,hb⟩ ⟨hj,_,hc⟩
    exact ⟨hd.either hi hj,Subset.trans ha subset_union_left,Finset.disjoint_union_left.mpr ⟨hb,hc⟩⟩

theorem Ext.before (hw : Ext S w) (x : P) (hx : x ∈ S) : Before S x (prior x w) := by
  refine ⟨(hw.piece _).1,fun h => lt_irrefl _ ((hw.mem_prior hx _).mp h),fun y hy => ?_⟩
  obtain ⟨hy,hxy⟩ := mem_filter.mp hy
  exact (hw.mem_prior hy _).mpr (hw.respects hy hx hxy)

theorem Before.free (h : Before S x B) (hx : x ∈ S) : available (S \ B) x := by
  refine ⟨mem_sdiff.mpr ⟨hx,h.outside⟩,fun y hy hl => ?_⟩
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  exact hl.eq_or_lt.resolve_right (fun ht => hn (h.forces (mem_filter.mpr ⟨hy,ht⟩)))

omit [PartialOrder P] in
theorem erase_diff (S B : Finset P) (x : P) : (S \ B).erase x = S.erase x \ B := by
  ext a
  simp only [mem_sdiff,mem_erase,and_assoc]

theorem Before.join (h : Before S x B) (hx : x ∈ S)
    (hu : Ext B u) (hv : Ext (S.erase x \ B) v) :
    Ext S (u ++ x :: v) :=
  Ext.append h.closed hu (Ext.prepend (h.free hx) (by rw [erase_diff]; exact hv))

theorem Ext.prior_eq (hw : Ext S (u ++ x :: v)) : prior x (u ++ x :: v) = u.toFinset := by
  rw [prior,hw.idx,initial,List.take_append_of_le_length (le_refl _),List.take_length]

theorem Ext.pair_split (h : Ext S (u ++ x :: v)) :
    Ext (prior x (u ++ x :: v)) u ∧ Ext (S.erase x \ prior x (u ++ x :: v)) v := by
  rw [h.prior_eq,← erase_diff]
  exact ⟨h.parts.2.1,h.parts.2.2.drop_head.2⟩

theorem prior_sum (hx : x ∈ S) (D : Finset P → Prop) (f : List P → ℝ) :
    ∑ w ∈ orders S, hit (D (prior x w)) * f w =
      integral (S.erase x) (fun B => Before S x B ∧ D B)
        (fun B => blockAvg (S.erase x) B (fun u v => f (u ++ x :: v))) := by
  rw [sum_hit_mul]
  apply sum_partition (S.erase x) _ _ (prior x) (fun u v => u ++ x :: v) _ _ _ _ f
  · intro w hw
    obtain ⟨h,hd⟩ := mem_filter.mp hw
    have hb := (mem_orders.mp h).before x hx
    exact ⟨hb.sub,hb,hd⟩
  · rintro B _ ⟨hb,hd⟩ u v hu hv
    have he := hb.join hx hu hv
    have he' := he.prior_eq.trans hu.letters
    exact ⟨mem_filter.mpr ⟨mem_orders.mpr he,by rwa [he']⟩,he'⟩
  · intro w hw
    have h := mem_orders.mp (mem_filter.mp hw).1
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (h.mem.mpr hx)
    exact ⟨u,v,h.pair_split.1,h.pair_split.2,rfl⟩
  · intro _ _ _ _ _ _ _ hu _ ht _ he
    exact (List.append_inj he (hu.len.trans ht.len.symm)).imp_right fun h => (List.cons.inj h).2

theorem integral_congr {D : Finset P → Prop} {f g : Finset P → ℝ}
    (h : ∀ I, D I → f I = g I) : integral S D f = integral S D g := by
  apply sum_congr rfl
  intro I _
  by_cases hd : D I
  · rw [h I hd]
  · simp [wt,hd]

theorem blockAvg_eq (S B : Finset P) (f g : List P → List P → ℝ)
    (h : ∀ u v, Ext B u → Ext (S \ B) v → f u v = g u v) :
    blockAvg S B f = blockAvg S B g :=
  av_congr fun u hu => av_congr fun v hv => h u v (mem_orders.mp hu) (mem_orders.mp hv)

theorem blockAvg_mul (S B : Finset P) (f g : List P → ℝ) :
    blockAvg S B (fun u v => f u * g v) = av (orders B) f * av (orders (S \ B)) g := by
  simp only [blockAvg,av_smul,av_mul]

theorem blockAvg_const (S B : Finset P) (c : ℝ) :
    blockAvg S B (fun _ _ => c) = c := by
  simp only [blockAvg,av_const (orders_nonempty _)]

end Balance
end
end

/- Timing -/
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
variable {P : Type} [DecidableEq P] {A B C : Finset P}
  {x : P} {w u v : List P} {i : ℕ}

def finish (A : Finset P) (w : List P) := w.length + 1 - entry A w.reverse

theorem finish_le (A : Finset P) (w : List P) : finish A w ≤ w.length := by
  have := entry_pos A w.reverse
  unfold finish;omega

theorem finish_rev (A : Finset P) (w : List P) :
    finish A w + entry A w.reverse = w.length + 1 := by
  exact Nat.sub_add_cancel (by simpa using entry_le A w.reverse)

theorem finish_empty (w : List P) : finish ∅ w = 0 := by
  unfold finish entry
  have h : w.reverse.findIdx (fun x => decide (x ∈ (∅ : Finset P))) = w.reverse.length :=
    List.findIdx_eq_length.mpr (by simp)
  rw [h,List.length_reverse,Nat.sub_self]

theorem entry_avoid (A : Finset P) (w : List P) :
    entry A w = w.length + 1 ↔ ∀ a ∈ w, a ∉ A := by
  rw [entry,Nat.add_left_inj,List.findIdx_eq_length]
  simp

theorem entry_append (A : Finset P) (u v : List P) :
    entry A (u ++ v) = if entry A u ≤ u.length then entry A u else u.length + entry A v := by
  simp only [entry,List.findIdx_append,Nat.succ_le_iff]
  split <;> omega

theorem entry_skip (h : ∀ a ∈ u, a ∉ A) (v : List P) :
    entry A (u ++ v) = u.length + entry A v := by
  rw [entry_append,(entry_avoid A u).mpr h]
  simp

theorem entry_after (A : Finset P) (u v : List P) :
    u.length < entry A (u ++ v) ↔ ∀ a ∈ u, a ∉ A := by
  rw [entry_append,← entry_avoid]
  have := entry_le A u
  have := entry_pos A v
  split <;> omega

theorem finish_before (A : Finset P) (u v : List P) :
    finish A (u ++ v) ≤ u.length ↔ ∀ a ∈ v, a ∉ A := by
  rw [finish,List.length_append,List.reverse_append]
  have h := entry_after A v.reverse u.reverse
  simp only [List.length_reverse,List.mem_reverse] at h
  rw [← h]
  omega

theorem finish_skip (u : List P) (h : ∀ a ∈ v, a ∉ A) :
    finish A (u ++ v) = finish A u := by
  rw [finish,finish,List.length_append,List.reverse_append,entry_skip (by simpa using h),
    List.length_reverse]
  omega

theorem entry_index (hA : ∀ a ∈ A, a ∈ w) (hi : i ≤ w.length) :
    i < entry A w ↔ ∀ a ∈ A, i ≤ w.idxOf a := by
  have he := entry_after A (w.take i) (w.drop i)
  rw [List.length_take,min_eq_left hi,List.take_append_drop] at he
  rw [he]
  constructor
  · intro hh a ha
    exact le_of_not_gt fun h => hh a ((List.mem_take_iff_idxOf_lt (hA a ha)).mpr h) ha
  · intro hh a hmem ha
    exact (hh _ ha).not_gt ((List.mem_take_iff_idxOf_lt (hA a ha)).mp hmem)

theorem entry_at (h : x ∈ w) (ha : x ∈ A) : entry A w ≤ w.idxOf x + 1 := by
  obtain ⟨u,v,rfl,hx⟩ := List.eq_append_cons_of_mem h
  rw [List.idxOf_append_of_notMem hx,List.idxOf_cons_self,add_zero,entry_append,entry_cons,ite_eq_left ha]
  split <;> omega

theorem entry_add (hx : x ∉ A) (hv : ∀ a ∈ u, a ∉ A) (v : List P) :
    entry A (u ++ x::v) = entry A (u ++ v) + 1 := by
  rw [entry_skip hv,entry_skip hv,entry_cons,ite_eq_right hx];omega

theorem finish_keep (hx : x ∉ A) (hv : ∀ a ∈ v, a ∉ A) (u : List P) :
    finish A (u ++ x::v) = finish A (u ++ v) := by
  rw [finish_skip u (v := x::v) (by simpa only [List.forall_mem_cons] using And.intro hx hv),
    finish_skip u hv]

variable [PartialOrder P] {S : Finset P}

theorem Ext.finish_index (h : Ext S w) (ha : A ⊆ S) (hi : i ≤ w.length) :
    finish A w ≤ i ↔ ∀ a ∈ A, w.idxOf a < i := by
  have he := entry_index (A := A) (w := w.reverse)
    (fun _ h' => List.mem_reverse.mpr (h.mem.mpr (ha h'))) (i := w.length-i)
    (by rw [List.length_reverse];omega)
  have hh := finish_rev A w
  rw [show (finish A w ≤ i) = (w.length-i < entry A w.reverse) by exact propext (by omega),he]
  exact forall_congr' fun a => forall_congr' fun ha' => by have := idx_reverse h (ha ha');omega

theorem Ext.entry_index (h : Ext S w) (ha : A ⊆ S) (hi : i ≤ w.length) :
    i < entry A w ↔ ∀ a ∈ A, i ≤ w.idxOf a :=
  Balance.entry_index (fun _ h' => h.mem.mpr (ha h')) hi

theorem Ext.finished (h : Ext S w) (ha : A ⊆ S) (hx : x ∈ A) :
    w.idxOf x < finish A w := (h.finish_index ha (finish_le A w)).mp le_rfl _ hx

theorem Ext.earliest (h : Ext S w) (hx : x ∈ S) (ha : x ∈ A) :
    entry A w ≤ w.idxOf x + 1 := entry_at (h.mem.mpr hx) ha

theorem Ext.spaced (h : Ext S w) (ha : A ⊆ S) (hb : B ⊆ S)
    (hc : ∀ a ∈ A, ∀ b ∈ B, a < b) : finish A w < entry B w := by
  apply (h.entry_index hb (finish_le A w)).mpr
  intro b hbb
  exact (h.finish_index ha (h.pos (hb hbb)).le).mpr fun a haa =>
    h.respects (ha haa) (hb hbb) (hc a haa b hbb)

def lastIn (S A : Finset P) : ℝ := av (orders S) fun w => finish A w

theorem lastIn_dual (S A : Finset P) :
    lastIn S A + firstIn (P := Pᵒᵈ) S A = S.card + 1 := by
  have he : firstIn (P := Pᵒᵈ) S A = av (orders S) (fun w => (entry A w.reverse : ℝ)) :=
    av_dual S (fun w => (entry A w : ℝ))
  rw [lastIn,he,← av_add]
  refine (av_congr (g := fun _ => (S.card : ℝ) + 1) ?_).trans (av_const (orders_nonempty _) _)
  intro w hw
  exact_mod_cast (finish_rev A w).trans (by rw [(mem_orders.mp hw).len])

end Balance
end
end

/- Slots -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S A B : Finset P} {x y : P} {w u v : List P} {i : ℕ}

def slots (S : Finset P) (x : P) (w : List P) :=
  Ico (finish (down S x) w) (entry (up S x) w)

def put (x : P) (i : ℕ) (w : List P) := w.take i ++ x :: w.drop i

theorem down_sub (S : Finset P) (x : P) : down S x ⊆ S.erase x := by
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  exact mem_erase.mpr ⟨h.ne,hy⟩

theorem up_sub (S : Finset P) (x : P) : up S x ⊆ S.erase x := by
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  exact mem_erase.mpr ⟨h.ne.symm,hy⟩

theorem slots_gap (hw : Ext (S.erase x) w) :
    finish (down S x) w < entry (up S x) w :=
  hw.spaced (down_sub ..) (up_sub ..) (fun _ ha _ hb =>
    lt_trans (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem slots_pos (hw : Ext (S.erase x) w) : (slots S x w).Nonempty :=
  ⟨_,mem_Ico.mpr ⟨le_rfl,slots_gap hw⟩⟩

theorem slots_eq (S : Finset P) (x : P) (w : List P) :
    (slots S x w).card = entry (up S x) w - finish (down S x) w := Nat.card_Ico .. 

theorem slot_bound (hi : i ∈ slots S x w) : i ≤ w.length :=
  Nat.le_of_lt_succ ((mem_Ico.mp hi).2.trans_le (entry_le ..))

theorem slot_left (hi : i ∈ slots S x w) : ∀ a ∈ w.take i, a ∉ up S x := by
  apply (entry_after _ _ _).mp
  rw [List.length_take,min_eq_left (slot_bound hi), List.take_append_drop]
  exact (mem_Ico.mp hi).2

theorem slot_right (hi : i ∈ slots S x w) : ∀ a ∈ w.drop i, a ∉ down S x := by
  apply (finish_before _ _ _).mp
  rw [List.length_take,min_eq_left (slot_bound hi),List.take_append_drop]
  exact (mem_Ico.mp hi).1

theorem slot_before (hw : Ext (S.erase x) w) (hi : i ∈ slots S x w) :
    Before S x (initial i w) := by
  have hl := (hw.piece i).1
  have hsub := Subset.trans hl.1 (Finset.erase_subset ..)
  refine ⟨⟨hsub,?_⟩,fun h => (mem_erase.mp (hl.1 h)).1 rfl,?_⟩
  · intro a ha b hb hle
    have hn : a ≠ x := by
      rintro rfl
      have hs := (mem_erase.mp (hl.1 hb)).1
      exact slot_left hi b (List.mem_toFinset.mp hb)
        (mem_filter.mpr ⟨hsub hb,hle.lt_of_ne hs.symm⟩)
    exact hl.2 (mem_erase.mpr ⟨hn,ha⟩) hb hle
  · intro a ha
    rw [hw.mem_prefix (down_sub _ _ ha)]
    exact (hw.finish_index (down_sub _ _) (slot_bound hi)).mp (mem_Ico.mp hi).1 _ ha

theorem Ext.place (hw : Ext (S.erase x) w) (hx : x ∈ S) (hi : i ∈ slots S x w) :
    Ext S (put x i w) :=
  (slot_before hw hi).join hx (hw.piece i).2.1 (hw.piece i).2.2

theorem idx_put (hw : Ext (S.erase x) w) (hx : x ∈ S) (hi : i ∈ slots S x w) :
    (put x i w).idxOf x = i := by
  rw [put,(hw.place hx hi).idx,List.length_take,min_eq_left (slot_bound hi)]

theorem erase_put (hw : Ext (S.erase x) w) (i : ℕ) :
    (put x i w).erase x = w := by
  have hn : x ∉ w.take i := fun h =>
    (mem_erase.mp (hw.mem.mp (List.mem_of_mem_take h))).1 rfl
  rw [put,List.erase_append_right _ hn,List.erase_cons_head,List.take_append_drop]

theorem erase_split (h : Ext S (u ++ x :: v)) : (u ++ x :: v).erase x = u ++ v := by
  rw [List.erase_append_right _ (fun hx => (legal.append.mp h.ok).2.2 x hx x (by simp) le_rfl),
      List.erase_cons_head]

theorem Ext.reduce (hw : Ext S w) (hx : x ∈ S) : Ext (S.erase x) (w.erase x) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (hw.mem.mpr hx)
  rw [erase_split hw]
  exact Ext.append (hw.before x hx).low hw.pair_split.1 hw.pair_split.2

theorem Ext.slot (hw : Ext S w) (hx : x ∈ S) : w.idxOf x ∈ slots S x (w.erase x) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (hw.mem.mpr hx)
  rw [hw.idx,erase_split hw,slots,mem_Ico,finish_before,entry_after]
  exact ⟨fun a ha hh =>
    (legal.cons.mp (legal.append.mp hw.ok).2.1).1 _ ha (mem_filter.mp hh).2.le,
    fun a ha hh => (legal.append.mp hw.ok).2.2 _ ha x (by simp) (mem_filter.mp hh).2.le⟩

theorem Ext.recover (hw : Ext S w) (hx : x ∈ S) :
    put x (w.idxOf x) (w.erase x) = w := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (hw.mem.mpr hx)
  rw [put,hw.idx,erase_split hw,List.take_left,List.drop_left]

theorem insertion_sum (hx : x ∈ S) (f : List P → ℝ) :
    ∑ w ∈ orders S, f w =
      ∑ v ∈ orders (S.erase x), ∑ i ∈ slots S x v, f (put x i v) := by
  symm
  rw [Finset.sum_sigma' _ (slots S x) (fun v i => f (put x i v))]
  apply sum_bij (fun z _ => put x z.2 z.1)
  · rintro ⟨v,i⟩ h
    obtain ⟨hv,hi⟩ := mem_sigma.mp h
    exact mem_orders.mpr ((mem_orders.mp hv).place hx hi)
  · rintro ⟨u,i⟩ hu ⟨v,j⟩ hv he
    obtain ⟨hu,hi⟩ := mem_sigma.mp hu
    obtain ⟨hv,hj⟩ := mem_sigma.mp hv
    change put x i u = put x j v at he
    have hw := congrArg (fun w => w.erase x) he
    rw [erase_put (mem_orders.mp hu),erase_put (mem_orders.mp hv)] at hw
    have he' : i = j := (idx_put (mem_orders.mp hu) hx hi).symm.trans
      ((congrArg (fun w => w.idxOf x) he).trans (idx_put (mem_orders.mp hv) hx hj))
    change u = v at hw
    subst u;subst i;rfl
  · intro w hw
    have h := mem_orders.mp hw
    exact ⟨⟨w.erase x,w.idxOf x⟩,mem_sigma.mpr ⟨mem_orders.mpr (h.reduce hx),h.slot hx⟩,h.recover hx⟩
  · exact fun _ _ => rfl

end Balance
end
end

/- Waiting -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P}
  {w : List P} {x y : P} {i : ℕ}

def lag (S : Finset P) (x : P) (w : List P) : ℝ :=
  rank w x - finish (down S x) w
def lead (S : Finset P) (x : P) (w : List P) : ℝ :=
  (entry (up S x) w : ℝ) - rank w x
def width (S : Finset P) (x : P) (w : List P) : ℝ :=
  (slots S x (w.erase x)).card
def wait (S : Finset P) (x : P) : ℝ := mean S x - lastIn S (down S x)

theorem av_insertion (hx : x ∈ S) (f : List P → ℝ) :
    av (orders S) f = av (orders S) (fun w =>
      av (slots S x (w.erase x)) (fun i => f (put x i (w.erase x)))) := by
  unfold av
  congr 1
  rw [insertion_sum hx,insertion_sum hx]
  apply sum_congr rfl
  intro w hw
  simp_rw [erase_put (mem_orders.mp hw)]
  rw [sum_const,nsmul_eq_mul]
  exact av_eq' _ _

theorem insertion_bound (hx : x ∈ S) {f g : List P → ℝ}
    (h : ∀ w, Ext (S.erase x) w →
      av (slots S x w) (fun i => f (put x i w)) ≤ av (slots S x w) (fun i => g (put x i w))) :
    av (orders S) f ≤ av (orders S) g := by
  rw [av_insertion hx f,av_insertion hx g]
  exact av_mono fun _ hw => h _ ((mem_orders.mp hw).reduce hx)

theorem width_put (hw : Ext (S.erase x) w) (i : ℕ) :
    width S x (put x i w) = (slots S x w).card := by
  rw [width,erase_put hw]

theorem width_one (hw : Ext S w) (hx : x ∈ S) :
    1 ≤ width S x w := by
  unfold width
  exact_mod_cast Nat.succ_le_of_lt (slots_pos (hw.reduce hx)).card_pos

theorem entry_put (hi : i ∈ slots S x w) :
    entry (up S x) (put x i w) = entry (up S x) w + 1 := by
  rw [put,entry_add (by simp [up]) (slot_left hi),List.take_append_drop]

theorem finish_put (hi : i ∈ slots S x w) :
    finish (down S x) (put x i w) = finish (down S x) w := by
  rw [put,finish_keep (by simp [down]) (slot_right hi),List.take_append_drop]

theorem lag_put (hw : Ext (S.erase x) w) (hx : x ∈ S) (hi : i ∈ slots S x w) :
    lag S x (put x i w) = i + 1 - (finish (down S x) w : ℝ) := by
  rw [lag,rank,idx_put hw hx hi,finish_put hi]

theorem lead_put (hw : Ext (S.erase x) w) (hx : x ∈ S) (hi : i ∈ slots S x w) :
    lead S x (put x i w) = (entry (up S x) w : ℝ) - i := by
  rw [lead,entry_put hi,rank,idx_put hw hx hi,Nat.cast_add,Nat.cast_one];ring

theorem span (hw : Ext S w) (hx : x ∈ S) :
    lag S x w + lead S x w = width S x w + 1 := by
  have he := hw.reduce hx
  have hi := hw.slot hx
  conv_lhs => rw [← hw.recover hx]
  rw [lag_put he hx hi,lead_put he hx hi,width,slots_eq,Nat.cast_sub (slots_gap he).le]
  ring

theorem av_reflect (a b : ℕ) (f : ℕ → ℝ) :
    av (Ico a b) f = av (Ico a b) (fun i => f (a + b - 1 - i)) := by
  symm
  apply av_transport (fun i => a + b - 1 - i)
  · intro i hi
    rw [mem_Ico] at *
    omega
  · intro i hi j hj he
    rw [mem_Ico] at hi hj
    omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨a + b - 1 - i,mem_Ico.mpr (by omega),by omega⟩
  · exact fun _ _ => rfl

theorem av_lag_lead (hx : x ∈ S) :
    av (orders S) (lag S x) = av (orders S) (lead S x) := by
  rw [av_insertion hx,av_insertion hx (lead S x)]
  apply av_congr
  intro w hw
  have he := (mem_orders.mp hw).reduce hx
  let v := w.erase x
  let a := finish (down S x) v
  let b := entry (up S x) v
  change av (Ico a b) (fun i => lag S x (put x i v)) =
    av (Ico a b) (fun i => lead S x (put x i v))
  rw [av_reflect]
  apply av_congr
  intro i hi
  have h : a ≤ i ∧ i < b := mem_Ico.mp hi
  have hr : a + b - 1 - i ∈ slots S x v := mem_Ico.mpr (by change a ≤ _ ∧ _ < b;omega)
  rw [lag_put he hx hr,lead_put he hx hi]
  change ((a+b-1-i : ℕ) : ℝ) + 1 - (a : ℝ) = (b : ℝ) - i
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one];ring

theorem av_lag (S : Finset P) (x : P) : av (orders S) (lag S x) = wait S x :=
  av_sub _ _ _

theorem av_lead (hx : x ∈ S) : av (orders S) (lead S x) = wait S x :=
  (av_lag_lead hx).symm.trans (av_lag S x)

theorem wait_alt (hx : x ∈ S) : wait S x = firstIn S (up S x) - mean S x := by
  rw [← av_lead hx]
  exact av_sub _ _ _

theorem width_avg (hx : x ∈ S) : av (orders S) (width S x) = 2 * wait S x - 1 := by
  have h := av_congr (I := orders S) (fun _ hw => span (mem_orders.mp hw) hx)
  rw [av_add,av_add,av_const (orders_nonempty _),av_lag,av_lead hx] at h
  linarith

theorem wait_one (hx : x ∈ S) : 1 ≤ wait S x := by
  have h := le_av (orders_nonempty S) (fun _ hw => width_one (mem_orders.mp hw) hx)
  rw [width_avg hx] at h
  linarith

end Balance
end
end

/- WaitBounds -/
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

theorem av_inv {α : Type} {I : Finset α} {f : α → ℝ} (hn : I.Nonempty)
    (hf : ∀ a ∈ I, 1 ≤ f a) :
    1 ≤ av I (fun a => 1 / f a) * av I f := by
  let c := av I f
  have hc : 0 < c := zero_lt_one.trans_le (le_av hn hf)
  have h : 2*c ≤ av I (fun a => (1/f a) * c^2 + f a) := by
    apply le_av hn
    intro a ha
    have hp : 0 < f a := zero_lt_one.trans_le (hf _ ha)
    field_simp
    nlinarith only [sq_nonneg (f a - c)]
  rw [av_add,av_mul] at h
  apply le_of_mul_le_mul_right _ hc
  change 2*c ≤ _ * c^2 + c at h
  change 1 * c ≤ _ * c * c
  linarith only [h]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S C : Finset P} {x y : P} {w : List P}

theorem inv_width (hx : x ∈ S) :
    av (orders S) (fun w => 1 / width S x w) = count (S.erase x) / count S := by
  rw [av,insertion_sum hx]
  change _ / count S = _
  congr 1
  calc
    _ = ∑ _ ∈ orders (S.erase x), (1 : ℝ) := by
      apply sum_congr rfl
      intro v hv
      have he := mem_orders.mp hv
      simp_rw [width_put he]
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (slots_pos he).card_pos.ne')]
    _ = _ := by simp [count]

theorem width_count (hx : x ∈ S) :
    1 ≤ (count (S.erase x) / count S) * (2*wait S x - 1) := by
  rw [← inv_width hx,← width_avg hx]
  exact av_inv (orders_nonempty S) (fun _ hw => width_one (mem_orders.mp hw) hx)

theorem wait_lower (_hx : x ∈ S) : wait S x ≤ mean S x :=
  sub_le_self _ (av_nonneg fun _ _ => Nat.cast_nonneg _)

theorem wait_min (hx : available S x) : wait S x = mean S x := by
  have he : down S x = ∅ := by
    ext y
    simp [down]
    exact hx.blocks
  rw [wait,he,lastIn]
  simp only [finish_empty,Nat.cast_zero,av_const (orders_nonempty _),sub_zero]

theorem wait_to (hx : x ∈ S) (hy : y ∈ S) (h : x < y) :
    wait S x ≤ delta S x y := by
  rw [wait_alt hx,delta]
  apply sub_le_sub_right
  apply av_mono
  intro w hw
  have he := (mem_orders.mp hw).earliest hy (mem_filter.mpr (show y ∈ S ∧ x < y from ⟨hy,h⟩) :
    y ∈ up S x)
  unfold rank
  exact_mod_cast he

theorem wait_from (hx : x ∈ S) (_hy : y ∈ S) (h : x < y) :
    wait S y ≤ delta S x y := by
  rw [wait,delta]
  apply sub_le_sub_left
  apply av_mono
  intro w hw
  have he := (mem_orders.mp hw).finished (A := down S y) (filter_subset _ _) (mem_filter.mpr ⟨hx,h⟩)
  unfold rank
  exact_mod_cast Nat.succ_le_of_lt he

theorem wait_dual (hx : x ∈ S) : wait (P := Pᵒᵈ) S x = wait S x := by
  have he := lastIn_dual S (down S x)
  have hm := mean_dual hx
  have h₁ : wait (P := Pᵒᵈ) S x = firstIn (P := Pᵒᵈ) S (down (P := P) S x) - mean (P := Pᵒᵈ) S x :=
    by
      have eq : up (P := Pᵒᵈ) S x = down S x := by ext a; simp only [up,down]; rfl
      exact (wait_alt (P := Pᵒᵈ) hx).trans (congrArg (fun A => firstIn (P := Pᵒᵈ) S A - mean (P := Pᵒᵈ) S x) eq)
  rw [h₁]
  change _ = mean S x - lastIn S (down S x)
  exact sub_eq_sub_iff_add_eq_add.mpr (by linarith only [he,hm])

theorem wait_upper (hx : x ∈ S) : mean S x + wait S x ≤ S.card + 1 := by
  have he : wait (P := Pᵒᵈ) S x ≤ mean (P := Pᵒᵈ) S x := wait_lower (P := Pᵒᵈ) hx
  linarith only [he,wait_dual hx,mean_dual hx]

theorem start_lower (hx : available S x) : 1 ≤ startP S x * (2*mean S x - 1) := by
  rw [startP,ite_eq_left hx,← wait_min hx]
  exact width_count hx.1

theorem start_upper (hx : x ∈ S) : startP S x * mean S x ≤ 1 := by
  rw [← first_single]
  have he := dropSum (show S.Nonempty from ⟨x,hx⟩) {x} (firstIn S {x})
  rw [← sum_erase_add _ _ hx] at he
  have hh : 0 ≤ ∑ v ∈ S.erase x, dropValue S {x} (firstIn S {x}) v := by
    apply sum_nonneg
    intro v hv
    have hn : v ∉ ({x} : Finset P) := by simpa using (mem_erase.mp hv).1
    rw [dropValue,ite_eq_right hn]
    by_cases ha : available S v
    · exact mul_nonneg (startP_nonneg ..) (sub_nonneg.mpr (first_erase ha hn))
    · rw [startP_zero ha,zero_mul]
  rw [dropValue,ite_eq_left (mem_singleton_self x),sub_zero] at he
  linarith only [he,hh]

end Balance
end
end
