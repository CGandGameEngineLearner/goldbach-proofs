import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartDigit

/- RecipeDiff -/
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

namespace Recipe
variable {R : Recipe}

open Balance.Matrix
theorem Good.g₀_limit (h : R.Good m) (hg : Blocks m R.g₀ 127) :
    ∀ i < m, left (digit R.g₀ i) < offset := by
  intro i hi
  have ht : (read R.g₀ i).1 ≤ (read R.g i).1 := by
    rw [h.read_g hg hi,Prod.fst_add]
    apply le_add_of_nonneg_right
    split <;> simp
  have hm : left (digit R.g₀ i) ≤ left (digit R.g i) := Nat.cast_le (α := ℝ) |>.mp ht
  exact hm.trans_lt (bits_lo (h.basic.g_bound _ hi).fst (by decide : 30 ≤ 96))

theorem Good.read_pre (h : R.Good m) (hg : Blocks m R.g₀ 127) (ha : R.active = true)
    (hi : i < m) :
    read R.pre i = read R.g₀ i + (if R.num = i then (0,(R.price:ℝ)) else 0) := by
  have hl : R.price < 2^235 := bits_lo (signed_lt (h.live ha).r_ok) (by decide)
  have he := block_place m R.num (room_coef hl)
  change read (R.g₀ + place (spot R.num) (coef R.price)) i = _
  rw [(hg.add he (by decide)).2 i hi,read_place_coef hl]

theorem Good.read_nr (h : R.Good m) (hg : Blocks m R.g₀ 127) (ha : R.active = true)
    (hi : i < m) :
    read R.nr i = (read R.g₀ i + (if R.num = i then (0,(R.r:ℝ)) else 0)) -
      (0,(R.mu:ℝ)*(read R.g₀ i).1) := by
  have hl := h.live ha
  have he := weighted_coef hl.mu_lt (h.g₀_limit hg)
  have hn : R.neg = coef (R.mu*(R.g₀ &&& (pads m).umask)) := by rw [neg,h.pads_eq];rfl
  rw [← hn] at he
  have hb : Blocks m (R.pre - R.neg) 1 := hl.nr_bound.block (by decide) (by decide)
  change read (R.pre - R.neg) i = _
  rw [hb.sub he.1 (by decide) hl.sub hi,h.read_pre hg ha hi,he.2 i hi,
    show (R.price:ℝ) = (R.r:ℝ) from (valid_signed hl.r_ok).1]

end Recipe

end Balance.Packet
end
end

/- DigitSum -/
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

def SumFits (m x n : ℕ) := ∀ i < m, digit x i ≤ n * 2^113

theorem SumFits.add (gx : SumFits m x a) (gy : SumFits m y b) (hn : a+b ≤ 128) :
    SumFits m (x+y) (a+b) ∧ ∀ i < m, digit (x+y) i = digit x i + digit y i := by
  have hm : ∀ i < m, digit x i + digit y i ≤ (a+b)*2^113 :=
    fun i hi => sum_lim (gx i hi) (gy i hi)
  have he : ∀ i < m, digit (x+y) i = digit x i + digit y i :=
    fun _ hi => digit_add hi (fun _ hj => ((hm _ hj).trans_lt (in_room hn _)).trans_le (lt_radix (by decide)))
  exact ⟨fun i hi => by rw [he i hi];exact hm i hi,he⟩

theorem digits_sum {α : Type} (l : List α) (f : α → ℕ)
    (hn : l.length ≤ 128) (h : ∀ x ∈ l, SumFits m (f x) 1) :
    SumFits m (l.map f).sum l.length ∧
    ∀ i < m, (digit (l.map f).sum i:ℝ) = (l.map (fun x => (digit (f x) i:ℝ))).sum := by
  induction l with
  | nil => simp [SumFits,digit_zero]
  | cons x xs ih =>
    rw [List.length_cons] at hn
    have ht := ih (by omega) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have he := (h x List.mem_cons_self).add ht.1 (by omega)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨by rw [Nat.add_comm xs.length];exact he.1,fun i hi => ?_⟩
    rw [he.2 i hi,Nat.cast_add,ht.2 i hi]

theorem pay_zero (m k : ℕ) : SumFits m 0 k := by simp [SumFits,digit_zero]

theorem pay_one (m i : ℕ) (ha : a < 2^113) : SumFits m (place (spot i) a) 1 := by
  intro j _
  rw [digit_place (ha.trans_le (lt_radix (by decide))),one_mul]
  split
  · exact ha.le
  exact Nat.zero_le _

end Balance.Packet
end
end

/- RecipeLoss -/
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

namespace Recipe
variable {R : Recipe}

def marked (R : Recipe) (x : Item) := Nat.beq (Nat.sub x.key R.key) R.u.last
def amount (R : Recipe) (x : Item) :=
  bif R.marked x then Nat.add x.b (Nat.mul (Nat.land x.g R.pad.umask) R.pen) else x.b
def loss (R : Recipe) (i : ℕ) (x : Item) :=
  (digit x.b i:ℝ) + (if R.marked x then (R.pen:ℝ) else 0) * (read x.g i).1

theorem lost_sum (R : Recipe) (l : List Item) :
    lost R.u R.key R.pen l = (l.map R.amount).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lost,ih,List.map_cons,List.sum_cons]
    rfl

theorem Good.amount_info (h : R.Good m) {x : Item}
    (hg : Bound m x.g 30 138) (hb : ∀ i < m, digit x.b i < 2^110) :
    SumFits m (R.amount x) 1 ∧ ∀ i < m, (digit (R.amount x) i:ℝ) = R.loss i x := by
  by_cases hx : R.marked x = true
  · have he : R.amount x = x.b + R.pen*(x.g &&& (pads m).umask) := by
      rw [amount,hx,h.pads_eq,mul_comm R.pen]
      rfl
    have hp := h.basic.pen_lt
    have hf : ∀ j < m, digit (R.pen*(x.g &&& (pads m).umask)) j = R.pen * left (digit x.g j) :=
      fun _ hj => weighted_digit (bits_lo hp (by decide))
        (fun j hk => bits_lo (hg j hk).fst (by decide : 30 ≤ 96)) hj
    have ht : ∀ i < m, digit x.b i + digit (R.pen*(x.g &&& (pads m).umask)) i < 2^113 := by
      intro i hi
      rw [hf _ hi]
      exact bits_add (bits_lo (hb _ hi) (by decide : 110 ≤ 112)) (bits_mul hp (hg _ hi).fst)
    have hd : ∀ i < m,
        digit (R.amount x) i = digit x.b i + digit (R.pen*(x.g &&& (pads m).umask)) i :=
      fun i hi => by rw [he,digit_add hi (fun j hj => (ht _ hj).trans_le (lt_radix (by decide)))]
    constructor <;> intro i hi
    · rw [hd _ hi,one_mul]
      exact (ht i hi).le
    rw [hd _ hi,hf _ hi,loss,ite_eq_left hx,Nat.cast_add,Nat.cast_mul]
    rfl
  have he : R.amount x = x.b := by rw [amount,Bool.cond_eq_ite,ite_eq_right hx]
  constructor <;> intro i hi
  · rw [he,one_mul]
    exact (bits_lo (hb _ hi) (by decide : 110 ≤ 113)).le
  rw [he,loss,ite_eq_right hx,zero_mul,add_zero]

theorem Good.lost_info (h : R.Good m)
    (hg : ∀ x ∈ R.es, Bound m x.g 30 138)
    (hb : ∀ x ∈ R.es, ∀ i < m, digit x.b i < 2^110) :
    SumFits m (lost R.u R.key R.pen R.es) R.es.length ∧
    ∀ i < m, (digit (lost R.u R.key R.pen R.es) i:ℝ) = (R.es.map (R.loss i)).sum := by
  rw [lost_sum]
  have he := digits_sum R.es R.amount (h.len.trans (by decide))
    (fun x hx => (h.amount_info (hg x hx) (hb x hx)).1)
  refine ⟨he.1,fun i hi => ?_⟩
  rw [he.2 i hi]
  exact congrArg List.sum (List.map_congr_left fun x hx => (h.amount_info (hg x hx) (hb x hx)).2 i hi)

end Recipe

end Balance.Packet
end
end

/- DigitFlag -/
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

open Balance.Matrix

def testCost (m z : ℕ) := 2^340 * (z &&& (pads m).umask)
def guarded (m z : ℕ) := z ||| (pads m).mark

theorem fee_lt (h : x < 2^96) : 2^340*x < 2^442 := by
  have he : 2^340 * 2^96 = 2^436 := (pow_add 2 340 96).symm
  exact (Nat.mul_lt_mul_of_pos_left h (two_pow_pos 340)).trans_le
    (he.symm ▸ (two_pow (by decide : 436 ≤ 442)))

theorem digit_fee (hv : Bound m z 96 198) (hi : i < m) :
    digit (testCost m z) i = 2^340 * left (digit z i) := by
  rw [testCost,digit_mul hi,digit_masked hi (hv i hi).fst]
  intro j hj
  rw [digit_masked hj (hv j hj).fst]
  exact (fee_lt (hv j hj).fst).trans_le (lt_radix (by decide))

theorem fee_small (m z : ℕ) : testCost m z < radix^m := by
  have he : testCost m z ≤ 2^340 * (ones m * lo 96) := Nat.mul_le_mul_left _ Nat.and_le_right
  rw [mul_left_comm] at he
  exact he.trans_lt (repeat_small _ ((fee_lt (lo_lt _)).trans_le (lt_radix (by decide))))

theorem digit_guard (hv : Bound m z 96 198) (hi : i < m) :
    digit (guarded m z) i = digit z i + 2^442 := by
  rw [guarded,digit_or,digit_mark hi]
  exact Nat.or_two_pow_eq_add_of_lt (hv i hi).lt

theorem guard_fee (hv : Bound m z 96 198) (hi : i < m) :
    digit (testCost m z) i ≤ digit (guarded m z) i := by
  rw [digit_fee hv hi,digit_guard hv hi]
  exact (fee_lt (hv i hi).fst).le.trans (Nat.le_add_left ..)

theorem digit_diff (hv : Bound m z 96 198) (hi : i < m) :
    digit (guarded m z - testCost m z) i =
      digit z i + 2^442 - 2^340 * left (digit z i) := by
  have hl := by_digits (x := guarded m z) (fee_small m z) (fun _ => guard_fee hv)
  rw [digit_sub hi hl (fun _ => guard_fee hv),digit_fee hv hi,digit_guard hv hi]

set_option maxRecDepth 8192 in
theorem negative (h : score (read z i) < 0) (hs : Slim (digit z i) a b) :
    digit z i < 2^340 * left (digit z i) := by
  rw [read,point,score,val_shift,sub_neg] at h
  dsimp only at h
  have hl : right (digit z i) < offset * left (digit z i) := by exact_mod_cast h
  have hm := Nat.mul_le_mul_left low hl
  rw [Nat.mul_succ,← mul_assoc,show low*offset = 2^340 from (pow_add 2 244 96).symm] at hm
  have he := hs.eq
  rw [val_pair] at he
  have := left_lt (digit z i)
  omega

variable {l : List Tree}

set_option maxRecDepth 8192 in
theorem bit_flag (hv : Bound m z 96 198) (hi : i < m) (h : score (read z i) < 0) :
    (digit (bad (padded m l) z) i).testBit 442 = true := by
  have he : digit (guarded m z - testCost m z) i < 2^442 := by
    rw [digit_diff hv hi]
    have := negative h (hv i hi)
    have := two_pow_pos 442
    omega
  have ht : bad (padded m l) z = (pads m).mark &&&
      ((guarded m z - testCost m z) ^^^ (pads m).mark) := by
    change (pads m).mark &&& ((guarded m z - ((z &&& (pads m).umask) <<< 340)) ^^^ (pads m).mark) = _
    rw [Nat.shiftLeft_eq,mul_comm]
    rfl
  rw [ht,digit_and,digit_xor,digit_mark hi,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_two_pow_self,Nat.testBit_lt_two_pow he]
  rfl

theorem shares_bit (hx : (digit x i).testBit k = true) (hy : (digit y i).testBit k = true) :
    Nat.beq (Nat.land x y) 0 = false := by
  have hn : x &&& y ≠ 0 := by
    intro e
    have he := congrArg (fun t => (digit t i).testBit k) e
    rw [digit_and,Nat.testBit_and,hx,hy,digit_zero] at he
    simp at he
  exact Bool.eq_false_iff.mpr (by rw [Ne,Nat.beq_eq];exact hn)

end Balance.Packet
end
end

/- MatrixSafe -/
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

open Finset
open scoped Classical
noncomputable section
namespace Balance.Matrix
variable {α : Type} [SemilatticeSup α]

namespace Table
variable (D : Table α) {x y : Vec α} {k h i j b : α} {c : ℝ} {w : List α}

theorem stable_choose (hx : D.stable x) (k : α) : D.stable (choose k x) := by
  intro a ha
  rw [choose]
  split
  · exact hx a ha
  · exact safe_zero

theorem stable_action (hx : D.stable x) : D.stable (D.action x) := by
  intro a ha
  apply sum_induction _ Safe (fun _ _ => Safe.add) safe_zero
  intro b hb
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact Safe.send (D.nonneg b hb a ha he) (hx b hb)

theorem stable_step (hx : D.stable x) (k : α) : D.stable (D.step k x) := by
  have he := D.stable_choose hx k
  exact fun a ha => (he _ ha).add (D.stable_action he a ha)

theorem stable_output (hx : D.stable x) (w : List α) : 0 ≤ D.output w x := by
  induction w generalizing x with
  | nil => exact (hx _ D.at_top).2
  | cons a w ih => exact ih (D.stable_step hx a)

theorem regular_choose (hx : D.regular x) (k : α) : D.regular (choose k x) := by
  intro a ha
  rw [choose]
  split
  · exact hx a ha
  · exact le_rfl

theorem regular_action (hx : D.regular x) : D.regular (D.action x) := by
  intro a ha
  rw [action,Prod.fst_sum]
  apply sum_nonneg
  intro b hb
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact mul_nonneg (D.nonneg b hb a ha he).1 (hx b hb)

theorem regular_diff (hx : D.regular x) (k : α) : D.regular (D.diff k x) :=
  D.regular_action (D.regular_choose hx k)

theorem regular_step (hx : D.regular x) (k : α) : D.regular (D.step k x) :=
  fun _ ha => add_nonneg (D.regular_choose hx k _ ha) (D.regular_diff hx k _ ha)

theorem support_choose (x : Vec α) (k : α) : D.supported k (choose k x) :=
  fun _ _ h => ite_eq_right h

theorem support_diff (x : Vec α) (k : α) : D.supported k (D.diff k x) := by
  intro a ha he
  refine sum_eq_zero fun b hb => ?_
  have hm := mem_filter.mp hb
  rw [D.support_choose x k b hm.1 (fun h => he (h.trans hm.2)),combine_zero]

theorem support_step (x : Vec α) (k : α) : D.supported k (D.step k x) := by
  intro a ha he
  rw [step,Pi.add_apply,D.support_choose x k a ha he,D.support_diff x k a ha he,add_zero]

def remainder (k h : α) (x : Vec α) : Vec α :=
  fun a => if k ≤ a ∧ ¬ h ≤ a then x a else 0

theorem choose_split (hl : k ≤ h) (x : Vec α) :
    choose k x = choose h x + remainder k h x := by
  funext a
  rw [Pi.add_apply,choose,choose,remainder]
  by_cases e : h ≤ a
  · simp [e,hl.trans e]
  simp [e]

def bad (x : Vec α) (i : α) := i ∈ D.keys ∧ score (x i) < 0
def keeps (k h : α) (x : Vec α) := ∀ i, D.bad x i → k ≤ i → h ≤ i

set_option maxRecDepth 2800 in
theorem stable_remainder (hx : D.regular x) (he : D.keeps k h x) :
    D.stable (remainder k h x) := by
  intro a ha
  rw [remainder]
  split
  · rename_i hq
    refine ⟨hx a ha,?_⟩
    refine le_of_not_gt ?_
    intro ht
    have hc : D.bad x a := ⟨ha,ht⟩
    exact hq.2 (he a hc hq.1)
  · exact safe_zero

theorem diff_cmp (hl : k ≤ h) (hx : D.regular x) (he : D.keeps k h x) (w : List α) :
    D.output w (D.diff h x) ≤ D.output w (D.diff k x) := by
  change _ ≤ D.output w (D.action (choose k x))
  rw [choose_split hl x,D.action_add,D.output_add]
  exact le_add_of_nonneg_right (D.stable_output (D.stable_action (D.stable_remainder hx he)) w)

theorem step_cmp (hl : k ≤ h) (hx : D.regular x) (he : D.keeps k h x) (w : List α) :
    D.output w (D.step h x) ≤ D.output w (D.step k x) := by
  rw [step,step,D.output_add,D.output_add]
  apply add_le_add _ (D.diff_cmp hl hx he w)
  rw [choose_split hl x,D.output_add]
  exact le_add_of_nonneg_right (D.stable_output (D.stable_remainder hx he) w)

end Table

end Balance.Matrix
end
end

/- MatrixInduct -/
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

open Finset
open scoped Classical
noncomputable section
namespace Balance.Matrix
variable {α : Type} [SemilatticeSup α]

namespace Table
variable (D : Table α) {x y : Vec α} {k h i j b : α} {c : ℝ} {w : List α}

def needed (x : Vec α) (h : α) :=
  (∃ i, D.bad x i ∧ h ≤ i) ∧
  (∀ j ∈ D.keys, h < j → ∃ i, D.bad x i ∧ h ≤ i ∧ ¬ j ≤ i)

set_option maxRecDepth 3000 in
theorem choose_needed (hx : D.supported b x)
    (base : b ∈ D.keys ∨ ∀ k ∈ D.keys, b ≤ k) (hk : k ∈ D.keys)
    (hb : ∃ i, D.bad x i ∧ k ≤ i) :
    ∃ h ∈ D.keys, b ≤ h ∧ k ≤ h ∧ D.keeps k h x ∧ D.needed x h := by
  let T := D.keys.filter fun h => k ≤ h ∧ D.keeps k h x
  have ht : T.Nonempty :=
    ⟨k,mem_filter.mpr ⟨hk,le_rfl,fun _ _ e => e⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_maximal ht
  obtain ⟨ha,hl,hg⟩ := mem_filter.mp ha
  have hs : b ≤ a := by
    rcases base with hb'|hb'
    · have hh : b ⊔ a ∈ D.keys := D.joins b hb' a ha
      have hw : b ⊔ a ∈ T := by
        apply mem_filter.mpr
        refine ⟨hh,hl.trans le_sup_right,?_⟩
        intro t ht hkt
        refine sup_le ?_ (hg t ht hkt)
        by_contra hh'
        have he := ht.2
        rw [hx t ht.1 hh'] at he
        exact safe_zero.2.not_gt he
      exact le_sup_left.trans (hm hw le_sup_right)
    exact hb' _ ha
  refine ⟨a,ha,hs,hl,hg,?_,?_⟩
  · obtain ⟨i,hi,hki⟩ := hb
    exact ⟨i,hi,hg i hi hki⟩
  intro j hj haj
  by_contra! he
  have hj' : j ∈ T := mem_filter.mpr ⟨hj,hl.trans haj.le,fun i h h' => he i h (hg i h h')⟩
  exact haj.not_ge (hm hj' haj.le)

set_option maxRecDepth 3000 in
theorem by_requirements (hx : D.regular x) (hb : D.supported b x)
    (base : b ∈ D.keys ∨ ∀ k ∈ D.keys, b ≤ k)
    (hc₀ : 0 ≤ c) (hc : c ≤ score (x D.top))
    (branches : ∀ h ∈ D.keys, b ≤ h → h ≠ D.top → D.needed x h →
      D.covers (D.diff h x) 0 ∨ D.covers (D.step h x) c) :
    D.covers x c := by
  intro w hw
  induction w with
  | nil => exact hc
  | cons k w ih =>
    obtain ⟨hp,hw⟩ := hw
    obtain ⟨hs,hp⟩ := List.pairwise_cons.mp hp
    have ht : D.sorted w := ⟨hp,fun a ha => hw a (List.mem_cons_of_mem _ ha)⟩
    have hk := hw k List.mem_cons_self
    have h₀ (h : 0 ≤ D.output w (D.diff k x)) : c ≤ D.output (k::w) x := by
      rw [output,step,D.output_add,D.choose_output hk hs]
      exact (ih ht).trans (le_add_of_nonneg_right h)
    by_cases he : ∃ i, D.bad x i ∧ k ≤ i
    · obtain ⟨j,hj,hb',hj',hg,hn⟩ := D.choose_needed hb base hk he
      by_cases ht' : j = D.top
      · subst j
        obtain ⟨i,hi,hi'⟩ := hn.1
        have hh := le_antisymm (D.bounded i hi.1) hi'
        subst i
        exact (hi.2.not_ge (hc₀.trans hc)).elim
      rcases branches j hj hb' ht' hn with h|h
      · exact h₀ ((h w ht).trans (D.diff_cmp hj' hx hg w))
      exact (h w ht).trans (D.step_cmp hj' hx hg w)
    apply h₀
    apply D.stable_output
    apply D.stable_action
    intro a ha
    rw [choose]
    split
    · rename_i hka
      have h : ¬score (x a) < 0 := fun h => he ⟨a,⟨ha,h⟩,hka⟩
      exact ⟨hx a ha,le_of_not_gt h⟩
    · exact safe_zero

end Table

end Balance.Matrix
end
end

/- MatrixLast -/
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

open Finset
open scoped Classical
noncomputable section
namespace Balance.Matrix
variable {α : Type} [SemilatticeSup α]

namespace Table
variable (D : Table α) {x y : Vec α} {k h i j b : α} {c : ℝ} {w : List α}

def lastPair (k : α) :=
  k ∈ D.keys ∧ k ≠ D.top ∧ (D.entry k D.top).1 = 1 ∧
    ∀ h ∈ D.keys, k ≤ h → h = k ∨ h = D.top

theorem pair_action (hk : D.lastPair k) (hs : D.supported k x)
    (hh : h ∈ D.keys) (he : k ≤ h) :
    D.action x h = combine (D.entry k h) (x k) := by
  rw [action,sum_eq_single_of_mem k (mem_filter.mpr ⟨hk.1,he⟩)]
  intro a ha ha'
  obtain ⟨ha,hle⟩ := mem_filter.mp ha
  by_cases hka : k ≤ a
  · have ht := (hk.2.2.2 a ha hka).resolve_left ha'
    have ht' := le_antisymm (D.bounded h hh) (ht ▸ hle)
    rw [ht,ht',D.last,zero_combine]
  · rw [hs a ha hka,combine_zero]

theorem step_support (hx : D.supported k x) (a : α) : D.supported k (D.step a x) := by
  intro j hj hn
  rw [step,Pi.add_apply]
  have h₁ (i : α) (hi : i ∈ D.keys) (he : i ≤ j) : choose a x i = 0 := by
    rw [choose,hx i hi (fun h => hn (h.trans he)),ite_self]
  rw [h₁ j hj le_rfl,zero_add]
  refine sum_eq_zero fun i hi => ?_
  rw [h₁ i (mem_filter.mp hi).1 (mem_filter.mp hi).2,combine_zero]

theorem pair_coordinates (hk : D.lastPair k) (hs : D.supported k (choose h x))
    (hh : h ∈ D.keys) :
    D.step h x k = choose h x k + (0,(D.entry k k).2*(choose h x k).1) ∧
    D.step h x D.top = x D.top + ((choose h x k).1,
      (D.entry k D.top).2*(choose h x k).1+(choose h x k).2) := by
  have he := D.pair_action hk hs hk.1 le_rfl
  have ht := D.pair_action hk hs D.at_top (D.bounded k hk.1)
  have hu : choose h x D.top = x D.top := ite_eq_left (D.bounded h hh)
  simp only [step,diff,Pi.add_apply,he,ht,hu,combine,D.diagonal _ hk.1,hk.2.2.1,zero_mul,add_zero,one_mul,and_self]

def curve (k : α) (x : Vec α) (t : ℕ) :=
  score (x D.top) + t*(score (x k)+(D.entry k D.top).2*(x k).1) +
    t*(t-1:ℝ)/2*((D.entry k k).2*(x k).1)

theorem curve_next (hk : D.lastPair k) (hs : D.supported k (choose h x))
    (hh : h ∈ D.keys) (he : h ≤ k) (t : ℕ) :
    D.curve k (D.step h x) t = D.curve k x (t+1) := by
  obtain ⟨h₁,h₂⟩ := D.pair_coordinates hk hs hh
  have ht : choose h x k = x k := ite_eq_left he
  simp only [curve,score,h₁,h₂,ht,Prod.fst_add,Prod.snd_add,Nat.cast_succ]
  ring

theorem curve_stop (hk : D.lastPair k) (hs : D.supported k (choose h x))
    (hh : h ∈ D.keys) (he : ¬ h ≤ k) (t : ℕ) :
    D.curve k (D.step h x) t = D.curve k x 0 := by
  obtain ⟨h₁,h₂⟩ := D.pair_coordinates hk hs hh
  have ht : choose h x k = 0 := ite_eq_right he
  simp [curve,score,h₁,h₂,ht]

theorem curve_eval (hk : D.lastPair k) (hs : D.supported k x) (hw : D.sorted w) :
    ∃ t, D.output w x = D.curve k x t := by
  induction w generalizing x with
  | nil => exact ⟨0,by simp [output,curve]⟩
  | cons a w ih =>
    have ha := hw.2 a List.mem_cons_self
    obtain ⟨t,ht⟩ := ih (D.step_support hs a) ⟨(List.pairwise_cons.mp hw.1).2,
      fun j hj => hw.2 j (List.mem_cons_of_mem _ hj)⟩
    have hh : D.supported k (choose a x) :=
      fun i hi he => by rw [choose,hs i hi he,ite_self]
    rw [output,ht]
    by_cases h : a ≤ k
    · exact ⟨t+1,D.curve_next hk hh ha h t⟩
    exact ⟨0,D.curve_stop hk hh ha h t⟩

theorem by_curve (hk : D.lastPair k) (h : ∀ t, c ≤ D.curve k x t) :
    D.covers (D.step k x) c := by
  intro w hw
  obtain ⟨t,ht⟩ := D.curve_eval hk (D.support_step x k) hw
  rw [ht,D.curve_next hk (D.support_choose x k) hk.1 le_rfl t]
  exact h _

end Table

end Balance.Matrix
end
end

/- Layout -/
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

open Balance.Matrix
variable {α : Type} [SemilatticeSup α] {D : Table α} {U : Unit}
  {g h r t : α} {v : Vec α} {l : List Tree}

structure Layout (D : Table α) where
  size : ℕ
  index : α → ℕ
  row : α → ℕ
  tree : α → Tree
  small : D.keys.card ≤ 127
  inside : ∀ r ∈ D.keys, index r < size
  high : index D.top = size - 1
  limit : ∀ g ∈ D.keys, Bound size (row g) 30 110
  entry : ∀ g ∈ D.keys, ∀ h ∈ D.keys,
    read (row g) (index h) = if g ≤ h then D.entry g h else 0

namespace Layout
variable (L : Layout D)
def names (r : α) := (spot (L.index r), L.row r)
def supList (r : α) (s : List α) :=
  s.Nodup ∧ ∀ h, h ∈ s ↔ h ∈ D.keys ∧ r ≤ h ∧ h ≠ D.top

def marks (r : α) (u : Unit) :=
  ∀ h ∈ D.keys, digit u.incl (L.index h) = if r ≤ h then lo 488 else 0

def sections (r : α) (u : Unit) :=
  ∀ a ∈ u.strip, ∃ g ∈ D.keys, r < g ∧
    ∀ h ∈ D.keys, r ≤ h → ¬g ≤ h → digit a (L.index h) = lo 488

def lastNode (r : α) (u : Unit) :=
  D.lastPair r ∧ u.j = spot (L.index r) ∧ (u.p:ℝ) = (D.entry r D.top).2 ∧
    (u.q:ℝ) = (D.entry r r).2

def matrixNode (r : α) (u : Unit) :=
  ∃ s, supList (D := D) r s ∧ u.rows = s.map L.names

def ready (r : α) :=
  ∃ u s, L.tree r = .mk u s ∧ L.marks r u ∧ L.sections r u ∧
    (u.rows = [] → L.lastNode r u) ∧ (u.rows ≠ [] → L.matrixNode r u) ∧
    ∀ t ∈ D.keys, r < t → t ≠ D.top → L.tree t ∈ s

def lists (l : List Tree) (r : α) :=
  ∀ t ∈ D.keys, r ≤ t → t ≠ D.top → L.tree t ∈ l

def shows (z : ℕ) (v : Vec α) := ∀ h ∈ D.keys, read z (L.index h) = v h

theorem regular (hv : L.shows z v) : D.regular v := by
  intro g hg
  rw [← hv g hg]
  exact (read_nonneg ..).1

include L in
theorem size_list {s : List α} (hs : supList (D := D) r s) : s.length ≤ 127 := by
  have he : s.toFinset ⊆ D.keys := fun h hx => ((hs.2 h).mp (List.mem_toFinset.mp hx)).1
  rw [← List.toFinset_card_of_nodup hs.1]
  exact (card_le_card he).trans L.small

theorem value (hv : L.shows z v) (hh : h ∈ D.keys) :
    atSpot z (spot (L.index h)) = v h := by rw [← read_eq,hv _ hh]

theorem top_value (hv : L.shows z v) :
    atSpot z (pads L.size).high = v D.top := by
  change atSpot z (spot (L.size-1)) = _
  rw [← L.high,L.value hv D.at_top]

theorem upper
    (e : L.tree r = .mk U l)
    (s : ∀ t ∈ D.keys, r < t → t ≠ D.top → L.tree t ∈ l) :
    L.lists (l ++ [.mk U l]) r := by
  intro t ht hl hn
  rcases hl.eq_or_lt with rfl|hl
  · rw [e]
    simp
  exact List.mem_append_left _ (s t ht hl hn)

end Layout

end Balance.Packet
end
end

/- LayoutDot -/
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

open Balance.Matrix
variable {α : Type} [SemilatticeSup α] {D : Table α} {U : Unit}
  {g h r t : α} {v : Vec α} {l : List Tree}

namespace Layout
variable (L : Layout D)

def product (z : ℕ) (g : α) := getCell z (spot (L.index g)) * L.row g

theorem dot_as_sum (z : ℕ) (s : List α) :
    dot z (s.map L.names) = (s.map (L.product z)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,names,dot,ih,List.map_cons,List.sum_cons]
    rfl

theorem prod_info (hz : Bound L.size z 96 198) (hg : g ∈ D.keys) :
    Blocks L.size (L.product z g) 1 ∧ ∀ i < L.size,
      read (L.product z g) i = combine (read z (L.index g)) (read (L.row g) i) := by
  have he := hz _ (L.inside _ hg)
  rw [product,read_cell he]
  exact block_prod he (L.limit _ hg) le_rfl le_rfl le_rfl (by decide) (by decide)

theorem prod_point (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (hg : g ∈ D.keys) (hh : h ∈ D.keys) (hr : r ≤ g) :
    read (L.product z g) (L.index h) =
      if g ≤ h then combine (D.entry g h) (Matrix.choose r v g) else 0 := by
  rw [(L.prod_info hz hg).2 _ (L.inside _ hh),L.entry g hg h hh,hv g hg,Matrix.choose,ite_eq_left hr]
  by_cases ht : g ≤ h
  · rw [ite_eq_left ht,ite_eq_left ht]
    ext <;> simp only [combine] <;> ring
  rw [ite_eq_right ht,ite_eq_right ht,combine_zero]

theorem sup_sum {s : List α} (hs : supList (D := D) r s) (hh : h ∈ D.keys) (v : Vec α) :
    (∑ g ∈ s.toFinset, if g ≤ h then combine (D.entry g h) (Matrix.choose r v g) else 0) =
      D.diff r v h := by
  rw [Table.diff,Table.action,sum_filter]
  apply sum_subset (fun g hg => ((hs.2 g).mp (List.mem_toFinset.mp hg)).1)
  intro g hg he
  by_cases hgh : g ≤ h
  · rw [ite_eq_left hgh]
    by_cases hrg : r ≤ g
    · have heq : g = D.top := by
        by_contra hn
        exact he (List.mem_toFinset.mpr ((hs.2 g).mpr ⟨hg,hrg,hn⟩))
      rw [heq,le_antisymm (D.bounded h hh) (heq ▸ hgh),D.last,zero_combine]
    rw [Matrix.choose,ite_eq_right hrg,combine_zero]
  rw [ite_eq_right hgh]

def net (z : ℕ) (u : Unit) := dot z u.rows &&& (pads L.size).mask

theorem dot_correct (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (hu : L.matrixNode r U) :
    Blocks L.size (L.net z U) 127 ∧ L.shows (L.net z U) (D.diff r v) := by
  obtain ⟨s,hs,he⟩ := hu
  have hn := L.size_list hs
  have hd := block_sum s (L.product z) (by omega) (fun g hg =>
    (L.prod_info hz ((hs.2 _).mp hg).1).1)
  rw [net,he,L.dot_as_sum]
  refine ⟨(hd.1.mono hn).cut,?_⟩
  intro h hh
  rw [read_cut (L.inside _ hh),hd.2 _ (L.inside _ hh),← List.sum_toFinset _ hs.1,
    ← sup_sum hs hh]
  apply sum_congr rfl
  intro g hg
  have hm := (hs.2 g).mp (List.mem_toFinset.mp hg)
  exact L.prod_point hz hv hm.1 hh hm.2.1

theorem chosen_digit (hz : Bound L.size z 96 198) (hu : L.marks r U) (hg : g ∈ D.keys) :
    digit (z &&& U.incl) (L.index g) = if r ≤ g then digit z (L.index g) else 0 := by
  rw [digit_and,hu g hg]
  split
  · rw [val_lo,Nat.and_two_pow_sub_one_eq_mod,← width_low,Nat.mod_eq_of_lt (hz _ (L.inside _ hg)).small]
  rw [Nat.and_zero]

theorem chosen (hz : Bound L.size z 96 198) (hv : L.shows z v) (hu : L.marks r U) :
    L.shows (z &&& U.incl) (Matrix.choose r v) := by
  intro g hg
  rw [read,L.chosen_digit hz hu hg,Matrix.choose]
  split
  · exact hv g hg
  exact point_zero




theorem restricted (hz : Bound m z a b) (x : ℕ) : Bound m (z &&& x) a b := by
  intro i hi
  rw [digit_and]
  have h := hz i hi
  refine ⟨Nat.and_le_left.trans_lt h.small,?_,?_⟩
  · rw [and_left]
    exact Nat.and_le_left.trans_lt h.fst
  rw [and_right]
  exact Nat.and_le_left.trans_lt h.snd

theorem step_correct (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (hu : L.matrixNode r U) (hm : L.marks r U) :
    L.shows (L.net z U + (z &&& U.incl)) (D.step r v) := by
  obtain ⟨h₁,h₂⟩ := L.dot_correct hz hv hu
  have ht := (restricted hz U.incl).block (by decide) (by decide)
  intro g hg
  rw [(h₁.add ht (by decide)).2 _ (L.inside _ hg),h₂ g hg,L.chosen hz hv hm _ hg,
    Table.step,Pi.add_apply,add_comm]

end Layout
end Balance.Packet
end
end

/- LayoutFlags -/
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

open Balance.Matrix
variable {α : Type} [SemilatticeSup α] {D : Table α} {U : Unit}
  {g h r t : α} {v : Vec α} {l : List Tree}

namespace Layout
variable (L : Layout D)

set_option maxRecDepth 8192 in
theorem flag (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (h : D.bad v g) :
    (digit (bad (padded L.size l) z) (L.index g)).testBit 442 = true :=
  bit_flag hz (L.inside _ h.1) (by rw [hv _ h.1];exact h.2)

theorem flag_zero (hz : Bound L.size z 96 198) (hv : L.shows z v) (h : D.bad v g)
    (e : bad (padded L.size l) z = 0) : False := by
  have hh := L.flag (l := l) hz hv h
  rw [e,digit_zero] at hh
  simp at hh

set_option maxRecDepth 8192 in
theorem flag_top (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (e : Nat.shiftRight (bad (padded L.size l) z) (pads L.size).high = 0) :
    0 ≤ score (v D.top) := by
  by_contra! hn
  have he := L.flag (l := l) hz hv ⟨D.at_top,hn⟩
  rw [digit,val_chunk,L.high] at he
  change Nat.shiftRight (bad (padded L.size l) z) (spot (L.size - 1)) = 0 at e
  rw [e,Nat.zero_mod] at he
  simp at he

theorem flag_incl (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (hn : D.needed v r) (hu : L.marks r U) :
    Nat.beq (Nat.land (bad (padded L.size l) z) U.incl) 0 = false := by
  obtain ⟨g,hg,hl⟩ := hn.1
  apply shares_bit (L.flag hz hv hg)
  rw [hu g hg.1,ite_eq_left hl,val_lo,Nat.testBit_two_pow_sub_one]
  decide

theorem skip_clear {s : List ℕ} (ha : ∀ a ∈ s, Nat.beq (Nat.land b a) 0 = false) :
    skip b s = false := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [skip,ha a List.mem_cons_self,ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
    rfl

theorem flag_sections (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (hn : D.needed v r) (hu : L.sections r U) :
    skip (bad (padded L.size l) z) U.strip = false := by
  apply skip_clear
  intro a ha
  obtain ⟨g,hg,hl,he⟩ := hu a ha
  obtain ⟨w,hw,hr,hg'⟩ := hn.2 g hg hl
  apply shares_bit (L.flag hz hv hw)
  rw [he w hw.1 hr hg',val_lo,Nat.testBit_two_pow_sub_one]
  decide

theorem slack_eq (hz : Bound L.size z 96 198) (hv : L.shows z v)
    (e : Nat.shiftRight (bad (padded L.size l) z) (pads L.size).high = 0) :
    (slack z (pads L.size).high : ℝ) = score (v D.top) := by
  have h := L.flag_top hz hv e
  rw [← L.top_value hv,score,atSpot,val_shift] at h ⊢
  dsimp only at h ⊢
  have he := sub_nonneg.mp h
  have hl : offset * getU z (pads L.size).high ≤ getV z (pads L.size).high := by exact_mod_cast he
  change ((getV z (pads L.size).high - (getU z (pads L.size).high <<< 96) : ℕ) : ℝ) = _
  rw [Nat.shiftLeft_eq,mul_comm,← show offset = 2^96 from rfl,Nat.cast_sub hl,Nat.cast_mul]

end Layout

end Balance.Packet
end
end

/- MatrixQuad -/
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

open Finset
open scoped Classical
noncomputable section
namespace Balance.Matrix
variable {α : Type} [SemilatticeSup α]

def quadratic (s a b : ℝ) (t : ℕ) := s + t*a + t*(t-1:ℝ)/2*b

theorem quad_min {b d k : ℕ} (s : ℝ) (hl : d ≤ b*k) (hr : b*k ≤ d+b) (t : ℕ) :
    quadratic s (-(d:ℝ)) b k ≤ quadratic s (-(d:ℝ)) b t := by
  have he : (d:ℝ) ≤ b*(k:ℝ) := by exact_mod_cast hl
  have hf : (b:ℝ)*k ≤ d+(b:ℝ) := by exact_mod_cast hr
  unfold quadratic
  rcases lt_trichotomy t k with h|h|h
  · have ht : (t:ℝ)+1 ≤ k := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) b)
    have hn : 0 ≤ (d:ℝ) - b*(t+k-1:ℝ)/2 := by linarith only [hf,hh]
    linarith only [mul_nonneg (sub_nonneg.mpr (by linarith only [ht] : (t:ℝ) ≤ k)) hn]
  · rw [h]
  · have ht : (k:ℝ)+1 ≤ t := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) b)
    have hn : 0 ≤ b*(t+k-1:ℝ)/2-d := by linarith only [he,hh]
    linarith only [mul_nonneg (sub_nonneg.mpr (by linarith only [ht] : (k:ℝ) ≤ t)) hn]

theorem nat_half (k : ℕ) : (↑(k*(k-1)/2 : ℕ) : ℝ) ≤ k*(k-1:ℝ)/2 := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · norm_num
  have hh : (↑(k*(k-1)/2 : ℕ) : ℝ)*2 ≤ ↑(k*(k-1):ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (k*(k-1)) 2
  rw [Nat.cast_mul,Nat.cast_sub h,Nat.cast_one] at hh
  linarith only [hh]

theorem positive_quad (c s a b : ℝ) (hc : c ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : ℕ) : c ≤ quadratic s a b t := by
  rcases Nat.eq_zero_or_pos t with rfl|h
  · simpa [quadratic]
  have he : (1:ℝ) ≤ t := by exact_mod_cast h
  exact hc.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg t) ha)) (mul_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr he)) (by norm_num)) hb))

theorem check_quad {d s b c : ℕ} (hb : 1 ≤ b)
    (h : let k := (d+b-1)/b
         d*k+c ≤ s+k*(k-1)/2*b) (t : ℕ) : (c:ℝ) ≤ quadratic s (-(d:ℝ)) b t := by
  let k := (d+b-1)/b
  have hl := Nat.lt_mul_div_succ (d+b-1) hb
  rw [Nat.mul_add,Nat.mul_one] at hl
  have hr := Nat.mul_div_le (d+b-1) b
  change d*k+c ≤ s+k*(k-1)/2*b at h
  have hc : (d:ℝ)*k + c ≤ s + ↑(k*(k-1)/2:ℕ)*(b:ℝ) := by exact_mod_cast h
  apply le_trans _ (quad_min (b := b) (k := k) s (by unfold k;omega) (by unfold k;omega) t)
  unfold quadratic
  linarith only [hc,mul_le_mul_of_nonneg_right (nat_half k) (Nat.cast_nonneg (α := ℝ) b)]

end Balance.Matrix
end
end

/- LayoutQuad -/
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

open Balance.Matrix
variable {α : Type} [SemilatticeSup α] {D : Table α} {U : Unit}
  {g h r t : α} {v : Vec α} {l : List Tree}

namespace Layout
variable (L : Layout D)

def validCurve (s c a b p q : ℕ) : Bool :=
  let d := offset*a - (b+p*a)
  let e := q*a
  let j := (d+e-1)/e
  Nat.beq d 0 || (Nat.ble 1 e && Nat.ble (d*j+c) (s+j*(j-1)/2*e))

theorem valid_curve {s p q : ℕ} (hc : c ≤ s) (h : validCurve s c a b p q = true) (k : ℕ) :
    (c:ℝ) ≤ quadratic s ((b:ℝ) - offset*(a:ℝ) + p*(a:ℝ)) (q*(a:ℝ)) k := by
  simp only [validCurve,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  by_cases he : offset*a ≤ b+p*a
  · apply positive_quad
    · exact_mod_cast hc
    · have ht : (offset:ℝ)*a ≤ b+p*(a:ℝ) := by exact_mod_cast he
      linarith only [ht]
    positivity
  have hb := h.resolve_left (mt Nat.sub_eq_zero_iff_le.mp he)
  have hh := check_quad (d := offset*a-(b+p*a)) hb.1 hb.2 k
  rw [Nat.cast_sub (le_of_not_ge he),Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hh
  convert hh using 2
  ring

theorem quad_test (u : Unit) (m z c : ℕ) (l : List Tree) :
    quad (padded m l) z c u =
    validCurve (slack z (pads m).high) c (getU z u.j) (getV z u.j) u.p u.q := by
  have he : Nat.shiftLeft (getU z u.j) 96 = offset * getU z u.j := by
    change getU z u.j <<< 96 = _
    rw [Nat.shiftLeft_eq,mul_comm]
    rfl
  unfold quad
  dsimp only
  rw [he]
  rfl

theorem last_ok (hp : L.lastNode r U) (hv : L.shows z v)
    (he : (slack z (pads L.size).high : ℝ) = score (v D.top))
    (hc : c ≤ slack z (pads L.size).high)
    (hq : quad (padded L.size l) z c U = true) :
    D.covers (D.step r v) c := by
  obtain ⟨hl,hj,hp,hb⟩ := hp
  rw [quad_test,hj] at hq
  apply D.by_curve hl
  intro k
  have ht := valid_curve hc hq k
  rw [he,hp,hb] at ht
  rw [Table.curve,← L.value hv hl.1]
  change (c:ℝ) ≤ quadratic (score (v D.top))
    ((getV z (spot (L.index r)):ℝ)-shift*getU z (spot (L.index r))+
      (D.entry r D.top).2*getU z (spot (L.index r)))
    ((D.entry r r).2*getU z (spot (L.index r))) k
  rw [val_shift]
  exact ht

end Layout

end Balance.Packet
end
end

/- LayoutRun -/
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

open Balance.Matrix
variable {α : Type} [SemilatticeSup α] {D : Table α} {U : Unit}
  {g h r t : α} {v : Vec α} {l : List Tree}

def play (ctx : Context) (d z c : ℕ) : Tree → ℕ → ℕ :=
  fun (.mk u s) bits =>
  bif u.rows.isEmpty then bif quad ctx z c u then bits else 0
  else
    let y := Nat.land (dot z u.rows) ctx.mask
    let f := Nat.land bits 1
    run ctx d (s ++ [.mk u s]) (Nat.add y (Nat.mul (Nat.land z u.incl) f))
      (Nat.mul c f) (Nat.shiftRight bits 1)

def Filtered (b : ℕ) (u : Unit) := Nat.beq (Nat.land b u.incl) 0 || skip b u.strip

variable {w : ℕ} {ctx : Context}

set_option maxRecDepth 8192 in
theorem run_head (e : run ctx (d+1) l z c w ≠ 0) :
    holds z ctx.valid = true ∧ Nat.shiftRight (bad ctx z) ctx.high = 0 ∧
    c ≤ slack z ctx.high ∧
    (bad ctx z = 0 ∨ every (bad ctx z) (play ctx d z c) l w ≠ 0) := by
  rw [run] at e
  dsimp only at e
  rw [Bool.cond_eq_ite] at e
  split at e
  · exact (e rfl).elim
  rename_i hn
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,
    Bool.not_eq_false',Nat.beq_eq,Nat.ble_eq] at hn
  refine ⟨val_holds.mpr hn.1.1,hn.1.2,hn.2,?_⟩
  rw [Bool.cond_eq_ite] at e
  split at e
  · exact .inl (Nat.beq_eq.mp ‹_›)
  exact .inr e

theorem every_zero {f : Tree → ℕ → ℕ} (h : ∀ t, f t 0 = 0) (b : ℕ) (s : List Tree) :
    every b f s 0 = 0 := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨u,v⟩ := t
    rw [every,h,ih]
    simp

theorem play_zero (ctx : Context) (d z c : ℕ) (t : Tree)
    (h : ∀ l z c, run ctx d l z c 0 = 0) :
    play ctx d z c t 0 = 0 := by
  obtain ⟨u,s⟩ := t
  unfold play
  dsimp only
  change (bif u.rows.isEmpty then bif quad ctx z c u then 0 else 0
    else run ctx d _ _ _ 0) = 0
  rw [h]
  simp

theorem run_zero (ctx : Context) (d : ℕ) (l : List Tree) (z c : ℕ) :
    run ctx d l z c 0 = 0 := by
  induction d generalizing l z c with
  | zero => rfl
  | succ d ih =>
    by_contra e
    rw [run] at e
    dsimp only at e
    rw [Bool.cond_eq_ite] at e
    split at e
    · exact e rfl
    rw [Bool.cond_eq_ite] at e
    split at e
    · exact e rfl
    exact e (every_zero (fun t => play_zero ctx d z c t ih) _ _)

theorem every_one {f : Tree → ℕ → ℕ} (h : ∀ t, f t 0 = 0)
    (e : every b f l w ≠ 0) {s : List Tree}
    (hm : Tree.mk U s ∈ l) (he : Filtered b U = false) :
    ∃ bits, f (.mk U s) bits ≠ 0 := by
  induction l generalizing w with
  | nil => simp at hm
  | cons t ts ih =>
    obtain ⟨u,l⟩ := t
    rw [every,Bool.cond_eq_ite] at e
    rcases List.mem_cons.mp hm with h'|h'
    · cases h'
      unfold Filtered at he
      rw [he,ite_eq_right Bool.false_ne_true] at e
      refine ⟨w,fun he' => e ?_⟩
      rw [he',every_zero h]
    split at e <;> exact ih e h'

end Balance.Packet
end
end

/- RecipeBet -/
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

namespace Recipe
variable {R : Recipe}

def extraFee (R : Recipe) := bif dis R.key R.u.last then place R.p R.pen else 0
def stop (R : Recipe) : ℝ := if dis R.key R.u.last then R.pen else 0

theorem Good.extra_pay (h : R.Good m) : SumFits m R.extraFee 1 := by
  rw [extraFee,Bool.cond_eq_ite]
  split
  · exact pay_one _ _ (bits_lo h.basic.pen_lt (by decide))
  exact pay_zero _ _

theorem Good.extra_eq (h : R.Good m) (i : ℕ) :
    (digit R.extraFee i:ℝ) = if R.num = i then R.stop else 0 := by
  rw [extraFee,Bool.cond_eq_ite,stop]
  by_cases he : dis R.key R.u.last = true
  · rw [ite_eq_left he,ite_eq_left he,p,digit_place (h.basic.pen_lt.trans_le (lt_radix (by decide)))]
    split <;> simp
  rw [ite_eq_right he,ite_eq_right he,ite_self,digit_zero,Nat.cast_zero]

theorem Good.read_bet (h : R.Good m)
    (hg : ∀ x ∈ R.es, Bound m x.g 30 138)
    (hb : ∀ x ∈ R.es, ∀ i < m, digit x.b i < 2^110)
    (he : R.sc.late ≠ []) (hi : i < m) :
    (digit R.bet i:ℝ) = (R.es.map (R.loss i)).sum + if R.num = i then R.stop else 0 := by
  have hn := h.len
  have hp := h.lost_info hg hb
  have hs : R.bet = lost R.u R.key R.pen R.es + R.extraFee := by
    rw [bet,Bool.cond_eq_ite,ite_eq_right (mt List.isEmpty_iff.mp he)]
    rfl
  rw [hs,(hp.1.add h.extra_pay (by omega)).2 i hi,Nat.cast_add,hp.2 i hi,h.extra_eq]

theorem empty_bet (he : R.sc.late = []) : R.bet = 0 := by rw [bet,he];rfl

theorem Good.first (h : R.Good m) {l : List Tree}
    (hs : coef R.bet ≤ R.g)
    (he : run (padded m l) d l (R.g - coef R.bet) 1 z ≠ 0)
    (hi : i < m) :
    read (R.g - coef R.bet) i = read R.g i - (0,(digit R.bet i:ℝ)) := by
  cases d with
  | zero => exact (he rfl).elim
  | succ d =>
    have hv := mask_valid (m := m) (z := R.g - coef R.bet) (run_head he).1
    have hb : ∀ j < m, digit R.bet j < 2^235 :=
      fun j hj => bits_lo (h.basic.b_bound j hj) (by decide)
    rw [(hv.block (by decide) (by decide)).sub (block_coef hb) (by decide) hs hi,read_coef hb hi]

end Recipe

end Balance.Packet
end
end
