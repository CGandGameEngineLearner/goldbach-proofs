import Conjectures.TriangleLogSaving.Br01.Z41MomentCost
import Conjectures.TriangleLogSaving.Br01.Z11Unity

section PartTrueMean
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j l T : ℝ} {a i e : ℤ}

def Spec.alignMean (S : Spec K) (j T l : ℝ) (x : X K) :=
    let k := j+halfStep l
    S.mean j (piece j T l) x + S.mean k (piece k T l) x

lemma Bench.align (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j a) (hk : Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (e+40)) := by
  have ha := h.half h' ht hl hb hj hk hr he hi he'
  have hx := (h.mean_error (weigh_piece j ht hl) hu hj).short
  have hy := (h'.mean_error (weigh_piece _ ht hl) hu hk).short
  have hw := hx.add hy
  simp only [sub_add_sub_comm] at hw
  exact (ha.via_diff hw).weak
    (b.add_le le_rfl (b.add (k := -390000000) (by decide) (by decide)) (by omega) (by omega))

lemma Bench.align_good (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j 525000) (hk : Level S b (j+halfStep l) 525000) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (-1799960)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := h.align h' ht hl hb hu hj hk (bias_move_good h.armed.toReady he hj)
    (e := -1800000) (by decide) (by decide) (by decide)
  exact he₁.weak (b.le (by decide))

lemma Bench.align_rest (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j 1300000) (hk : Level S b (j+halfStep l) 1300000) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (-989960)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := h.align h' ht hl hb hu hj hk (bias_move_all h.armed.toReady he)
    (e := -990000) (by decide) (by decide) (by decide)
  exact he₁.weak (b.le (by decide))

lemma Bench.align_size (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) :
    Mom (law K) 2 (S.alignMean j T l) (b.w 4) :=
  ((h.mean (weigh_piece j ht hl)).short.add
    (h'.mean (weigh_piece _ ht hl)).short).weak (b.add le_rfl le_rfl)
end Osc
end
end PartTrueMean

section PartHall
noncomputable section
namespace Osc
open Finset
variable {K : ℕ}

def indices (T : ℝ) := cells (T+2)
def distAt (j k : ℤ) := |(k:ℝ)-j|

structure Hall (S : Spec K) (b : Base) (T l : ℝ) : Prop where
  armed : Armed S b
  fund : Fund b
  low : b.w 2300000 ≤ T
  high : T ≤ 16*Real.log K
  freq : 2 ≤ l
  cap : l ≤ b.w 3000000
  atCell : ∀ j ∈ indices T, ∀ t : ℝ, |t| ≤ 2 → Bench S b (j+t)

variable {S : Spec K} {b : Base} {T l t : ℝ} {j k a : ℤ} {s : Finset ℤ}

lemma indices_bound (hj : j ∈ indices T) : |(j:ℝ)| ≤ T+4 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hx : -(⌈T+2⌉:ℝ)-1 ≤ j := by exact_mod_cast h₁
  have hy : (j:ℝ) ≤ (⌈T+2⌉:ℝ)+1 := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one (T+2)]

lemma index_zero (hT : 1 ≤ T) : (0:ℤ) ∈ indices T := by
  have hc : 0 ≤ ⌈T+2⌉ := Int.ceil_nonneg (by linarith)
  rw [indices,cells,mem_Icc];omega

namespace Hall
lemma large (h : Hall S b T l) : 1 ≤ T := (b.ge (by decide)).trans h.low

lemma bench (h : Hall S b T l) (hj : j ∈ indices T) : Bench S b j := by
  simpa only [add_zero] using h.atCell j hj 0 (by norm_num)

lemma step (h : Hall S b T l) (hj : j ∈ indices T) : Bench S b (j + halfStep l) :=
  h.atCell j hj _ (half_le h.freq)

lemma size (h : Hall S b T l) (hj : j ∈ indices T) : |(j:ℝ)| ≤ 20*Real.log K := by
  linarith [indices_bound hj,h.high,(h.bench hj).cell.log]

lemma diff (h : Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T) :
    distAt j k ≤ 40*Real.log K :=
  (abs_sub _ _).trans (by linarith [h.size hj,h.size hk])

lemma count (h : Hall S b T l) : ((indices T).card:ℝ) ≤ b.w 2400002 := by
  have hh := S.g.logpos
  have hc := card_diam (s := indices T) (M := 40*Real.log K) (by positivity)
    (fun _ hi _ hj => h.diff hj hi)
  have hw := b.mul_le (h.fund.num (show (40:ℝ) ≤ 10^80 by norm_num)) h.armed.log.le hh.le
    (k := 2400001) le_rfl
  exact hc.trans (b.add_le hw b.w0.ge le_rfl (by decide))

lemma few (h : Hall S b T l) (hs : s ⊆ indices T) (ha : a ≤ 1300000) (t : ℝ)
    (he : ∀ j ∈ s, S.amp (j+t) ≤ b.w (-a)) :
    (s.card:ℝ) ≤ b.w (2400002-a) := by
  have heq (j : ℤ) : Osc.cap (Real.log K) (S.arg t) S.u j = S.amp (j+t) := by
    unfold Osc.cap Spec.amp Spec.C Spec.arg shiftArg
    rw [add_div,add_mul]
    congr 2
    ring
  have hc := cap_count S.g.logpos (b.nn (-a)) (s := s) (d := S.arg t) (u := S.u)
    (fun _ hj => h.size (hs hj)) (fun j hj => (heq j).trans_le (he j hj))
  rw [h.armed.log,mul_assoc 1280,b.prod] at hc
  have h₁ := b.ge (show 0 ≤ -a+2400000 by omega)
  apply hc.trans
  apply le_trans (b := 51244003 * b.w (-a+2400000))
  · linarith only [h₁]
  exact b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (by omega)
end Hall
end Osc
end
end PartHall

section PartTiers
noncomputable section
namespace Osc
open Finset
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ} {j a c : ℤ}

def tiers : Finset ℤ := {525000,900000,1300000}
def tierSize (a : ℤ) : ℤ := if a = 525000 then 2400002 else
  if a = 900000 then 1875002 else 1500002
def tierSave (a : ℤ) : ℤ := if a = 525000 then 650000 else 0
def stopAt (c : ℤ) := 2399997-c

def Spec.keep (S : Spec K) (b : Base) (T : ℝ) :=
  (indices T).filter fun j : ℤ => b.w (-1300000) ≤ S.amp j
def Spec.tier (S : Spec K) (b : Base) (j : ℤ) : ℤ :=
  if b.w (-525000) ≤ S.amp j then 525000 else if b.w (-900000) ≤ S.amp j then 900000 else 1300000
def Spec.batch (S : Spec K) (b : Base) (T : ℝ) (a : ℤ) :=
  (S.keep b T).filter (fun j => S.tier b j = a)

lemma tiers_iff : a ∈ tiers ↔ a = 525000 ∨ a = 900000 ∨ a = 1300000 := by simp [tiers]
lemma tier_pos (ha : a ∈ tiers) : 0 ≤ a ∧ a ≤ 1300000 := by rw [tiers_iff] at ha;omega
lemma tier_save (a : ℤ) : tierSave a = 0 ∨ a = 525000 ∧ tierSave a = 650000 := by
  unfold tierSave;split <;> simp_all

lemma tier_member (S : Spec K) (b : Base) (j : ℤ) : S.tier b j ∈ tiers := by
  rw [tiers_iff];unfold Spec.tier;split_ifs <;> simp

lemma keep_mem (hj : j ∈ S.keep b T) : j ∈ indices T := (mem_filter.mp hj).1
lemma keep_level (hj : j ∈ S.keep b T) : Level S b j 1300000 :=
  ⟨by decide,le_rfl,(mem_filter.mp hj).2⟩

lemma batch_mem (hj : j ∈ S.batch b T a) : j ∈ indices T := keep_mem (mem_filter.mp hj).1

lemma batch_level (hj : j ∈ S.batch b T a) : Level S b j a := by
  obtain ⟨hj0,he⟩ := mem_filter.mp hj
  subst a
  unfold Spec.tier
  split_ifs with h h'
  · exact ⟨by decide,by decide,h⟩
  · exact ⟨by decide,by decide,h'⟩
  exact keep_level hj0

lemma Hall.batch (h : Hall S b T l) (ha : a ∈ tiers) :
    ((S.batch b T a).card:ℝ) ≤ b.w (tierSize a) := by
  have hs : S.batch b T a ⊆ indices T := fun _ hj => batch_mem hj
  rcases tiers_iff.mp ha with rfl|rfl|rfl
  · exact (Nat.cast_le.mpr (card_le_card hs)).trans h.count
  · change _ ≤ b.w 1875002
    apply (h.few hs (a := 525000) (by decide) 0 ?_).trans (b.le (by decide))
    intro j hj
    have he := (mem_filter.mp hj).2
    rw [add_zero];unfold Spec.tier at he
    split_ifs at he with h₁ h₂ <;> first | exact le_of_not_ge h₁ | omega
  change _ ≤ b.w 1500002
  apply (h.few hs (a := 900000) (by decide) 0 ?_).trans (b.le (by decide))
  intro j hj
  have he := (mem_filter.mp hj).2
  rw [add_zero];unfold Spec.tier at he
  split_ifs at he with h₁ h₂ <;> first | exact le_of_not_ge h₂ | omega

lemma batch_sum (S : Spec K) (b : Base) (T : ℝ) (f : ℤ → ℝ) :
    ∑ a ∈ tiers, ∑ j ∈ S.batch b T a, f j = ∑ j ∈ S.keep b T, f j :=
  sum_fiberwise_of_maps_to (fun j _ => tier_member S b j) f

lemma tier_bound (ha : a ∈ tiers) (hc : c ∈ tiers) (hac : a ≤ c)
    {m : ℤ} (hm : 1000 ≤ m) (he : m ≤ stopAt c) :
    tierSize a + (if m = stopAt c then tierSize c else m+2) +
      (410-m-min m (tierSave a)) ≤ 2399450 := by
  rw [tiers_iff] at ha hc
  unfold stopAt at *
  unfold tierSize tierSave
  split_ifs <;> omega
end Osc
end
end PartTiers

section PartSumCost
noncomputable section
namespace Osc
open Finset MeasureTheory
variable {A : Type} {b : Base} {s : Finset A} {i j k a c : ℤ} {F : A → ℝ}

lemma Base.sum_bound (b : Base) (hc : (s.card:ℝ) ≤ b.w i)
    (hf : ∀ x ∈ s, F x ≤ b.w j) (h : i+j ≤ k) : ∑ x ∈ s, F x ≤ b.w k := by
  apply (sum_le_card_nsmul _ _ _ hf).trans
  rw [nsmul_eq_mul]
  exact b.mul_le hc le_rfl (b.nn _) h

lemma Base.sum_piece (b : Base) (hc : (s.card:ℝ) ≤ b.w i)
    (hf : ∀ x ∈ s, F x ≤ b.w j) : ∑ x ∈ s, F x ≤ b.w (i+j) :=
  b.sum_bound hc hf le_rfl

lemma Base.sum_norm {E : Type} [NormedAddCommGroup E] (b : Base) {f : A → E}
    (hc : (s.card:ℝ) ≤ b.w i) (hf : ∀ x ∈ s, ‖f x‖ ≤ b.w j) (h : i+j ≤ k) :
    ‖∑ x ∈ s, f x‖ ≤ b.w k :=
  (norm_sum_le ..).trans (b.sum_bound hc hf h)

lemma Base.rows {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (b : Base) {f : A → X → ℂ} (hn : 1 ≤ n) (hc : (s.card:ℝ) ≤ b.w i)
    (hf : ∀ x ∈ s, Mom μ n (f x) (b.w j)) (h : i+j ≤ k) :
    Mom μ n (fun y => ∑ x ∈ s, f x y) (b.w k) := by
  apply (Mom.sum s f (fun _ => b.w j) hn hf).weak
  exact b.sum_bound hc (fun _ _ => le_rfl) h

lemma dist_flip (i j : ℤ) : distAt i j = distAt j i := abs_sub_comm _ _

lemma Rich.around (h : Rich b) {S : Finset ℤ} (hi : 0 ≤ i)
    (ha : ∀ j ∈ S, distAt a j ≤ b.w i) : (S.card:ℝ) ≤ b.w (i+1) := by
  have hx : 0 ≤ 2*b.w i := mul_nonneg zero_le_two (b.nn _)
  apply (card_diam hx ?_).trans
  · apply le_trans (b := 3*b.w i)
    · linarith [b.ge hi]
    exact b.mul_le (h.num (by norm_num)) le_rfl (b.nn _) (by omega)
  intro j hj k hk
  rw [← sub_sub_sub_cancel_right (j:ℝ) k (a:ℝ),two_mul]
  exact (abs_sub _ _).trans (add_le_add (ha _ hj) (ha _ hk))

lemma Rich.handful (h : Rich b) (hi : 0 ≤ i) (s : Finset ℤ) (a : ℤ) :
    ((s.filter (fun j => distAt a j ≤ b.w i)).card:ℝ) ≤ b.w (i+1) :=
  h.around hi (fun j hj => (mem_filter.mp hj).2)
end Osc
end
end PartSumCost
