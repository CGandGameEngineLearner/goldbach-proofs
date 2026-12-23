import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartDisplacement

/- DoorTotals -/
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
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem before_cap (o : Opposed S x y) :
    part (S.erase y) x (down S y) (up S y) (back x (down S y)) ≤ count S * prob S y x := by
  rw [prob,scaled,insertion_sum o.fwd.right]
  exact sum_le_sum fun w hw => local_pre o (mem_orders.mp hw)

theorem after_total (o : Opposed S x y) :
    part S x ∅ (fence S y) (fun _ => 1) = count S * prob S x y := by
  rw [prob,scaled]
  refine sum_congr rfl fun w hw => ?_
  simp only [event,empty_subset,true_and,after_iff o (mem_orders.mp hw),mul_one]

theorem open_total (o : Opposed S x y) :
    part S x (down S y) (fence S y) (fun _ => 1) = count S * (prob S x y - busy S x y) := by
  rw [busy,mul_sub,← after_total o,scaled]
  unfold part
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w hw => ?_
  have he := mem_orders.mp hw
  by_cases h : down S y ⊆ prior x w
  · simp [event,h,hit]
  have hv : w.idxOf x < w.idxOf y := by
    by_contra! hl
    apply h
    intro a ha
    obtain ⟨hs,ha⟩ := mem_filter.mp ha
    exact (he.mem_prior hs x).mpr ((he.respects hs o.fwd.right ha).trans_le hl)
  simp [event,after_iff o he,hit,h,hv]

theorem back_total (o : Opposed S x y) :
    count S * (mean S x - lastIn S (down S y) - 2*area S y x 0) ≤
      part (S.erase y) x (down S y) (up S y) (fun w => back x (down S y) w * along x (up S y) w) := by
  have he : mean S x - lastIn S (down S y) - 2*area S y x 0 =
      av (orders S) (costBack S x y) := by
    unfold costBack back spanNeg mean lastIn area
    rw [av_sub,av_sub,av_smul]
  rw [he,scaled,insertion_sum o.fwd.right]
  exact sum_le_sum fun w hw => local_back o (mem_orders.mp hw)

theorem along_total (o : Opposed S x y) :
    part S x ∅ (fence S y) (along x (up S y)) ≤ count S * (2*area S x y 0) := by
  have he : ∑ w ∈ orders S, costAlong S x y w ≤ 0 := by
    rw [insertion_sum o.fwd.right]
    exact sum_nonpos fun w hw => local_along o (mem_orders.mp hw)
  rw [area,← av_smul,scaled]
  apply sub_nonpos.mp
  rw [part,← sum_sub_distrib]
  exact he

theorem busy_nonneg (S : Finset P) (x y : P) : 0 ≤ busy S x y :=
  av_nonneg fun _ _ => hit_nonneg _

theorem busy_empty (x : P) (h : down S y = ∅) : busy S x y = 0 := by
  simp [busy,h,hit,av]

theorem busy_nested (o : Opposed S x y) (h : down S y ⊆ down S x) :
    busy S x y = 0 := by
  rw [busy,← av_const (orders_nonempty S) 0]
  apply av_congr
  intro w hw
  exact hit_no (not_not.mpr (Subset.trans h ((mem_orders.mp hw).before x o.fwd.left).forces))

end Balance.Door
end
end

/- DoorArea -/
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
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem tail_cap (o : Opposed S x y) (h : j ≤ (inner S x y).card) :
    tail S y x j ≤ prob S y x - j * mass S x y 1 := by
  induction j with
  | zero => simp [tail_zero]
  | succ j ih =>
    have he := Nat.le_of_succ_le h
    rw [Nat.cast_succ]
    linarith only [tail_add S y x j,inner_mass o he,ih he]

theorem area_cap (o : Opposed S x y) (h : j ≤ (inner S x y).card) :
    area S y x 0 ≤ area S y x j + j * prob S y x - j*(j-1:ℝ)*mass S x y 1/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := Nat.le_of_succ_le h
    rw [Nat.cast_succ]
    linarith only [area_add S y x j,tail_cap o he,ih he]

theorem inner_cap (o : Opposed S x y) (h : j ≤ (inner S x y).card) :
    (j+1:ℝ)*mass S x y 1 ≤ prob S y x := by
  linarith only [tail_cap o h,inner_mass o h,tail_add S y x j,tail_nonneg S y x (j+1)]

theorem negative_area (o : Opposed S x y) (h : j ≤ (inner S x y).card) :
    mass S x y 1 * (area S y x 0 + j*prob S y x/2) ≤ prob S y x ^ 2 := by
  have ht := tail_cap o h
  have hz := area_cap o h
  have hp := inner_cap o h
  have hs := pow_le_pow_left₀ (tail_nonneg ..) ht 2
  have he := mul_le_mul_of_nonneg_right (inner_mass o h) (area_nonneg S y x j)
  have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg j) o.contact.le)
  linarith only [hs,he,hh,o.rev.area_bound j,mul_le_mul_of_nonneg_left hz o.contact.le]

end Balance.Door
end
end

/- DoorIneq -/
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
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem many (o : Opposed S x y) (h : busy S x y ≤ 1/4) :
    0 < prob S x y - busy S x y := by
  linarith only [h,o.small,o.complement]

theorem back_result (o : Opposed S x y) (h : busy S x y ≤ 1/4) :
    mass S x y 1 * (mean S x - lastIn S (down S y) - 2*area S y x 0) ≤
    (prob S x y - busy S x y)*prob S y x := by
  have he := first_law _ (down S y) (x_in o) (avoids o)
  rw [touch o,← moment₁ o,open_total o] at he
  have ha := mul_pos (count_pos S) o.contact
  have hb := mul_pos (count_pos S) (many o h)
  apply le_of_mul_le_mul_left _ (mul_pos (count_pos S) (count_pos S))
  linarith only [he,mul_le_mul_of_nonneg_right (back_total o) ha.le,
    mul_le_mul_of_nonneg_left (before_cap o) hb.le]

theorem along_result (o : Opposed S x y) (h : busy S x y ≤ 1/4) :
    prob S x y * (prob S x y - busy S x y + mass S x y 1) ≤
    mass S x y 1 * (2*area S x y 0) := by
  have he := second_law _ (down S y) o.fwd.left (avoids o)
    (show up S y ⊆ fence S y from subset_insert ..)
  rw [open_total o,after_total o] at he
  have ht := moment_cap o
  dsimp only at ht
  rw [open_total o] at ht
  have ha := mul_pos (count_pos S) o.contact
  have hb := mul_pos (count_pos S) (many o h)
  have hg := mul_pos (count_pos S)
    (show 0 < prob S x y by linarith only [o.complement,o.small])
  have hr := he.trans (mul_le_mul_of_nonneg_right (along_total o) hb.le)
  apply le_of_mul_le_mul_left _ (mul_pos hb (mul_pos (count_pos S) (count_pos S)))
  linarith only [mul_le_mul_of_nonneg_left hr ha.le,mul_le_mul_of_nonneg_right ht hg.le]

theorem back_marginal (o : Opposed S x y) (h : busy S x y ≤ 1/4) (hj : j ≤ (inner S x y).card) :
    mass S x y 1 * (mean S x - lastIn S (down S y) + j*prob S y x) ≤
      prob S y x * (1 - busy S x y + prob S y x) := by
  have he := back_result o h
  rw [show prob S x y = 1 - prob S y x by linarith only [o.complement]] at he
  linarith only [he,negative_area o hj]

theorem along_marginal (o : Opposed S x y) (h : busy S x y ≤ 1/4) (hj : j ≤ (inner S x y).card) :
    (1 - prob S y x) * (1 - prob S y x - busy S x y + mass S x y 1)/2 -
      (prob S y x)^2 + (j:ℝ)*mass S x y 1*prob S y x/2 ≤ mass S x y 1 * delta S x y := by
  have he := along_result o h
  rw [show prob S x y = 1 - prob S y x by linarith only [o.complement]] at he
  rw [← area_zero]
  linarith only [he,negative_area o hj]

end Balance.Door
end
end

/- DoorEliminate -/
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
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem remove_contact {H p a B d r : ℝ}
    (hb : a*(H+r*p) ≤ p*(1-B+p))
    (hl : (1-p)*(1-p-B+a)/2-p^2+r*a*p/2 ≤ a*d)
    (ha : 0 < a) (hs : p < 1/3) (hc : (r+1)*a ≤ p) (h : B ≤ 1/4) :
    (1-3*B)*(H+r/3) + (4-3*B)*(1/3+r/6) ≤ (4-3*B)*d := by
  have he := sub_pos.mpr hs
  have hj : r*a ≤ p := by linarith only [ha,hc]
  have h₁ : a*(H+r/3) ≤ (4-3*B)/9 := by
    linarith only [hb,he,mul_le_mul_of_nonneg_right hj he.le,mul_le_mul_of_nonneg_right h he.le]
  have h₂ : (1-3*B)/9+a*(1/3+r/6) ≤ a*d := by
    linarith only [hl,he,mul_le_mul_of_nonneg_right hj he.le,mul_le_mul_of_nonneg_right h he.le,
      mul_pos ha he]
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith only [h] : 0 ≤ 1-3*B),
    mul_le_mul_of_nonneg_left h₂ (by linarith only [h] : 0 ≤ 4-3*B)]

theorem door_gap (o : Opposed S x y) (h : busy S x y ≤ 1/4) (hj : j ≤ (inner S x y).card) :
    (1-3*busy S x y) * (mean S x - lastIn S (down S y) + j/3) +
    (4-3*busy S x y) * (1/3+j/6) ≤ (4-3*busy S x y)*delta S x y :=
  remove_contact (back_marginal o h hj) (along_marginal o h hj)
    o.contact o.small (inner_cap o hj) h

theorem nested (o : Opposed S x y) (h : down S y ⊆ down S x) :
    1/3 + (mean S x - lastIn S (down S y) + (inner S x y).card)/4 ≤ delta S x y := by
  have ha := busy_nested o h
  have he := door_gap o (by rw [ha];norm_num) (Nat.le_refl _)
  rw [ha] at he
  linarith only [he]

theorem earlier (o : Opposed S x y) (h : busy S x y ≤ 1/4) :
    (1-3*busy S x y) * (mean S x - lastIn S (down S y)) +
    (4-3*busy S x y) / 3 ≤ (4-3*busy S x y)*delta S x y := by
  have he := door_gap o h (Nat.zero_le _)
  rw [Nat.cast_zero] at he
  linarith only [he]

end Balance.Door
end
end

/- LaterPlane -/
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
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S C A : Finset P} {i j k : ℕ} {x y : P}

theorem lastIn_ge (hc : C ⊆ S) : (C.card:ℝ) ≤ lastIn S C := by
  apply le_av (orders_nonempty S)
  intro w hw
  have he := mem_orders.mp hw
  have hm : C ⊆ initial (finish C w) w :=
    fun _ ha => (he.mem_prefix (hc ha) _).mpr (he.finished hc ha)
  exact_mod_cast (card_le_card hm).trans_eq
    (he.prefix_card ((finish_le C w).trans_eq he.len))

theorem mean_wait_ceiling (hx : x ∈ S) : mean S x + wait S x ≤ S.card + 1 := by
  rw [wait_alt hx,add_sub_cancel]
  apply av_le (orders_nonempty _)
  intro w hw
  have he := entry_le (up S x) w
  rw [(mem_orders.mp hw).len] at he
  exact_mod_cast he

namespace Later

def slope : ℝ := 4000/5469
def offset : ℝ := 20316/9115
def factor : ℝ := 1.0938
def base : ℝ := 2+1.688-0.453-factor/3
def rate (d : ℕ) : ℝ := 5*(d+3:ℝ)/6

def missing (S C I : Finset P) :=
  av (orders S) fun w => hit (entry (S \ I) w ≤ finish C w)

theorem busy_le (hc : down S y ⊆ C) (hs : C ⊆ S) (hx : x ∈ S \ A) :
    Door.busy S x y ≤ missing S C A := by
  apply av_mono
  intro w hw
  have he := mem_orders.mp hw
  apply hit_mono
  intro hn
  by_contra! h
  apply hn
  intro z hz
  exact (he.mem_prior (hs (hc hz)) _).mpr (by
    have ht := he.finished hs (hc hz)
    have hb := he.earliest (mem_sdiff.mp hx).1 hx
    omega)

end Later

namespace Line
open Later
variable (L : Line S)

theorem ceiling (hi : i < S.card) :
    0.453 + 0.0938*L.w i + L.h i ≤ (i:ℝ) + 2 + 1.688 := by
  rcases lt_or_ge (i+1) S.card with h|h
  · have he := (L.pair (Nat.lt_succ_self i) h).b1_0
    have hh := L.high h
    rw [Nat.cast_succ] at hh
    linarith only [he,hh,le_max_left (L.w i) (L.w (i+1))]
  · have hc : S.card = i+1 := by omega
    have he : L.h i + L.w i ≤ S.card + 1 := mean_wait_ceiling (L.mem hi)
    rw [hc,Nat.cast_succ] at he
    linarith only [he,L.one hi]

theorem plane (hi : i+1 < S.card) (ho : Opposed S (L.atPos i) (L.atPos (i+1)))
    (hb : Door.busy S (L.atPos i) (L.atPos (i+1)) ≤ 1/4) :
    let b := Door.busy S (L.atPos i) (L.atPos (i+1))
    let m := lastIn S (down S (L.atPos (i+1)))
    factor*(5-6*b)*(L.h i - m) ≤ (4-3*b)*((i:ℝ)+1+base-m) := by
  have he := L.ceiling hi
  rw [Nat.cast_succ] at he
  have hx := Door.earlier ho hb
  have hz := mul_le_mul_of_nonneg_left he (show 0 ≤ 4-3*Door.busy S
    (L.atPos i) (L.atPos (i+1)) by linarith only [hb])
  unfold delta at hx
  dsimp only [base,factor,h,w,wait] at hz ⊢
  linarith only [hx,hz]

end Line
end Balance
end
end

/- LaterChord -/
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

noncomputable section
namespace Balance.Later

variable {d u : ℕ} {r R Q b c h M m x y : ℝ}

def threshold (d : ℕ) : ℝ := ((d:ℝ)+1.688-(slope*d+offset))/rate d

def slack (R Q r b : ℝ) := factor*(5-6*b)*(R+r*b) - (4-3*b)*Q

theorem rate_pos (d : ℕ) : 0 < rate d := by
  unfold rate
  positivity

theorem middle (hc : 0 < c) (hb : 0 ≤ b) (hl : b ≤ c)
    (hr : 0 ≤ r) (h₀ : 0 ≤ slack R Q r 0) (h₁ : 0 ≤ slack R Q r c) :
    0 ≤ slack R Q r b := by
  have he : 0 ≤ 6*factor*r*b*c*(c-b) := by
    have h := sub_nonneg.mpr hl
    unfold factor
    positivity
  apply nonneg_of_mul_nonneg_left _ hc
  unfold slack at *
  linarith only [he,mul_nonneg (sub_nonneg.mpr hl) h₀,mul_nonneg hb h₁]

theorem zero (d u : ℕ) :
    0 ≤ slack (slope*d + offset + phi u) (d + base + u) (rate d) 0 := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp (show psi u ≤ phi u from le_max_left ..)
  unfold slack base factor slope offset
  linarith only [ha,hb]

theorem level (d : ℕ) :
    slope*d + offset + rate d * threshold d = (d:ℝ)+1.688 := by
  rw [threshold,mul_div_cancel₀ _ (rate_pos d).ne']
  ring

theorem range_threshold (hl : 3 ≤ d) (hu : d ≤ 12) :
    0 < threshold d ∧ threshold d ≤ 1/4 := by
  have ht : (3:ℝ) ≤ d := by exact_mod_cast hl
  have he : (d:ℝ) ≤ 12 := by exact_mod_cast hu
  rw [threshold,lt_div_iff₀ (rate_pos d),div_le_iff₀ (rate_pos d)]
  unfold rate slope offset
  constructor <;> linarith only [ht,he]

set_option maxHeartbeats 1800000 in
theorem endpoint (hl : 3 ≤ d) (hu : d ≤ 12) (u : ℕ) :
    0 ≤ slack (slope*d + offset + phi u) (d + base + u) (rate d) (threshold d) := by
  have ha := le_max_left (psi u) ((u:ℝ)-2*1.688)
  have hb : 2*(u:ℝ)/3 ≤ phi u := (le_max_left ..).trans ha
  have hc : 3*(u:ℝ)/4-1/6 ≤ phi u := (le_max_right ..).trans ha
  have hd : (u:ℝ)-2*1.688 ≤ phi u := le_max_right ..
  rw [slack,add_right_comm (slope*d+offset) _ (rate d * threshold d),level]
  interval_cases d <;> norm_num [threshold,rate,slope,offset,factor,base] <;>
    linarith only [hb,hc,hd]

theorem interpolate (hl : 3 ≤ d) (hu : d ≤ 12) (hb : 0 ≤ b) (hc : b ≤ threshold d) (u : ℕ) :
    (4-3*b)*(d + base + u) ≤ factor*(5-6*b)*(slope*d+offset+rate d*b+phi u) := by
  rw [add_right_comm (slope*d+offset)]
  exact sub_nonneg.mp (middle (range_threshold hl hu).1 hb hc (rate_pos d).le
    (zero d u) (endpoint hl hu u))

theorem use_plane (hM : m ≤ M) (hb : 0 ≤ b) (hc : b ≤ 1/4) (hx : y + phi u ≤ x)
    (he : factor*(5-6*b)*(x-M) ≤ (4-3*b)*(m+d+u+base-M))
    (hi : (4-3*b)*(d+base+u) ≤ factor*(5-6*b)*(R+phi u)) :
    y ≤ slope*(m+d) + (1-slope)*M + (R-slope*d) := by
  have ha : 0 < factor*(5-6*b) := by unfold factor;linarith only [hc]
  apply le_of_mul_le_mul_left _ ha
  have hn := mul_le_mul_of_nonneg_left hx ha.le
  have hh := mul_nonneg hb (sub_nonneg.mpr hM)
  unfold factor at he hi hn ⊢
  unfold slope
  linarith only [he,hi,hn,hh]

end Balance.Later
end
end

/- LaterBound -/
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
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S C : Finset P} {i j k d n : ℕ}

namespace Later

theorem cut {M m x y b : ℝ} (hM : m ≤ M) (hb : 0 ≤ b) (hl : 3 ≤ d) (hu : d ≤ 12)
    (hx : y + phi k ≤ x) (hy : y ≤ m+d+1.688)
    (he : b ≤ 1/4 → factor*(5-6*b)*(x-M) ≤ (4-3*b)*(m+d+k+base-M)) :
    y ≤ slope*(m+d) + offset + (1-slope)*M + rate d*b := by
  rcases le_total b (threshold d) with h|h
  · have hh := h.trans (range_threshold hl hu).2
    have ht := use_plane hM hb hh hx (he hh) (interpolate hl hu hb h k)
    linarith only [ht]
  · have ha := mul_le_mul_of_nonneg_left h (rate_pos d).le
    have hc : 0 ≤ 1-slope := by norm_num [slope]
    linarith only [ha,hy,mul_le_mul_of_nonneg_left hM hc,level d]

end Later

namespace Line
open Later

variable (L : Line S)

def occurs (n : ℕ) (C : Finset P) :=
  ∃ i, n ≤ i ∧ i < S.card ∧ down S (L.atPos i) = C

theorem found (hj : j < n) (h : L.occurs n C) (hc : C ⊆ L.pre (n-1)) :
    ∃ i, n-1 ≤ i ∧ i+1 < S.card ∧ down S (L.atPos (i+1)) = C ∧
      Opposed S (L.atPos i) (L.atPos (i+1)) := by
  obtain ⟨_|i,hn,hi,he⟩ := h
  · omega
  refine ⟨i,by omega,hi,he,(L.cases (Nat.lt_succ_self i) hi).resolve_left ?_⟩
  intro h
  have hm : L.atPos i ∈ C := he ▸ mem_filter.mpr ⟨L.mem (by omega),h⟩
  have hh := (L.pre_iff (show i < S.card by omega) (show n-1 ≤ S.card by omega)).mp (hc hm)
  omega

theorem later_code (hj : j < n) (hn : n ≤ 12) (h : L.occurs n C) (hc : C ⊆ L.pre (n-1))
    (hl : 3 ≤ d) (hd : C.card+d = j+1) :
    L.h j ≤ Later.slope*(j+1:ℝ)+offset+(1-Later.slope)*lastIn S C+rate d*missing S C (L.pre (n-1)) := by
  obtain ⟨i,hi,hs,he,ho⟩ := L.found hj h hc
  have hi' : i < S.card := by omega
  have hc' := Subset.trans hc (L.pre_sub (by omega : n-1 ≤ S.card))
  have hM := lastIn_ge hc'
  have hb := Door.busy_nonneg S (L.atPos i) (L.atPos (i+1))
  have hx := L.phi_bound (show j ≤ i by omega) hi'
  have hy := L.high (show j < S.card by omega)
  have hm : (C.card:ℝ)+d = (j:ℝ)+1 := by exact_mod_cast hd
  have hk : ((i-j:ℕ):ℝ) = i-(j:ℝ) := Nat.cast_sub (by omega)
  have hp := L.plane hs ho
  rw [he] at hp
  have hg : Door.busy S (L.atPos i) (L.atPos (i+1)) ≤ missing S C (L.pre (n-1)) := by
    apply busy_le he.subset hc'
    exact mem_sdiff.mpr ⟨L.mem hi',fun t => by
      have hh := (L.pre_iff hi' (show n-1 ≤ S.card by omega)).mp t
      omega⟩
  rw [← hm]
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hg (rate_pos d).le) _)
  apply cut (k := i-j) (x := L.h i) hM hb hl (by omega)
  · linarith only [hx]
  · linarith only [hy,hm]
  · intro b
    rw [hm,hk,show (j:ℝ)+1+(i-j)=i+1 by ring]
    exact hp b

theorem later_min (hj : j < n) (hn : n ≤ 12) (h : L.occurs n ∅) :
    L.h j ≤ Later.slope*(j+1:ℝ)+offset := by
  rcases lt_or_ge (j+1) 3 with hl|hl
  · obtain ⟨i,hi,hs,_⟩ := h
    have he := L.high (show j < S.card by omega)
    have hh : (j:ℝ)+1 ≤ 2 := by exact_mod_cast (show j+1 ≤ 2 by omega)
    unfold Later.slope offset
    linarith only [he,hh]
  have he := L.later_code hj hn h (empty_subset _) hl (by simp)
  have hz : lastIn S ∅ = 0 := by simp [lastIn,finish_empty,av]
  have hb : missing S ∅ (L.pre (n-1)) = 0 := by
    unfold missing
    rw [← av_const (orders_nonempty S) 0]
    refine av_congr fun w _ => hit_no ?_
    rw [finish_empty]
    exact (entry_pos ..).not_ge
  simpa [hz,hb] using he

end Line
end Balance
end
end

/- Minima -/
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

omit [DecidableEq P] in
theorem available_iff (hx : x ∈ S) : available S x ↔ down S x = ∅ := by
  constructor
  · intro he
    apply eq_empty_iff_forall_notMem.mpr
    exact fun a h => he.blocks (mem_filter.mp h).1 (mem_filter.mp h).2
  intro h
  refine ⟨hx,fun a ha hl => hl.eq_or_lt.resolve_right fun e => ?_⟩
  exact notMem_empty a (h ▸ (show a ∈ down S x from mem_filter.mpr ⟨ha,e⟩))

omit [DecidableEq P] in
theorem available.lower (hx : available S x) : Lower S {x} := by
  refine ⟨singleton_subset_iff.mpr hx.1,?_⟩
  intro a ha b hb he
  rw [mem_singleton.mp hb] at he
  exact mem_singleton.mpr (hx.2 a ha he)

theorem head_weight (hx : x ∈ S) :
    startP S x * mean S x ≤ 1 := by
  have he := first_step S {x}
  rw [first_single,← add_sum_erase _ _ hx] at he
  simp only [mem_singleton,ite_true,mul_zero,zero_add] at he
  have hs := startP_sum (show S.Nonempty from ⟨x,hx⟩)
  rw [← add_sum_erase _ _ hx] at hs
  have ht : mean S x ≤ 1 + (∑ y ∈ S.erase x, startP S y) * mean S x := by
    conv_lhs => rw [he]
    rw [sum_mul]
    apply add_le_add_right
    apply sum_le_sum
    intro y hy
    have hn := (mem_erase.mp hy).1
    rw [ite_eq_right hn,first_single]
    by_cases h : available S y
    · apply mul_le_mul_of_nonneg_left _ (startP_nonneg ..)
      simpa only [sdiff_singleton_eq_erase] using h.lower.mean
        (x := x) (by simpa using Ne.symm hn)
    · rw [startP_zero h,zero_mul,zero_mul]
  linarith only [ht,congrArg (fun t => t*mean S x) hs]

theorem starts_before (_hy : y ∈ S) (hne : x ≠ y) : startP S x ≤ prob S x y := by
  rw [← av_open]
  apply av_mono
  intro w hw
  apply hit_mono
  rintro ⟨v,rfl⟩
  rw [List.idxOf_cons_ne v hne,List.idxOf_cons_self]
  omega

theorem startP_unit (S : Finset P) (x : P) : startP S x ≤ 1 := by
  rw [← av_open]
  exact av_le (orders_nonempty _) fun _ _ => hit_le _

theorem pair_min (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (h : ∀ z, available S z → z = x ∨ z = y) : startP S x + startP S y = 1 := by
  rw [← startP_sum (show S.Nonempty from ⟨x,hx⟩),← add_sum_erase _ _ hx]
  congr 1
  symm
  apply sum_eq_single_of_mem y (mem_erase.mpr ⟨Ne.symm hne,hy⟩)
  exact fun z hz he => startP_zero (fun ha => he ((h z ha).resolve_left (mem_erase.mp hz).1))

theorem two_mean (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (h : ∀ z, available S z → z = x ∨ z = y) (hs : prob S y x < 1/3) :
    mean S x ≤ 3/2 := by
  have hh : 2/3 ≤ startP S x := by
    linarith only [hs,starts_before hx (Ne.symm hne),pair_min hx hy hne h]
  linarith only [head_weight hx,mul_le_mul_of_nonneg_right hh (zero_le_one.trans (one_le_mean hx))]

end Balance
end
end

/- Openings -/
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

theorem openings_commute (hx : available S x) (hy : available S y) (hne : x ≠ y) :
    startP S x * startP (S.erase x) y = startP S y * startP (S.erase y) x := by
  apply mul_right_cancel₀ (count_pos S).ne'
  rw [mul_comm (startP S x),mul_assoc,startP_eq hx,startP_eq (hy.restrict hne),
    mul_comm (startP S y),mul_assoc,startP_eq hy,startP_eq (hx.restrict hne.symm),erase_right_comm]

theorem opening_pair (S : Finset P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    startP S x * startP (S.erase x) z ≤ prob S z y := by
  have he := av_start S x (fun w => hit (opensWith z w.tail))
  simp only [List.tail_cons,av_open] at he
  rw [← he]
  apply av_mono
  intro w _
  by_cases h : opensWith x w ∧ opensWith z w.tail
  · rw [hit_yes h.1,hit_yes h.2,mul_one,hit_yes]
    obtain ⟨⟨u,rfl⟩,⟨v,hv⟩⟩ := h
    rw [List.tail_cons] at hv
    subst u
    rw [List.idxOf_cons_ne _ hxz,List.idxOf_cons_self,List.idxOf_cons_ne _ hxy,
      List.idxOf_cons_ne _ hyz.symm]
    omega
  rw [← hit_and,hit_no h]
  exact hit_nonneg _

theorem needs_another (hx : available S x) (hy : available S y) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hm : ∀ w, available S w → w = x ∨ w = y)
    (h₁ : prob S y x < 1/3) (h₂ : prob S z y < 1/3) :
    ∃ v, v ∈ S ∧ v ≠ z ∧ down S v = {x} := by
  by_contra! hn
  have hh (v : P) (hv : available (S.erase x) v) : v = y ∨ v = z := by
    obtain ⟨hne,hs⟩ := mem_erase.mp hv.1
    by_cases h : x < v
    · right
      by_contra h'
      apply hn v hs h'
      ext a
      constructor
      · intro ha
        apply mem_singleton.mpr
        by_contra e
        exact hv.blocks (mem_erase.mpr ⟨e,(mem_filter.mp ha).1⟩) (mem_filter.mp ha).2
      · intro ha
        rw [mem_singleton.mp ha]
        exact mem_filter.mpr ⟨hx.1,h⟩
    exact Or.inl ((hm _ (hv.restore h)).resolve_left hne)
  have hs := pair_min (hy.restrict hxy).1 (mem_erase.mpr ⟨hxz.symm,hz⟩) hyz hh
  have he := congrArg (fun t => startP S x * t) hs
  have hb := mul_le_mul_of_nonneg_left (startP_unit (S.erase y) x) (startP_nonneg S y)
  linarith only [he,openings_commute hx hy hxy,hb,pair_min hx.1 hy.1 hxy hm,
    starts_before hx.1 hxy.symm,h₁,opening_pair S hxy hxz hyz,h₂]

namespace Line
variable (L : Line S)

theorem minimal (hc : 0 < S.card) : available S (L.atPos 0) := by
  refine ⟨L.mem hc,?_⟩
  intro a ha hl
  obtain ⟨i,hi,rfl⟩ := L.onto ha
  exact hl.eq_or_lt.resolve_right fun e => Nat.not_lt_zero _ (L.index_lt hi hc e)

theorem child (hc : 2 < S.card) (hy : down S (L.atPos 1) = ∅)
    (hz : down S (L.atPos 2) = {L.atPos 0}) (hm : ¬L.occurs 3 ∅) :
    L.occurs 3 {L.atPos 0} := by
  have ha := L.minimal (by omega)
  have hb := (available_iff (L.mem (show 1 < S.card by omega))).mpr hy
  have hh (w : P) (hw : available S w) : w = L.atPos 0 ∨ w = L.atPos 1 := by
    obtain ⟨i,hi,rfl⟩ := L.onto hw.1
    have he := (available_iff hw.1).mp hw
    have hl : i < 3 := lt_of_not_ge (fun e => hm ⟨i,e,hi,he⟩)
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [hz] at he
  obtain ⟨v,hv,hn,he⟩ := needs_another ha hb (L.mem hc)
    (L.ne (by decide) (by omega)) (L.ne (by decide) hc) (L.ne (by decide) hc)
    hh (L.inverse (by decide) (by omega)) (L.inverse (by decide) hc)
  obtain ⟨i,hi,rfl⟩ := L.onto hv
  refine ⟨i,?_,hi,he⟩
  by_contra! hl
  interval_cases i
  · simp [(available_iff ha.1).mp ha] at he
  · simp [hy] at he
  · contradiction

end Line

end Balance
end
end
