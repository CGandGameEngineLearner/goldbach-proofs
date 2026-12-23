import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartTails

/- Hazard -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

structure Forward (S : Finset P) (x y : P) : Prop where
  left : x ∈ S
  right : y ∈ S
  free : ¬ x ≤ y

namespace Forward
theorem mass_cross (h : Forward S x y) {i j : ℕ} (hij : i ≤ j) :
    mass S x y (i+1) * mass S x y (j+2) ≤ mass S x y (i+2) * mass S x y (j+1) := by
  unfold mass
  rw [div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
  induction j, hij using Nat.le_induction with
  | base => rw [mul_comm]
  | succ j _ ih =>
    rcases (num_nonneg S x y (j+3)).eq_or_lt with he|hp
    · rw [← he,mul_zero]
      exact mul_nonneg (num_nonneg ..) (num_nonneg ..)
    have hj := num_prev h.left h.right h.free (j := j+1) hp
    have hl := num_prev h.left h.right h.free hj
    apply le_of_mul_le_mul_left _ hl
    calc
      _ = number S x y (i+1) * (number S x y (j+1) * number S x y (j+3)) := by ring
      _ ≤ number S x y (i+1) * number S x y (j+2) ^ 2 :=
        mul_le_mul_of_nonneg_left (kahn_saks h.left h.right j) (num_nonneg ..)
      _ ≤ _ := by
        change _ ≤ number S x y (j+1) * (number S x y (i+2) * number S x y (j+2))
        linarith only [mul_le_mul_of_nonneg_right ih hj.le]

theorem mass_tail (h : Forward S x y) {i j : ℕ} (hij : i ≤ j) :
    mass S x y (i+1) * tail S x y (j+1) ≤ mass S x y (i+2) * tail S x y j := by
  by_cases he : S.card ≤ j
  · rw [tail_end h.right he,tail_end h.right (show S.card ≤ j+1 by omega),mul_zero,mul_zero]
  have hnext := h.mass_tail (i := i) (j := j+1) (by omega)
  rw [tail_add S x y (j+1),tail_add S x y j,mul_add,mul_add]
  exact add_le_add (h.mass_cross hij) hnext
termination_by S.card - j

theorem tails_lc (h : Forward S x y) (i : ℕ) :
    tail S x y i * tail S x y (i+2) ≤ tail S x y (i+1) ^ 2 := by
  have he := h.mass_tail (le_refl i)
  have e₁ := tail_add S x y i
  have e₂ := tail_add S x y (i+1)
  rw [show mass S x y (i+1) = tail S x y i - tail S x y (i+1) by linarith only [e₁],
    show mass S x y (i+2) = tail S x y (i+1) - tail S x y (i+2) by linarith only [e₂]] at he
  linarith only [he]

theorem tails_cross (h : Forward S x y) {i j : ℕ} (hij : i ≤ j) :
    tail S x y i * tail S x y (j+1) ≤ tail S x y (i+1) * tail S x y j := by
  induction j, hij using Nat.le_induction with
  | base => rw [mul_comm]
  | succ j _ ih =>
    rcases (tail_nonneg S x y j).eq_or_lt with he|hp
    · have hzero : tail S x y (j+2) = 0 := by
        linarith only [tail_add S x y j,tail_add S x y (j+1),he,mass_nonneg S x y (j+1),
          mass_nonneg S x y (j+2),tail_nonneg S x y (j+2)]
      rw [hzero,mul_zero]
      exact mul_nonneg (tail_nonneg ..) (tail_nonneg ..)
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left (h.tails_lc j) (tail_nonneg S x y i),
      mul_le_mul_of_nonneg_right ih (tail_nonneg S x y (j+1))]

theorem tails_area (h : Forward S x y) {i j : ℕ} (hij : i ≤ j) :
    tail S x y i * area S x y (j+1) ≤ tail S x y (i+1) * area S x y j := by
  by_cases he : S.card ≤ j
  · rw [area_end h.right he,area_end h.right (show S.card ≤ j+1 by omega),mul_zero,mul_zero]
  have hnext := h.tails_area (i := i) (j := j+1) (by omega)
  rw [area_add S x y (j+1),area_add S x y j,mul_add,mul_add]
  exact add_le_add (h.tails_cross hij) hnext
termination_by S.card - j

theorem area_bound (h : Forward S x y) (i : ℕ) :
    mass S x y (i+1) * area S x y i ≤ tail S x y i ^ 2 := by
  have he := h.tails_area (le_refl i)
  rw [show area S x y (i+1) = area S x y i - tail S x y i by
        linarith only [area_add S x y i],
      show tail S x y (i+1) = tail S x y i - mass S x y (i+1) by
        linarith only [tail_add S x y i]] at he
  linarith only [he]

theorem area_bound' (h : Forward S x y) :
    mass S x y 1 * area S x y 0 ≤ prob S x y ^ 2 := by
  rw [← tail_zero]
  exact h.area_bound 0

theorem second (h : Forward S x y) :
    mass S x y 1 * (prob S x y - mass S x y 1) ≤ mass S x y 2 * prob S x y := by
  rw [← tail_zero,tail_add S x y 0,add_sub_cancel_left]
  rw [← tail_add S x y 0]
  exact h.mass_tail (le_refl 0)
end Forward
end Balance
end
end

/- Envelope -/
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

structure Rates (p l d : ℝ) : Prop where
  lo : 0 < p
  hi : p < 1/3
  one : 1 ≤ l
  short : 5/2 - p*(l + 5/2 + 2/l) ≤ d
  long : ∀ k : ℕ, (k : ℝ) - p*l*(1 + 1/l)^k ≤ d

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}
def scale (S : Finset P) (x y : P) := prob S y x / mass S x y 1

structure Opposed (S : Finset P) (x y : P) : Prop where
  fwd : Forward S x y
  rev : Forward S y x
  small : prob S y x < 1/3

namespace Opposed
theorem contact (h : Opposed S x y) : 0 < mass S x y 1 :=
  mass_first h.fwd.left h.fwd.right h.fwd.free h.rev.free

theorem swap (h : Opposed S x y) : mass S y x 1 = mass S x y 1 :=
  mass_exchange h.rev.left h.rev.right h.rev.free h.fwd.free

theorem complement (h : Opposed S x y) : prob S x y + prob S y x = 1 :=
  prob_add h.fwd.left fun e => h.fwd.free e.le

theorem le_minority (h : Opposed S x y) : mass S x y 1 ≤ prob S y x := by
  rw [← h.swap]
  exact mass_le_prob S y x 0

theorem minority (h : Opposed S x y) : 0 < prob S y x := h.contact.trans_le h.le_minority

theorem one (h : Opposed S x y) : 1 ≤ scale S x y :=
  (one_le_div h.contact).mpr h.le_minority

theorem positive (h : Opposed S x y) : 0 < scale S x y := zero_lt_one.trans_le h.one

theorem identity (h : Opposed S x y) :
    mass S x y 1 * scale S x y = prob S y x := mul_div_cancel₀ _ h.contact.ne'

theorem evaluated (h : Opposed S x y) :
    prob S y x / scale S x y = mass S x y 1 :=
  (div_eq_iff h.positive.ne').mpr h.identity.symm

theorem minority_area (h : Opposed S x y) :
    area S y x 0 ≤ prob S y x * scale S x y := by
  apply le_of_mul_le_mul_left _ h.contact
  rw [mul_left_comm (mass S x y 1) (prob S y x),h.identity,← h.swap,← sq]
  exact h.rev.area_bound'

theorem second_bound (h : Opposed S x y) :
    mass S x y 2 ≤ mass S x y 1 * (1 + 1 / scale S x y) := by
  have he := h.rev.second
  rw [h.swap] at he
  apply le_of_mul_le_mul_right _ h.minority
  rw [mul_assoc,add_mul,one_mul,div_mul_eq_mul_div,one_mul,h.evaluated]
  linarith only [he,mul_le_mul_of_nonneg_right
    (mass_sides h.fwd.left h.fwd.right h.fwd.free h.rev.free) h.minority.le]

theorem maj_step (h : Opposed S x y) (j : ℕ) :
    mass S x y (j+2) ≤ mass S x y (j+1) * (1+1/scale S x y) := by
  apply le_of_mul_le_mul_left _ h.contact
  calc
    _ ≤ mass S x y 2 * mass S x y (j+1) := h.fwd.mass_cross (Nat.zero_le j)
    _ ≤ _ := by
      rw [← mul_assoc,mul_right_comm]
      exact mul_le_mul_of_nonneg_right h.second_bound (mass_nonneg ..)

theorem maj (h : Opposed S x y) (j : ℕ) :
    mass S x y (j+1) ≤ mass S x y 1 * (1+1/scale S x y)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    exact (h.maj_step j).trans (mul_le_mul_of_nonneg_right ih
      (by have := h.positive;positivity))

theorem cdf (h : Opposed S x y) (j : ℕ) :
    1 - tail S x y j ≤ prob S y x * (1+1/scale S x y)^j := by
  induction j with
  | zero => rw [tail_zero,pow_zero,mul_one];linarith only [h.complement]
  | succ j ih =>
    rw [tail_add S x y j] at ih
    rw [pow_succ,← mul_assoc,mul_add,mul_one,mul_right_comm _ _ (1 / scale S x y),
        ← mul_div_assoc,mul_one,h.evaluated]
    linarith only [ih,h.maj j]

theorem lower_loss (h : Opposed S x y) (j : ℕ) :
    loss S x y j ≤ prob S y x * scale S x y * (1+1/scale S x y)^j := by
  induction j with
  | zero => rw [loss_zero,pow_zero,mul_one];exact h.minority_area
  | succ j ih =>
    rw [loss_add,pow_succ,← mul_assoc,mul_add,mul_one,mul_right_comm _ _ (1 / scale S x y),
        mul_assoc (prob S y x) (scale S x y) (1 / scale S x y),mul_div_cancel₀ _ h.positive.ne',mul_one]
    exact add_le_add ih (h.cdf j)

theorem prof (h : Opposed S x y) : Rates (prob S y x) (scale S x y) (delta S x y) := by
  refine ⟨h.minority,h.small,h.one,?_,?_⟩
  · have hs := mass_three h.fwd.left h.fwd.right h.fwd.free
    have h₂ : mass S x y 2 ≤ prob S x y / 2 := by
      linarith only [hs,tail_zero S x y,tail_add S x y 0,tail_add S x y 1,tail_add S x y 2,
        tail_nonneg S x y 3]
    have ha : 5/2 * prob S x y - 2 * mass S x y 1 ≤ area S x y 0 := by
      linarith only [h₂,tail_zero S x y,tail_add S x y 0,tail_add S x y 1,area_add S x y 0,
        area_add S x y 1,area_add S x y 2,area_nonneg S x y 3]
    rw [mul_add,← mul_div_assoc,mul_comm (prob S y x) 2,mul_div_assoc,h.evaluated]
    linarith only [ha,h.minority_area,h.complement,area_zero S x y]
  · intro k
    have hl := h.lower_loss k
    rw [loss] at hl
    linarith only [hl,area_nonneg S x y k]

end Opposed
end Balance
end
end

/- LogCut -/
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

open Real
open scoped Classical
noncomputable section
namespace Balance
variable {l : ℝ}

theorem log_scale (hl : 7/4 ≤ l) : log (1 + 1/l) ≤ 1/(l+0.447) := by
  have h : 0 < l := by linarith
  apply (log_le_iff_le_exp (by positivity)).mpr
  apply le_trans _ (sum_le_exp_of_nonneg (by positivity) 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  let z := l - 7/4
  have hz : 0 ≤ z := sub_nonneg.mpr hl
  rw [show l = z + 7/4 by dsimp [z];ring]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem bracket (r : ℝ) (hr : 1 < r) (z : ℝ) (hz : 1 < z) :
    ∃ n : ℕ, z ≤ r^n ∧ r^n ≤ z*r := by
  have h := pow_unbounded_of_one_lt z hr
  have h₁ := Nat.find_spec h
  generalize hn : Nat.find h = n at h₁
  cases n with
  | zero => rw [pow_zero] at h₁; exact (hz.not_gt h₁).elim
  | succ n =>
    have h₂ : ¬z < r^n := Nat.find_min h (show n < Nat.find h by omega)
    exact ⟨_,h₁.le,by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (le_of_not_gt h₂) (by linarith)⟩

theorem chord_log {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u * log r ≤ log (u*r + (1-u)) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show r ∈ Set.Ioi (0 : ℝ) from hr) (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
    hu (sub_nonneg.mpr hu') (show u + (1-u) = 1 by ring)
  simpa using h

theorem log_cut (hl : 7/4 ≤ l) :
    ∃ n : ℕ, 3 ≤ (1+1/l)^n ∧
      0.49 + 0.0986*l ≤ (n : ℝ) - l*(1+1/l)^n / 3 := by
  have hp : 0 < l := by linarith
  let r := 1 + 1/l
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  obtain ⟨n, hn, hn'⟩ := bracket r hr 3 (by norm_num)
  refine ⟨n,hn,?_⟩
  let u := l * (r^n/3 - 1)
  have hu : 0 ≤ u := mul_nonneg hp.le (by linarith only [hn])
  have hu' : u ≤ 1 := by
    calc
      u ≤ l * (r-1) := mul_le_mul_of_nonneg_left (by linarith only [hn']) hp.le
      _ = 1 := by dsimp [r];field_simp;ring
  have eq : u*r + (1-u) = r^n/3 := by
    rw [show u*r + (1-u) = l * (r^n/3 - 1) * (r - 1) + 1 by dsimp [u];ring,
      show r - 1 = 1/l by dsimp [r];ring]
    field_simp
    ring
  have hc := chord_log (zero_lt_one.trans hr) hu hu'
  rw [eq, log_div (by positivity) (by norm_num), log_pow] at hc
  have he : 1.0986 * (l+0.447) ≤ (n : ℝ) - u := by
    apply le_of_mul_le_mul_right _ (log_pos hr)
    have hl' : (l+0.447)*log r ≤ 1 := by
      calc
        _ ≤ (l+0.447)*(1/(l+0.447)) := mul_le_mul_of_nonneg_left (log_scale hl) (by positivity)
        _ = 1 := mul_div_cancel₀ _ (by positivity)
    linarith only [hl',log_three_gt_d9,hc]
  change _ ≤ (n : ℝ) - l*r^n/3
  dsimp [u] at he
  linarith only [he]

end Balance
end
end

/- Geometric -/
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
namespace Rates
variable {p l d : ℝ} (h : Rates p l d)

include h

theorem first_region (hl : l ≤ 2) : 2/3 + 5 * (1/3-p) ≤ d := by
  have h₁ := h.one
  have hp : 0 < l := by linarith
  have hu : l + 5/2 + 2/l ≤ 11/2 := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hl)]
  have hm : 5 ≤ l + 5/2 + 2/l := by
    field_simp
    nlinarith only [sq_nonneg (l-5/4)]
  linarith only [hu,h.short,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.hi.le)]

theorem second_region (hl : 7/4 ≤ l) :
    0.49 + 0.0986*l + 5 * (1/3-p) ≤ d := by
  obtain ⟨k,hk,hd⟩ := log_cut hl
  have he : 5 ≤ l * (1+1/l)^k := by nlinarith
  linarith only [hd,h.long k,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.hi.le)]

theorem uniform : 2/3 + 5 * (1/3-p) ≤ d := by
  rcases le_total l 2 with hl|hl
  · exact h.first_region hl
  · linarith only [hl,h.second_region (by linarith)]

theorem linear : 0.49 + 0.0986*l ≤ d := by
  rcases le_total l (7/4) with hl|hl
  · linarith only [h.uniform,hl,h.hi]
  · linarith only [h.second_region hl,h.hi]

theorem comparison : 7/3 - 5*p ≤ d := by linarith only [h.uniform]

theorem strict : 2/3 < d := by linarith only [h.hi,h.uniform]

theorem adjacent : 1 ≤ d + 2 * (p/l) := by
  have hp : 0 < l := zero_lt_one.trans_le h.one
  rcases le_total l 2 with hl|hl
  · have hu := mul_le_mul_of_nonneg_left hl h.lo.le
    have eq : p*(2/l) = 2 * (p/l) := by ring
    linarith only [eq,h.short,hu,h.hi]
  · have h₁ : 1 ≤ 0.49 + 0.0986*l + 2/3/l := by
      field_simp
      nlinarith only [sq_nonneg (l-0.51/0.1972)]
    have h₂ : 2/3/l - 2 * (p/l) ≤ 5 * (1/3-p) := by
      field_simp
      nlinarith only [hl,h.hi]
    linarith only [h₁,h₂,h.second_region (by linarith)]

end Rates

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

theorem mean_strict (hx : x ∈ S) (hy : y ∈ S) (h : x < y) :
    1 ≤ delta S x y := by
  rw [delta,mean,mean,← av_sub]
  apply le_av (orders_nonempty S)
  intro w hw
  have he : (w.idxOf x : ℝ) + 1 ≤ w.idxOf y := by
    exact_mod_cast Nat.succ_le_of_lt ((mem_orders.mp hw).respects hx hy h)
  unfold rank;linarith

theorem compare_pair (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hp : prob S y x < 1/3) : x < y ∨ Opposed S x y := by
  by_cases hxy : x ≤ y
  · exact .inl (hxy.lt_of_ne hne)
  have hyx : ¬ y ≤ x := fun h => by
    rw [prob_certain hy hx (h.lt_of_ne hne.symm)] at hp
    norm_num at hp
  exact .inr ⟨⟨hx,hy,hxy⟩,⟨hy,hx,hyx⟩,hp⟩

theorem gap_if_small (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hp : prob S y x < 1/3) :
    mean S x + 2/3 < mean S y := by
  rcases compare_pair hx hy hne hp with hl|ho
  · linarith only [show 1 ≤ mean S y - mean S x from mean_strict hx hy hl]
  · linarith only [show 2/3 < mean S y - mean S x from ho.prof.strict]

namespace separated

theorem ordered (h : separated S) (hx : x ∈ S) (hy : y ∈ S) (hl : mean S x < mean S y) :
    prob S y x < 1/3 := by
  have he : x ≠ y := fun e => hl.ne (congrArg _ e)
  exact (h _ hx _ hy he).resolve_left fun hp =>
    (by linarith only [hl,gap_if_small hy hx he.symm hp])

theorem distinct (h : separated S) (hx : x ∈ S) (hy : y ∈ S) (he : x ≠ y) :
    mean S x ≠ mean S y := by
  rcases h _ hx _ hy he with hp|hp
  · linarith only [gap_if_small hy hx he.symm hp]
  · linarith only [gap_if_small hx hy he hp]

theorem step (h : separated S) (hx : x ∈ S) (hy : y ∈ S) (hl : mean S x < mean S y) :
    mean S x + 2/3 < mean S y :=
  gap_if_small hx hy (fun e => hl.ne (congrArg _ e)) (h.ordered hx hy hl)

end separated
end Balance
end
end

/- Smoothing -/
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

def rise (x : ℝ) := max x 0
def ridge (s t : ℝ) := rise t - s*t
def roundOne (s t : ℝ) := (rise (t+1/2)^2 - rise (t-1/2)^2)/2 - s*t
def roundPair (s t : ℝ) := (rise (t+1)^3 - 2*rise t^3 + rise (t-1)^3)/6 - s*t

theorem rise_pos {x : ℝ} (h : 0 ≤ x) : rise x = x := max_eq_left h
theorem rise_neg {x : ℝ} (h : x ≤ 0) : rise x = 0 := max_eq_right h
theorem rise_nonneg (x : ℝ) : 0 ≤ rise x := le_max_right .. 
theorem rise_ge (x : ℝ) : x ≤ rise x := le_max_left ..
theorem cube_flip (x : ℝ) : rise x ^ 3 - rise (-x) ^ 3 = x^3 := by
  rcases le_total x 0 with h|h
  · rw [rise_neg h,rise_pos (neg_nonneg.mpr h)]; ring
  · rw [rise_pos h,rise_neg (neg_nonpos.mpr h)]; ring

def patch (k : ℕ) (t : ℝ) := if k = 1 then rise (1/2-t)^2/2 else (1-t)^3/6
def rounded (k : ℕ) := if k = 1 then roundOne else roundPair

theorem smooth_neg {t : ℝ} (k : ℕ) (s : ℝ) (h : t ≤ -1) :
    rounded k s t = -s*t := by
  unfold rounded
  split
  · rw [roundOne,rise_neg (by linarith : t+1/2 ≤ 0),rise_neg (by linarith : t-1/2 ≤ 0)]
    ring
  · rw [roundPair,rise_neg (by linarith : t+1 ≤ 0),rise_neg (by linarith : t-1 ≤ 0),
        rise_neg (by linarith : t ≤ 0)]
    ring

theorem smooth_pos {t : ℝ} (k : ℕ) (s : ℝ) (h : 1 ≤ t) :
    rounded k s t = t-s*t := by
  unfold rounded
  split
  · rw [roundOne,rise_pos (by linarith : 0 ≤ t+1/2),rise_pos (by linarith : 0 ≤ t-1/2)]
    ring
  · rw [roundPair,rise_pos (by linarith : 0 ≤ t+1),rise_pos (by linarith : 0 ≤ t-1),
        rise_pos (by linarith : 0 ≤ t)]
    ring

theorem smooth_zero {u : ℝ} (k : ℕ) (s : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    rounded k s (-u) = patch k u + s*u := by
  unfold rounded patch
  split
  · rw [roundOne,rise_neg (by linarith : -u-1/2 ≤ 0),show -u+1/2=1/2-u by ring]
    ring
  · rw [roundPair,rise_neg (by linarith : -u-1 ≤ 0),rise_pos (by linarith : 0 ≤ -u+1),
        rise_neg (neg_nonpos.mpr h₀)]
    ring

theorem smooth_next {u : ℝ} (k : ℕ) (s : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    rounded k s u = patch k u + (1-s)*u := by
  unfold rounded patch
  split
  · rw [roundOne,rise_pos (by linarith : 0 ≤ u+1/2)]
    rcases le_total u (1/2) with h|h
    · rw [rise_neg (by linarith : u-1/2 ≤ 0),rise_pos (by linarith : 0 ≤ 1/2-u)]
      ring
    · rw [rise_pos (by linarith : 0 ≤ u-1/2),rise_neg (by linarith : 1/2-u ≤ 0)]
      ring
  · rw [roundPair,rise_neg (by linarith : u-1 ≤ 0),rise_pos (by linarith : 0 ≤ u+1),
        rise_pos h₀]
    ring

theorem patch_pos (k : ℕ) {u : ℝ} (h₁ : u ≤ 1) : 0 ≤ patch k u := by
  unfold patch
  split
  · positivity
  · have : 0 ≤ 1-u := by linarith
    positivity

end Balance
end
end

/- FirstDiff -/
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

def squareInt (s t : ℝ) := (rise t ^ 2 - s*t^2)/2
theorem square_diff (s t : ℝ) :
    roundOne s t = squareInt s (t+1/2) - squareInt s (t-1/2) := by
  unfold roundOne squareInt; ring

theorem square_lower {s k : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hk : 0 ≤ k) (t : ℝ) :
    (1-s)*s*k^2/2 ≤ squareInt s (t+k) - squareInt s t := by
  unfold squareInt
  rcases le_total t 0 with h|h
  · rw [rise_neg h]
    rcases le_total (t+k) 0 with e|e
    · rw [rise_neg e]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hk) e,
        sq_nonneg (s*k)]
    · rw [rise_pos e];linarith only [sq_nonneg (t+k-s*k)]
  · rw [rise_pos h,rise_pos (add_nonneg h hk)]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') hk) h,
      sq_nonneg ((1-s)*k)]

theorem first_forward {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {a b : ℕ} (hb : a < b) (z : ℝ) :
    (1-s)*s*((Ico a b).card : ℝ)/2 ≤
      av (Ico a b) (fun i => roundOne s ((i : ℝ)-z)) := by
  apply le_of_mul_le_mul_left _ (show 0 < ((Ico a b).card : ℝ) by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_Ico.mpr ⟨le_rfl,hb⟩⟩))
  rw [av_eq,Nat.card_Ico,Nat.cast_sub hb.le]
  let f (i : ℕ) := squareInt s (i-z-1/2)
  have he : ∀ i : ℕ, roundOne s (i-z) = f (i+1)-f i := by
    intro i;rw [square_diff]
    unfold f;rw [Nat.cast_add,Nat.cast_one];ring_nf
  simp_rw [he]
  rw [sum_Ico_sub _ hb.le]
  have ht := square_lower hs hs' (show 0 ≤ (b:ℝ)-a by exact sub_nonneg.mpr (by exact_mod_cast hb.le))
    (a-z-1/2)
  rw [show (a:ℝ)-z-1/2+((b:ℝ)-a) = b-z-1/2 by ring] at ht
  unfold f;linarith only [ht]

theorem first_backward {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {a b : ℕ} (hb : a < b) (z : ℝ) :
    (1-s)*s*((Ico a b).card : ℝ)/2 ≤
      av (Ico a b) (fun i => roundOne s (z-(i:ℝ))) := by
  rw [av_reflect]
  refine (first_forward hs hs' hb ((a:ℝ)+b-1-z)).trans (le_of_eq (av_congr ?_))
  intro i hi
  rw [mem_Ico] at hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one];ring_nf

variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {x y : P} {w : List P} {i : ℕ}

theorem shift_idx (hxy : x ≠ y) (hi : i ≤ w.length) :
    (put x i w).idxOf y = if w.idxOf y < i then w.idxOf y else w.idxOf y + 1 := by
  have hlen : (w.take i).length = i := by rw [List.length_take,min_eq_left hi]
  have h : w.idxOf y = (w.take i ++ w.drop i).idxOf y := by rw [List.take_append_drop]
  unfold put
  by_cases hy : y ∈ w.take i
  · rw [List.idxOf_append_of_mem hy] at h ⊢
    have hg := List.idxOf_lt_length_iff.mpr hy
    split <;> omega
  · rw [List.idxOf_append_of_notMem hy] at h ⊢
    rw [List.idxOf_cons_ne _ hxy]; split <;> omega

def diff (x y : P) (w : List P) := rank w y - rank w x
def partialGap (x y : P) (w : List P) := diff x y w - hit (w.idxOf x < w.idxOf y)

theorem partial_left (hx : x ∈ S) (hxy : x ≠ y) (hw : Ext (S.erase x) w)
    (hi : i ∈ slots S x w) :
    partialGap x y (put x i w) = (w.idxOf y : ℝ) - i := by
  rw [partialGap,diff,rank,rank,idx_put hw hx hi,shift_idx hxy (slot_bound hi)]
  split
  · rw [hit_no (by omega : ¬ i < w.idxOf y)]; ring
  · rw [hit_yes (by omega : i < w.idxOf y + 1),Nat.cast_add,Nat.cast_one]; ring

theorem partial_right (hy : y ∈ S) (hxy : x ≠ y) (hw : Ext (S.erase y) w)
    (hi : i ∈ slots S y w) :
    partialGap x y (put y i w) = (i : ℝ) - w.idxOf x - 1 := by
  rw [partialGap,diff,rank,rank,idx_put hw hy hi,shift_idx hxy.symm (slot_bound hi)]
  split
  · rw [hit_yes (by omega : w.idxOf x < i)]; ring
  · rw [hit_no (by omega : ¬ w.idxOf x + 1 < i),Nat.cast_add,Nat.cast_one]; ring

theorem one_wait {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (z : ℝ)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    (1-s)*s*(max (wait S x) (wait S y) - 1/2) ≤
      av (orders S) (fun w => roundOne s (partialGap x y w-z)) := by
  let f (w : List P) := roundOne s (partialGap x y w-z)
  have h (a : P) (ha : a ∈ S)
      (hw : ∀ w, Ext (S.erase a) w →
        (1-s)*s*((slots S a w).card:ℝ)/2 ≤ av (slots S a w) (fun i => f (put a i w))) :
      (1-s)*s*(wait S a - 1/2) ≤ av (orders S) f := by
    have hi : av (orders S) (fun w => (1-s)*s*width S a w/2) ≤ av (orders S) f := by
      apply insertion_bound ha
      intro w he
      simp_rw [width_put he]
      rw [av_const (slots_pos he)]
      exact hw _ he
    rw [av_div,av_smul,width_avg ha] at hi
    linarith only [hi]
  rcases max_choice (wait S x) (wait S y) with he|he
  · rw [he]
    apply h x hx
    intro w hw
    refine (first_backward hs ht (slots_gap hw) ((w.idxOf y:ℝ)-z)).trans
      (le_of_eq (av_congr ?_))
    intro i hi;unfold f;rw [partial_left hx hxy hw hi];ring_nf
  · rw [he]
    apply h y hy
    intro w hw
    refine (first_forward hs ht (slots_gap hw) ((w.idxOf x:ℝ)+1+z)).trans
      (le_of_eq (av_congr ?_))
    intro i hi;unfold f;rw [partial_right hy hxy hw hi];ring_nf

end Balance
end
end

/- Slice -/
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

def slice (k : ℕ) (s u : ℝ) (j a b : ℕ) : ℝ :=
  ((b - (a+j) : ℕ) : ℝ) - u*hit (a+j < b) - s*((b:ℝ)-a-(j+u)) +
    patch k u*hit (a+j = b) + patch k (1-u)*hit (a+(j+1) = b) - k*s*hit (b<a)

theorem slice_forward (k : ℕ) (s : ℝ) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    {a b : ℕ} (j : ℕ) (hab : a < b) :
    slice k s u j a b = rounded k s ((b:ℝ)-a-(j+u)) := by
  unfold slice
  rw [hit_no (not_lt.mpr hab.le)]
  rcases lt_trichotomy b (a+j) with h|h|h
  · have he : (b:ℝ)+1 ≤ (a:ℝ)+j := by exact_mod_cast h
    rw [hit_no (by omega : ¬ a+j < b),hit_no (by omega : ¬ a+j = b),
      hit_no (by omega : ¬ a+(j+1)=b),Nat.sub_eq_zero_of_le h.le,
      smooth_neg k s (by linarith : (b:ℝ)-a-(j+u) ≤ -1)]
    simp
  · subst b
    rw [hit_yes rfl,hit_no (by omega : ¬ a+j < a+j),hit_no (by omega : ¬ a+(j+1)=a+j),
        Nat.sub_self,Nat.cast_zero,Nat.cast_add,show (a:ℝ)+j-a-(j+u) = -u by ring,
        smooth_zero _ _ h₀ h₁]
    ring
  · rw [hit_yes h,hit_no (ne_of_lt h),Nat.cast_sub h.le,Nat.cast_add]
    by_cases he : a+(j+1)=b
    · rw [hit_yes he]
      subst b
      simp only [Nat.cast_add,Nat.cast_one]
      rw [show (a:ℝ)+(j+1)-a-(j+u) = 1-u by ring,smooth_next _ _ (by linarith) (by linarith)]
      ring
    · have hg : (a:ℝ)+j+2 ≤ b := by exact_mod_cast (show a+j+2 ≤ b by omega)
      rw [hit_no he,smooth_pos k s (by linarith : 1 ≤ (b:ℝ)-a-(j+u))]
      ring

theorem slice_reverse (s : ℝ) {k j : ℕ} (hkj : k ≤ j) {u : ℝ} (h₀ : 0 ≤ u)
    {a b : ℕ} (hab : b < a) :
    slice k s u j a b = rounded k s ((b:ℝ)-a-(j+u)+k) := by
  unfold slice
  have he : (b:ℝ)+1 ≤ a := by exact_mod_cast hab
  have ht : (k:ℝ) ≤ j := by exact_mod_cast hkj
  rw [hit_yes hab,hit_no (by omega : ¬ a+j < b),hit_no (by omega : ¬ a+j=b),
      hit_no (by omega : ¬ a+(j+1)=b),Nat.sub_eq_zero_of_le (by omega : b ≤ a+j),
      Nat.cast_zero,smooth_neg k s (by linarith : (b:ℝ)-a-(j+u)+k ≤ -1)]
  ring

variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S : Finset P} {x y : P} {w : List P}

def readSlice (x y : P) (k : ℕ) (s u : ℝ) (j : ℕ) (w : List P) : ℝ :=
  slice k s u j (w.idxOf x) (w.idxOf y)

theorem slice_av (S : Finset P) (x y : P) (k : ℕ) (s u : ℝ) (j : ℕ) :
    av (orders S) (readSlice x y k s u j) =
    (1-s)*(delta S x y-(j+u)) + loss S x y j + u*(1-tail S x y j) +
    patch k u*mass S x y j + patch k (1-u)*mass S x y (j+1) - k*s*prob S y x := by
  unfold readSlice slice
  rw [av_sub,av_add,av_add,av_sub,av_sub,av_smul,av_smul,av_smul,av_smul,av_smul,
      av_sub,av_const (orders_nonempty _)]
  have hd : av (orders S) (fun w => (w.idxOf y:ℝ) - w.idxOf x) = delta S x y := by
    rw [delta,mean,mean,← av_sub]
    apply av_congr
    intro w _;unfold rank;ring
  rw [hd,loss,mass_av,mass_av]
  unfold area tail prob
  ring

theorem single_slice (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    {s u : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    (1-s)*s*(max (wait S x) (wait S y)-1/2) ≤ av (orders S) (readSlice x y 1 s u j) := by
  refine (one_wait hs ht (j+u-1) hx hy hxy).trans (le_of_eq (av_congr ?_))
  intro w hw
  have he := mt ((mem_orders.mp hw).inj hx).mp hxy
  unfold readSlice partialGap diff rank
  rcases lt_or_gt_of_ne he with h|h
  · rw [slice_forward 1 s h₀ h₁ j h,hit_yes h]
    change _ = roundOne _ _
    ring_nf
  · rw [slice_reverse s hj h₀ h,hit_no (not_lt.mpr h.le),Nat.cast_one]
    change _ = roundOne _ _
    ring_nf

end Balance
end
end
