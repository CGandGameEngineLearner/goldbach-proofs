import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartTriRows

/- Chord -/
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

def chord (t x y : ℝ) := (1-t)*x+t*y

structure Rising (f : ℝ → ℝ) : Prop where
  pos : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ f x
  mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f x ≤ f y
  line : ∀ {x y t : ℝ}, 0 ≤ x → x ≤ y → 0 ≤ t → t ≤ 1 →
    f (chord t x y) ≤ chord t (f x) (f y)

variable {f g : ℝ → ℝ} {x y t : ℝ}

theorem chord_pos (hx : 0 ≤ x) (hy : x ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ chord t x y :=
  (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx) (mul_nonneg ht (hx.trans hy)))

theorem chord_mono {x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (ht : 0 ≤ t) (ht' : t ≤ 1) :
    chord t x y ≤ chord t x' y' :=
  (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hy ht))

theorem by_chord (hx : x ≤ t) (hy : t ≤ y) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ t = chord r x y := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by unfold chord;linarith⟩
  have hp := sub_pos.mpr h
  refine ⟨(t-x)/(y-x),div_nonneg (sub_nonneg.mpr hx) hp.le,(div_le_one hp).mpr ?_,?_⟩
  · linarith
  · unfold chord;field_simp;ring

theorem Rising.const {a : ℝ} (ha : 0 ≤ a) : Rising (fun _ => a) :=
  ⟨fun _ => ha,fun _ _ => le_rfl,fun _ _ _ _ => le_of_eq (by unfold chord;ring)⟩

theorem Rising.id : Rising (fun x => x) :=
  ⟨fun h => h,fun _ h => h,fun _ _ _ _ => le_rfl⟩

theorem Rising.add (h : Rising f) (k : Rising g) : Rising (fun x => f x + g x) := by
  refine ⟨fun hx => add_nonneg (h.pos hx) (k.pos hx),fun hx hy =>
    (add_le_add (h.mono hx hy) (k.mono hx hy)),?_⟩
  intro x y t hx hy ht ht'
  refine (add_le_add (h.line hx hy ht ht') (k.line hx hy ht ht')).trans (le_of_eq ?_)
  unfold chord;ring

theorem Rising.mul (h : Rising f) (k : Rising g) : Rising (fun x => f x * g x) := by
  refine ⟨fun hx => mul_nonneg (h.pos hx) (k.pos hx),fun hx hy =>
    mul_le_mul (h.mono hx hy) (k.mono hx hy) (k.pos hx) (h.pos (hx.trans hy)),?_⟩
  intro x y t hx hy ht ht'
  refine (mul_le_mul (h.line hx hy ht ht') (k.line hx hy ht ht')
    (k.pos (chord_pos hx hy ht ht')) ((h.pos (chord_pos hx hy ht ht')).trans
      (h.line hx hy ht ht'))).trans ?_
  unfold chord
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (mul_nonneg (sub_nonneg.mpr (h.mono hx hy)) (sub_nonneg.mpr (k.mono hx hy)))]

theorem Rising.pow (h : Rising f) (n : ℕ) : Rising (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact const zero_le_one
  | succ n ih => simp only [pow_succ];exact ih.mul h

def surplus (n : ℕ) (v : ℝ) := (1+v)^n - 1 - n*v

theorem surplus_rising (n : ℕ) : Rising (surplus n) := by
  induction n with
  | zero =>
    rw [show surplus 0 = fun _ => (0:ℝ) by funext x;simp [surplus]]
    exact Rising.const le_rfl
  | succ n ih =>
    have he : surplus (n+1) = fun x => surplus n x*(1+x)+n*x^2 := by
      funext x;unfold surplus;rw [pow_succ,Nat.cast_succ];ring
    rw [he]
    exact (ih.mul ((Rising.const zero_le_one).add Rising.id)).add
      ((Rising.const (Nat.cast_nonneg _)).mul (Rising.id.pow 2))

theorem Gauge.charge_rising {k n : ℕ} {s c u : ℝ} (h : Gauge k s c n u) :
    Rising (charge k s c n u) := by
  obtain ⟨hp,hs,hc,h₆,hk⟩ := h.core
  have hu := h.lo
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.one
  have ha : 0 ≤ 1+u-c := by linarith
  have hb : 0 ≤ 1+u+2*c+n-k*s := by
    rcases hk with rfl|rfl <;> norm_num <;> linarith
  have hd : 0 ≤ (1+u)*n-(k-1:ℝ)*s*(n+u) := by
    rcases hk with rfl|rfl <;> norm_num
    · positivity
    · linarith only [hn,hu,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)+u),
        mul_le_mul_of_nonneg_left hn hu]
  have he : charge k s c n u = fun v =>
      (1+(1+u-c)*v)*surplus n v +
      (1+(1+u+2*c+n-k*s)*v+((1+u)*n-(k-1:ℝ)*s*(n+u))*v^2) +
      ((u-c+Balance.patch k u)+Balance.patch k (1-u)*(1+v))*v^2*(1+v)^n := by
    funext v;unfold charge surplus;ring
  rw [he]
  have a := Rising.const zero_le_one
  have v := Rising.id
  exact (((a.add ((Rising.const ha).mul v)).mul (surplus_rising n)).add
    ((a.add ((Rising.const hb).mul v)).add ((Rising.const hd).mul (v.pow 2)))).add
    ((((Rising.const h.patch).add ((Rising.const
      (patch_pos k (show 1-u ≤ 1 by linarith))).mul (a.add v))).mul (v.pow 2)).mul ((a.add v).pow n))

end Balance
end
end

/- RowPrice -/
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

def Row.gain (v : Row) (m : ℝ) := 13*m/4 - v.rest
def Row.g2 (v : Row) (m : ℝ) := (v.two:ℝ)-v.rest+2*m
def Row.g3 (v : Row) (m : ℝ) := (v.three:ℝ)-v.rest+m
def Row.value (v : Row) (m l : ℝ) :=
  (v.one:ℝ)-v.rest+3*m + v.g2 m*(1+1/l) + v.g3 m*(1+1/l)^2 +
  ((v.neg:ℝ)-v.rest+4*m-3*v.gain m)*l + m*l^2

structure Row.Admissible (v : Row) (m a b : ℝ) : Prop where
  left : 0 < a
  pos : 0 ≤ m
  gain : 0 ≤ v.gain m
  two : 0 ≤ v.g2 m
  three : 0 ≤ v.g3 m
  low : v.value m a ≤ 0
  high : v.value m b ≤ 0

variable {a b t l m : ℝ} {v : Row}

theorem chord_square (a b : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (chord t a b)^2 ≤ chord t (a^2) (b^2) := by
  unfold chord
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]

theorem chord_inv (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : 0 < chord t a b) : 1/(chord t a b) ≤ chord t (1/a) (1/b) := by
  rw [div_le_iff₀ hl]
  unfold chord
  field_simp
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]

theorem Row.Admissible.total (h : v.Admissible m a b) (ha : a ≤ l) (hb : l ≤ b) :
    v.value m l ≤ 0 := by
  obtain ⟨t,ht,hu,he⟩ := by_chord ha hb
  have hl := h.left.trans_le ha
  have he₁ := chord_inv h.left (hl.trans_le hb) ht hu (by rwa [← he])
  rw [← he] at he₁
  have he₂ : 1+1/l ≤ chord t (1+1/a) (1+1/b) := by
    unfold chord at *;linarith only [he₁]
  have he₃ := (pow_le_pow_left₀ (by positivity) he₂ 2).trans (chord_square _ _ ht hu)
  have he₄ := chord_square a b ht hu
  rw [← he] at he₄
  have hn := chord_mono h.low h.high ht hu
  have h₂ := mul_le_mul_of_nonneg_left he₂ h.two
  have h₃ := mul_le_mul_of_nonneg_left he₃ h.three
  have h₄ := mul_le_mul_of_nonneg_left he₄ h.pos
  have h₅ := congrArg (fun x => ((v.neg:ℝ)-v.rest+4*m-3*v.gain m)*x) he
  unfold Row.value chord at hn
  unfold chord at h₂ h₃ h₄ h₅
  unfold Row.value
  linarith only [hn,h₂,h₃,h₄,h₅]

theorem abL : abLeft.Admissible 4 1 (7/4) := by
  constructor <;> norm_num [abLeft,Row.value,Row.gain,Row.g2,Row.g3]

theorem abR : abRight.Admissible 4 1 (9/4) := by
  constructor <;> norm_num [abRight,Row.value,Row.gain,Row.g2,Row.g3]

theorem acL : acLeft.Admissible 16 1 (7/4) := by
  constructor <;> norm_num [acLeft,Row.value,Row.gain,Row.g2,Row.g3]

theorem acR : acRight.Admissible 16 (9/4) (7/2) := by
  constructor <;> norm_num [acRight,Row.value,Row.gain,Row.g2,Row.g3]

theorem eeL : eeRow.Admissible 5 (7/4) (12/5) := by
  constructor <;> norm_num [eeRow,Row.value,Row.gain,Row.g2,Row.g3]

end Balance
end
end

/- RowEstimate -/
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

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y z : P}
  {a b m : ℝ} {v w : Row}

theorem Opposed.first_four (h : Opposed S x y) :
    mass S x y 1 + mass S x y 2 + mass S x y 3 + tail S x y 3 = 1 - prob S y x ∧
    4*(1-prob S y x) - 3*mass S x y 1 - 2*mass S x y 2 - mass S x y 3 -
      prob S y x*scale S x y ≤ delta S x y := by
  have ht := tail_zero S x y
  rw [tail_add S x y 0,tail_add S x y 1,tail_add S x y 2] at ht
  have he := area_zero S x y
  rw [area_add S x y 0,area_add S x y 1,area_add S x y 2,area_add S x y 3] at he
  norm_num at he ht
  constructor
  · linarith only [ht,h.complement]
  · linarith only [he,ht,h.complement,h.minority_area,area_nonneg S x y 4,
      tail_zero S x y,tail_add S x y 1,tail_add S x y 2]

theorem Opposed.row_bound (o : Opposed S x y) (hv : v.Admissible m a b)
    (hl : a ≤ scale S x y) (hu : scale S x y ≤ b) :
    v.expected S x y ≤ m*(delta S x y-3/4) := by
  have ht := mul_le_mul_of_nonneg_left (hv.total hl hu) o.contact.le
  have hc := congrArg (fun q => ((v.neg:ℝ)-v.rest+4*m-3*v.gain m)*q) o.identity
  have hk := congrArg (fun q => m*q*scale S x y) o.identity
  have h₂ := mul_le_mul_of_nonneg_left o.second_bound hv.two
  have h₃ := mul_le_mul_of_nonneg_left (o.maj 2) hv.three
  have hp := mul_nonpos_of_nonneg_of_nonpos hv.gain
    (show 3*prob S y x - 1 ≤ 0 by linarith only [o.small])
  have hs := mul_le_mul_of_nonneg_left o.first_four.2 hv.pos
  have hf := congrArg (fun q => (v.rest:ℝ)*q) o.first_four.1
  rw [expected_expand v o.fwd.left (fun e => o.fwd.free e.le)]
  unfold Row.value at ht
  unfold Row.gain Row.g2 Row.g3 at *
  rw [show (2:ℕ)+1 = 3 by rfl] at h₃
  linarith only [ht,hc,hk,h₂,h₃,hp,hs,hf]

theorem Row.expected_dual (v : Row) (hx : x ∈ S) (hy : y ∈ S) :
    Row.expected (P := Pᵒᵈ) v S y x = v.expected S x y := by
  apply (av_dual S (fun w => (v.read (w.idxOf y) (w.idxOf x):ℝ))).trans
  apply av_congr
  intro u hu
  have he := idx_reverse (mem_orders.mp hu) hx
  have hf := idx_reverse (mem_orders.mp hu) hy
  unfold read
  split_ifs <;> first | rfl | omega

omit [DecidableEq P] in
theorem FreePair.revDual (h : FreePair S x y) : FreePair (P := Pᵒᵈ) S y x :=
  ⟨⟨h.f.right,h.f.left,h.f.free⟩,⟨h.f.left,h.f.right,h.g.free⟩⟩

theorem Independent.reverse_table (h : Independent S x y z) (hw : Seg.checked v w) :
    0 ≤ w.expected S x y + v.expected S y z := by
  have h₁ : Independent (P := Pᵒᵈ) S z y x := ⟨h.yz.revDual,h.xz.revDual,h.xy.revDual⟩
  have hh := h₁.table hw
  rw [Row.expected_dual v h.yz.f.left h.yz.f.right,
      Row.expected_dual w h.xy.f.left h.xy.f.right,add_comm] at hh
  exact hh

theorem Independent.by_rows (h : Independent S x y z) (hm : 0 < m)
    (hw : Seg.checked v w ∨ Seg.checked w v)
    (h₁ : v.expected S x y ≤ m*(delta S x y-3/4))
    (h₂ : w.expected S y z ≤ m*(delta S y z-3/4)) :
    3/2 ≤ delta S x z := by
  have he := hw.elim h.table h.reverse_table
  apply le_of_mul_le_mul_left _ hm
  unfold delta at *
  linarith only [he,h₁,h₂]

end Balance
end
end

/- Window -/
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

def pay (k : ℕ) (s c : ℝ) (n : ℕ) (u B η z : ℝ) :=
  3*((1-s)*(n+1+u-B-η*z) + requireCost k s c z - 2*c)

def slope (k : ℕ) (s c : ℝ) := if k = 1 then (1-s)*s else c

def arcPrice (r : ℕ) (v : ℝ) :=
  if r = 0 then 1+5/2*v+2*v^2 else (1+v)^r
def arcGain (r : ℕ) (y : ℝ) :=
  if r = 0 then 3*(5/2-y) else 3*(r-y)

variable {f : ℝ → ℝ} {B η z a b v l p d : ℝ}
    {k r n : ℕ} {s c u : ℝ}

theorem Rising.window (h : Rising f) (h₀ : 0 ≤ a) (hl : a ≤ v) (hu : v ≤ b) {g : ℝ}
    (ha : f a ≤ g*a) (hb : f b ≤ g*b) : f v ≤ g*v := by
  obtain ⟨t,ht,ht',he⟩ := by_chord hl hu
  rw [he]
  refine (h.line h₀ (hl.trans hu) ht ht').trans
    ((chord_mono ha hb ht ht').trans (le_of_eq ?_))
  unfold chord;ring

theorem price_rising (r : ℕ) : Rising (arcPrice r) := by
  have a := Rising.const zero_le_one
  have x := Rising.id
  unfold arcPrice
  by_cases h : r = 0
  · simp only [h,ite_true]
    exact (a.add ((Rising.const (by norm_num : (0:ℝ) ≤ 5/2)).mul x)).add
      ((Rising.const (by norm_num : (0:ℝ) ≤ 2)).mul (x.pow 2))
  · simp only [h,ite_false]
    exact (a.add x).pow r

theorem Rates.arc (h : Rates p l d) {y : ℝ}
    (hc : arcPrice r (1/l) ≤ arcGain r y * (1/l)) : y ≤ d := by
  have hl := zero_lt_one.trans_le h.one
  unfold arcPrice arcGain at hc
  split at hc
  · refine le_trans ?_ h.short
    refine le_trans ?_ (show 5/2 - (1/3)*(l+5/2+2/l) ≤ 5/2-p*(l+5/2+2/l) from
      sub_le_sub_left (mul_le_mul_of_nonneg_right h.hi.le (by positivity)) _)
    field_simp at hc ⊢
    linarith only [hc]
  · refine le_trans ?_ (h.long r)
    have hf := mul_le_mul_of_nonneg_right h.hi.le
      (show 0 ≤ l*(1+1/l)^r by positivity)
    rw [← mul_div_assoc, mul_one,le_div_iff₀ hl] at hc
    linarith only [hc,hf]

theorem pay_step {z' : ℝ} (hg : (1-s)*η ≤ slope k s c) (hz : z ≤ z') :
    pay k s c n u B η z ≤ pay k s c n u B η z' := by
  unfold pay requireCost
  unfold slope at hg
  split at hg <;> rename_i h
  · rw [ite_eq_left h,ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hz)]
  · rw [ite_eq_right h,ite_eq_right h]
    linarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hz)]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

theorem Opposed.paid (o : Opposed S x y) (g : Gauge k s c n u)
    (h : charge k s c n u (1/scale S x y) ≤
      pay k s c n u B η (measureWait k (wait S x) (wait S y)) * (1/scale S x y)) :
    B + η * measureWait k (wait S x) (wait S y) ≤ delta S x y := by
  have hv := one_div_pos.mpr o.positive
  have h₁ := o.charge_bound g
  have h₂ := mul_le_mul_of_nonneg_right o.small.le (g.charge_rising.pos hv.le)
  have h₃ := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1/3 by norm_num)
  have hp : 0 < 1-s := by linarith only [g.core.2.1]
  apply le_of_mul_le_mul_left _ (mul_pos hp hv)
  unfold pay at h₃
  dsimp only at h₁
  linarith only [h₁,h₂,h₃]

theorem Opposed.cover (o : Opposed S x y) (g : Gauge k s c n u)
    (hs : 0 ≤ η) (hg : (1-s)*η ≤ slope k s c)
    (h₀ : 0 ≤ a) (hl : a ≤ 1/scale S x y) (hu : 1/scale S x y ≤ b)
    (hz : z ≤ measureWait k (wait S x) (wait S y) ∨
      ∃ r : ℕ, arcPrice r a ≤ arcGain r (B+η*z)*a ∧ arcPrice r b ≤ arcGain r (B+η*z)*b)
    (ha : charge k s c n u a ≤ pay k s c n u B η z * a)
    (hb : charge k s c n u b ≤ pay k s c n u B η z * b) :
    B + η * measureWait k (wait S x) (wait S y) ≤ delta S x y := by
  rcases le_total z (measureWait k (wait S x) (wait S y)) with he|he
  · exact o.paid g ((g.charge_rising.window h₀ hl hu ha hb).trans
      (mul_le_mul_of_nonneg_right (pay_step hg he) (h₀.trans hl)))
  · rcases hz with hh|⟨r,h₁,h₂⟩
    · exact o.paid g ((g.charge_rising.window h₀ hl hu ha hb).trans
        (mul_le_mul_of_nonneg_right (pay_step hg hh) (h₀.trans hl)))
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hs)).trans
        (o.prof.arc ((price_rising r).window h₀ hl hu h₁ h₂))

end Balance
end
end

/- TripleGap -/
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

namespace Rates
variable {p l d : ℝ}

theorem on_interval (h : Rates p l d) {a b t : ℝ} (ha : a ≤ l) (hb : l ≤ b) (hp : 0 < a)
    (r : ℕ) (hl : arcPrice r (1/b) ≤ arcGain r t * (1/b))
    (hu : arcPrice r (1/a) ≤ arcGain r t * (1/a)) : t ≤ d := by
  have h₁ := hp.trans_le ha
  have h₂ := h₁.trans_le hb
  exact h.arc ((price_rising r).window (by positivity)
    (one_div_le_one_div_of_le h₁ hb) (one_div_le_one_div_of_le hp ha) hl hu)

theorem wide (h : Rates p l d) (hl : 12/5 ≤ l) : 0.77 ≤ d := by
  rcases le_total l 3 with he|he
  · exact h.on_interval hl he (by norm_num) 4 (by norm_num [arcPrice,arcGain])
      (by norm_num [arcPrice,arcGain])
  · linarith only [he,h.linear]

theorem mid (h : Rates p l d) (hl : 7/4 ≤ l) : 0.73 ≤ d := by
  rcases le_total l (9/4) with he|he
  · exact h.on_interval hl he (by norm_num) 3 (by norm_num [arcPrice,arcGain])
      (by norm_num [arcPrice,arcGain])
  rcases le_total l (12/5) with hu|hu
  · exact h.on_interval he hu (by norm_num) 4 (by norm_num [arcPrice,arcGain])
      (by norm_num [arcPrice,arcGain])
  · linarith only [h.wide hu]

end Rates

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P}
  {x y z : P}

theorem delta_add (S : Finset P) (x y z : P) : delta S x y + delta S y z = delta S x z := by
  unfold delta;ring

theorem Independent.estimate (h : Independent S x y z)
    (f : Opposed S x y) (g : Opposed S y z) : 3/2 ≤ delta S x z := by
  have eq := delta_add S x y z
  rcases le_total (7/2) (scale S x y) with hf|hf
  · linarith only [eq,g.prof.strict,f.prof.linear,hf]
  rcases le_total (7/2) (scale S y z) with hg|hg
  · linarith only [eq,f.prof.strict,g.prof.linear,hg]
  rcases le_total (scale S x y) (7/4) with ha|ha
  · rcases le_total (scale S y z) (9/4) with hb|hb
    · exact h.by_rows (by norm_num : (0:ℝ)<4) (Or.inl (Or.inl ⟨rfl,rfl⟩))
        (f.row_bound abL f.one ha) (g.row_bound abR g.one hb)
    · exact h.by_rows (by norm_num : (0:ℝ)<16) (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
        (f.row_bound acL f.one ha) (g.row_bound acR hb hg)
  rcases le_total (scale S y z) (7/4) with hb|hb
  · rcases le_total (scale S x y) (9/4) with hc|hc
    · exact h.by_rows (by norm_num : (0:ℝ)<4) (Or.inr (Or.inl ⟨rfl,rfl⟩))
        (f.row_bound abR f.one hc) (g.row_bound abL g.one hb)
    · exact h.by_rows (by norm_num : (0:ℝ)<16) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
        (f.row_bound acR hc hf) (g.row_bound acL g.one hb)
  rcases le_total (12/5) (scale S x y) with hx|hx
  · linarith only [eq,f.prof.wide hx,g.prof.mid hb]
  rcases le_total (12/5) (scale S y z) with hy|hy
  · linarith only [eq,f.prof.mid ha,g.prof.wide hy]
  exact h.by_rows (by norm_num : (0:ℝ)<5) (Or.inl (Or.inr (Or.inr ⟨rfl,rfl⟩)))
    (f.row_bound eeL ha hx) (g.row_bound eeL hb hy)

theorem separated.either_pair (h : separated S) (hx : x ∈ S) (hy : y ∈ S)
    (hl : mean S x < mean S y) : x < y ∨ Opposed S x y :=
  compare_pair hx hy (fun e => hl.ne (congrArg _ e)) (h.ordered hx hy hl)

theorem separated.triple (h : separated S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hl : mean S x < mean S y) (hr : mean S y < mean S z) (hn : ¬x ≤ z) :
    3/2 ≤ delta S x z := by
  rcases h.either_pair hx hy hl with he|he
  · linarith only [delta_add S x y z,mean_strict hx hy he,
      show 2/3 < delta S y z from by unfold delta;linarith only [h.step hy hz hr]]
  rcases h.either_pair hy hz hr with hf|hf
  · linarith only [delta_add S x y z,he.prof.strict,mean_strict hy hz hf]
  have hg := (h.either_pair hx hz (hl.trans hr)).resolve_left (fun h₁ => hn h₁.le)
  exact (show Independent S x y z from ⟨⟨he.fwd,he.rev⟩,⟨hg.fwd,hg.rev⟩,⟨hf.fwd,hf.rev⟩⟩).estimate he hf

end Balance
end
end

/- WindowCheck -/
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

namespace Balance

structure Band where
  k : ℕ
  rate : ℚ
  level : ℚ
  start : ℚ

structure Pane where
  stop : ℕ
  n : ℕ
  fraction : ℕ
  complement : ℕ
  gain : ℕ
  root : ℕ
  arc : ℕ
  cut : ℕ

namespace Pane

def s (p : Pane) : ℚ := p.complement / 10000
def c (p : Pane) : ℚ := p.gain / 10000000
def u (p : Pane) : ℚ := p.fraction / 100
def a (p : Pane) : ℚ := 1000 / p.stop
def w (p : Pane) : ℚ := p.root / 1000000
def z (p : Pane) : ℚ := p.cut / 10000
def fixQ (k : ℕ) (x : ℚ) :=
  if k = 1 then max (1/2-x) 0 ^ 2/2 else (1-x)^3/6

def feeQ (p : Pane) (k : ℕ) (v : ℚ) :=
  (1+(1+p.u-p.c)*v+(p.u-p.c+fixQ k p.u+fixQ k (1-p.u)*(1+v))*v^2)*(1+v)^p.n +
  (3*p.c-k*p.s)*v + (p.c*p.n-(k-1:ℚ)*p.s*(p.n+p.u))*v^2

def payQ (p : Pane) (L : Band) :=
  3*((1-p.s)*(p.n+1+p.u-L.level-L.rate*p.z) +
     (if L.k = 1 then (1-p.s)*p.s*(p.z-1/2) else p.c*p.z) - 2*p.c)

abbrev arcQ (r : ℕ) (v y : ℚ) :=
  (if r = 0 then 1+5/2*v+2*v^2 else (1+v)^r) ≤
  (if r = 0 then 3*(5/2-y) else 3*(r-y))*v

def verify (p : Pane) (L : Band) (b : ℚ) : Bool :=
  let y := L.level + L.rate*p.z
  decide (1 ≤ p.n ∧ 0 ≤ p.u ∧ p.u ≤ 1 ∧ 0 < p.s ∧ p.s ≤ 1/2 ∧ 0 ≤ p.a ∧
    0 ≤ L.rate ∧ (1-p.s)*L.rate ≤ (if L.k = 1 then (1-p.s)*p.s else p.c) ∧
    ((L.k = 1 ∧ p.c = 0) ∨ (L.k = 2 ∧ 0 ≤ p.c ∧ p.c ≤ 1/6 ∧
      0 ≤ p.w ∧ 2*p.s ≤ p.w^2 ∧ p.c ≤ p.s*(1-2*p.w/3))) ∧
    (p.z ≤ L.start ∨ (arcQ (p.arc-1) p.a y ∧ arcQ (p.arc-1) b y)) ∧
    p.feeQ L.k p.a ≤ p.payQ L*p.a ∧ p.feeQ L.k b ≤ p.payQ L*b)

def coverQ (L : Band) : List Pane → ℚ → Bool
  | [], b => decide (b ≤ 1/60)
  | p::ps, b => p.verify L b && coverQ L ps p.a

theorem fixQ_cast (k : ℕ) (t : ℚ) : (fixQ k t:ℝ) = patch k t := by
  unfold fixQ patch rise
  split <;> push_cast <;> rfl

theorem fee_cast (p : Pane) (k : ℕ) (t : ℚ) :
    (p.feeQ k t:ℝ) = charge k p.s p.c p.n p.u t := by
  unfold feeQ charge
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat,fixQ_cast]

theorem pay_cast (p : Pane) (L : Band) :
    (p.payQ L:ℝ) = pay L.k p.s p.c p.n p.u L.level L.rate p.z := by
  unfold payQ pay requireCost
  split <;> push_cast <;> rfl

theorem arcQ_cast (r : ℕ) (v y : ℚ) :
    arcQ r v y ↔ arcPrice r v ≤ arcGain r y * (v:ℝ) := by
  rw [arcQ,← Rat.cast_le (K := ℝ)]
  unfold arcPrice arcGain
  split <;> push_cast <;> rfl

end Pane
end Balance
end
