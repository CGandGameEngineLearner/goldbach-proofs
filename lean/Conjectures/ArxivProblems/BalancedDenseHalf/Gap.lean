import Conjectures.ArxivProblems.BalancedDenseHalf.Extend
import Conjectures.ArxivProblems.BalancedDenseHalf.Chart370
import Conjectures.ArxivProblems.BalancedDenseHalf.Chart380
import Conjectures.ArxivProblems.BalancedDenseHalf.Chart385

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace Large
namespace Recipe

variable (r : Recipe)

structure Fits (p x u g : ℝ) : Prop where
  nonneg : 0 ≤ r.α
  limit : r.α ≤ 13/20
  gap : r.θ ≤ 0 ∨ 1/8 ≤ r.θ
  left : 1/2-p ≤ r.z (1-p-x)
  right : r.z (1-p-x) ≤ 1-p-x
  valid : r.Good p x x u g

theorem split_sound {p x : ℚ} (h : r.split p x = true) :
    1/2-(p:ℝ) ≤ r.z (1-p-x) ∧ r.z (1-p-x) ≤ 1-(p:ℝ)-x := by
  simp only [split, Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := And.intro ((Rat.cast_le (K := ℝ)).mpr h.1) ((Rat.cast_le (K := ℝ)).mpr h.2)
  simpa only [z,portion,apply_ite Rat.cast, Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat] using hh

theorem verify_sound {p a b i j l m : ℚ} (h : r.verify p a b i j l m = true)
    {x u g : ℝ} (hx : (a:ℝ) ≤ x) (hx' : x ≤ b) (hu : (i:ℝ) ≤ u) (hu' : u ≤ j)
    (hg : (l:ℝ) ≤ g) (hg' : g ≤ m) : r.Fits p x u g := by
  simp only [verify,both,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hn,hw⟩,hs⟩,⟨hl,hr⟩⟩,hv⟩
  have ha := r.split_sound hl
  have hb := r.split_sound hr
  constructor
  · unfold α; exact_mod_cast hn
  · simpa [α] using (Rat.cast_le (K := ℝ)).mpr hw
  · rcases hs with hl|hr
    · left; unfold θ; exact_mod_cast hl
    · right; simpa [θ] using (Rat.cast_le (K := ℝ)).mpr hr
  · unfold z at ha hb ⊢
    split_ifs at ha hb ⊢ <;> linarith
  · unfold z at ha hb ⊢
    split_ifs at ha hb ⊢ <;> linarith
  rcases hv with ⟨⟨⟨⟨h0000, h0001⟩, ⟨h0010, h0011⟩⟩, ⟨⟨h0100, h0101⟩, ⟨h0110, h0111⟩⟩⟩, ⟨⟨⟨h1000, h1001⟩, ⟨h1010, h1011⟩⟩, ⟨⟨h1100, h1101⟩, ⟨h1110, h1111⟩⟩⟩⟩
  exact r.mixG hg hg' (r.mixU hu hu' (r.diag hx hx'
      (r.vertex_sound h0000) (r.vertex_sound h1000) (r.vertex_sound h0100) (r.vertex_sound h1100)) (r.diag hx hx'
      (r.vertex_sound h0010) (r.vertex_sound h1010) (r.vertex_sound h0110) (r.vertex_sound h1110))) (r.mixU hu hu' (r.diag hx hx'
      (r.vertex_sound h0001) (r.vertex_sound h1001) (r.vertex_sound h0101) (r.vertex_sound h1101)) (r.diag hx hx'
      (r.vertex_sound h0011) (r.vertex_sound h1011) (r.vertex_sound h0111) (r.vertex_sound h1111)))

end Recipe

theorem Chart.sound {c : Chart} {p a b i j l m : ℚ} (h : Chart.valid p a b i j l m c = true)
    {x u g : ℝ} (hg0 : 2*g+u ≤ 3/2)
    (hx : (a:ℝ) ≤ x) (hx' : x ≤ b) (hu : (i:ℝ) ≤ u) (hu' : u ≤ j)
    (hg : (l:ℝ) ≤ g) (hg' : g ≤ m) : ∃ r : Recipe, r.Fits p x u g := by
  induction c generalizing a b i j l m with
  | empty =>
    simp only [valid,decide_eq_true_eq] at h
    have ha : 3/2 < 2*(l:ℝ)+i := by simpa using (Rat.cast_lt (K := ℝ)).mpr h
    linarith
  | solve r => exact ⟨r,r.verify_sound (by simpa only [valid] using h) hx hx' hu hu' hg hg'⟩
  | cutX c d ih ic =>
    simp only [valid,Bool.and_eq_true] at h
    rcases le_total x (((a+b)/2 : ℚ):ℝ) with hmid|hmid
    · exact ih h.1 hx hmid hu hu' hg hg'
    · exact ic h.2 hmid hx' hu hu' hg hg'
  | cutU c d ih ic =>
    simp only [valid,Bool.and_eq_true] at h
    rcases le_total u (((i+j)/2 : ℚ):ℝ) with hmid|hmid
    · exact ih h.1 hx hx' hu hmid hg hg'
    · exact ic h.2 hx hx' hmid hu' hg hg'
  | cutG c d ih ic =>
    simp only [valid,Bool.and_eq_true] at h
    rcases le_total g (((l+m)/2 : ℚ):ℝ) with hmid|hmid
    · exact ih h.1 hx hx' hu hu' hg hmid
    · exact ic h.2 hx hx' hu hu' hmid hg'

def Eligible (p x : ℝ) : Prop :=
  (p = 77/200 ∧ 7/20 ≤ x) ∨ (p = 19/50 ∧ 43/100 ≤ x) ∨ (p = 37/100 ∧ 11/25 ≤ x)

theorem choose {p x u g : ℝ} (hp : Eligible p x) (hx : x ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hg0 : 2*g+u ≤ 3/2) : ∃ r : Recipe, r.Fits p x u g := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have hv := Chart.sound ch385_ok hg0 (x := x) (by norm_num; exact h)
      (by norm_num; exact hx) (by simpa using hu) (by simpa using hu')
      (by simpa using hg) (by norm_num; exact hg')
    simpa using hv
  · have hv := Chart.sound ch380_ok hg0 (x := x) (by norm_num; exact h)
      (by norm_num; exact hx) (by simpa using hu) (by simpa using hu')
      (by simpa using hg) (by norm_num; exact hg')
    simpa using hv
  · have hv := Chart.sound ch370_ok hg0 (x := x) (by norm_num; exact h)
      (by norm_num; exact hx) (by simpa using hu) (by simpa using hu')
      (by simpa using hg) (by norm_num; exact hg')
    simpa using hv

end Large
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace Large

def Trial (p x h e u g : ℝ) : Prop :=
  ∀ z : ℝ, 1/2-p ≤ z → z ≤ h → (1/2-z)*z*u+z^2*g ≤ target →
    target-x*(1/2-x)+(z-(1/2-p))*z*u+(h^2-z^2)*g < e

def Gains (x e W : ℝ) : Prop :=
  45/23*e-156/575*x^2 ≤ W ∧ 8*e^2 ≤ (W+e)*x^2

def margin (x e W : ℝ) := 4*target-x*(1-x)-e+W

def Curve (v h H u a : ℝ) : Prop :=
  let q := (1-a)*u*h
  let A := v-(2*a-1)*H
  let D := q^2/4+a*q*h+a^2*H
  ∀ t : ℝ, t ≤ 1/2 → 0 ≤ A-D+(q/2-2*A)*t+delta*t^2

theorem Gains.line {x e W : ℝ} (h : Gains x e W) (hx : 0 < x) (t : ℝ) :
    (16*t-1)*e-8*t^2*x^2 ≤ W := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  linarith only [h.2, sq_nonneg (e-t*x^2)]

namespace Recipe

variable {p x e W u g : ℝ} {r : Recipe}

theorem Fits.lower (h : r.Fits p x u g)
    (ht : Trial p x (1-p-x) e u g) : r.emin p x x u g < e := by
  have hc := h.valid.1
  unfold cheap at hc
  have he := ht _ h.left h.right (by dsimp only at hc; linarith)
  unfold emin inc
  dsimp only
  linarith

theorem Fits.possible (h : r.Fits p x u g) (ht : Trial p x (1-p-x) e u g)
    (he : e ≤ x^2/4) : r.impossible = false := by
  by_contra! hn
  have hs : r.impossible = true := by cases hb : r.impossible <;> simp_all only [Bool.false_eq_true, not_true_eq_false]
  have hz := h.valid.2 0 (by norm_num)
  simp only [cond,hs,ite_true] at hz
  linarith [h.lower ht]

theorem Fits.value_le (h : r.Fits p x u g) (hx : 0 < x) (ht : Trial p x (1-p-x) e u g)
    (hw : Gains x e W) : r.value p x x u g ≤ margin x e W := by
  have hl := h.lower ht
  have hh := hw.1
  unfold value factor margin
  split
  · unfold emin at hl
    unfold target at hl ⊢
    linarith [sq_nonneg (57*x-25)]
  split
  · linarith
  rename_i hneg hn
  have hk : 1/8 ≤ r.θ := h.gap.resolve_left (by
    unfold θ
    exact_mod_cast (not_le.mpr (lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hn))))
  linarith only [hw.line hx r.θ,mul_nonneg (show 0 ≤ 16*r.θ-2 by linarith) (sub_nonneg.mpr hl.le)]

theorem Fits.curve (h : r.Fits p x u g) (hx : 0 < x) (ht : Trial p x (1-p-x) e u g)
    (he : e ≤ x^2/4) (hw : Gains x e W) :
    Curve (margin x e W) (1-p-x) (g*(1-p-x)^2) u r.α := by
  intro t htilt
  have hz := h.valid.2 t htilt
  simp only [cond,h.possible ht he,Bool.false_eq_true,ite_false] at hz
  have hv := h.value_le hx ht hw
  linarith only [hz,mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1-2*t by linarith)]

end Recipe

theorem parameter {p x h e W u g : ℝ} (hp : Eligible p x) (hx : x ≤ 1/2)
    (hh : h = 1-p-x) (hu : 0 ≤ u) (hu' : u ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hg0 : 2*g+u ≤ 3/2) (he : e ≤ x^2/4) (ht : Trial p x h e u g)
    (hw : Gains x e W) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 13/20 ∧ Curve (margin x e W) h (g*h^2) u a := by
  obtain ⟨r,hr⟩ := choose hp hx hu hu' hg hg' hg0
  have hx0 : 0 < x := by rcases hp with h|h|h <;> linarith [h.2]
  subst h
  exact ⟨r.α,hr.nonneg,hr.limit,hr.curve hx0 ht he hw⟩

end Large
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace Large

def deduction (q h H a : ℝ) := q^2/4+a*q*h+a^2*H
def diff (v q h H a k w : ℝ) :=
  (1-k^2)*(v+H)+delta*k^2+k*q*w/2-deduction q h H a*w^2-2*H*a*w*(1-k)

variable {v q h H u a k w : ℝ}

theorem Curve.far (hc : Curve v h H u a) (hk : -1 < k) (hk' : k ≤ 1) :
    0 ≤ diff v ((1-a)*u*h) h H a k (1+k) := by
  have hpos : 0 < 1+k := by linarith
  have ht := hc (k/(1+k)) ((div_le_iff₀ hpos).mpr (by linarith))
  have hb := mul_nonneg ht (sq_nonneg (1+k))
  unfold diff deduction
  convert hb using 1
  field_simp
  ring

theorem Curve.near (hc : Curve v h H u a) (hh : 0 ≤ h) (hH : 0 ≤ H)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : -1 ≤ k) (hk' : k ≤ 1) :
    0 ≤ diff v ((1-a)*u*h) h H a k 0 := by
  have ht := hc 0 (by norm_num)
  have hd : 0 ≤ deduction ((1-a)*u*h) h H a := by
    unfold deduction
    have := sub_nonneg.mpr ha'
    positivity
  have h0 : 0 ≤ v+H := by
    unfold deduction at hd
    linarith [mul_nonneg ha hH]
  have hl : 0 ≤ 1-k^2 := by nlinarith
  unfold diff
  linarith only [mul_nonneg hl h0, mul_nonneg deltaPos.le (sq_nonneg k)]

theorem Curve.middle (hc : Curve v h H u a) (hh : 0 ≤ h) (hH : 0 ≤ H)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : -1 ≤ k) (hk' : k ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1+k) :
    0 ≤ diff v ((1-a)*u*h) h H a k w := by
  have hn := hc.near hh hH hu ha ha' hk hk'
  rcases hk.eq_or_lt with he|hl
  · rw [show w = 0 by linarith]
    exact hn
  have hf := hc.far hl hk'
  have hd : 0 ≤ deduction ((1-a)*u*h) h H a := by
    unfold deduction
    have := sub_nonneg.mpr ha'
    positivity
  have hv : 0 < 1+k := by linarith
  apply between hw hw' hv hn hf
  unfold diff
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg hv.le hw) (mul_nonneg (sub_nonneg.mpr hw') hd) using 1
  ring

def debit (k w : ℝ) := min ((k-1)*w) ((k+1)*w)

def raw (x e W p h H u a k w s z : ℝ) :=
  (1-k^2)*(x*(1-x)+e-W)+(k-z)*z-p*h*u*(1-a)*w*s+
     H*(-(1-k^2)+(a*w)^2-2*a*debit k w)

theorem Curve.forward {x e W p s z : ℝ} (hc : Curve (margin x e W) h H u a)
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : -1 ≤ k) (hk' : k ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1+k) (hz : z = p*s+h*a*w) :
    raw x e W p h H u a k w s z ≤ 4*target := by
  have hd := hc.middle hh hH hu ha ha' hk hk' hw hw'
  unfold diff margin delta deduction at hd
  unfold raw debit
  rw [min_eq_left (by linarith : (k-1)*w ≤ (k+1)*w)]
  subst z
  linarith only [hd,sq_nonneg (2*(p*s+h*a*w)-k+(1-a)*u*h*w)]

theorem Curve.bound {x e W p s z : ℝ} (hc : Curve (margin x e W) h H u a)
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : -1 ≤ k) (hk' : k ≤ 1)
    (hw : k-1 ≤ w) (hw' : w ≤ 1+k) (hz : z = p*s+h*a*w) :
    raw x e W p h H u a k w s z ≤ 4*target := by
  rcases le_total 0 w with hw0|hw0
  · exact hc.forward hh hH hu ha ha' hk hk' hw0 hw' hz
  have ht := hc.forward (s := -s) (z := -z) (k := -k) (w := -w) (p := p)
      hh hH hu ha ha' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hd : debit (-k) (-w) = debit k w := by
    unfold debit
    rw [min_comm]
    congr 1 <;> ring
  unfold raw at ht ⊢
  rw [hd] at ht
  linarith only [ht]

end Large
end

end BDH
