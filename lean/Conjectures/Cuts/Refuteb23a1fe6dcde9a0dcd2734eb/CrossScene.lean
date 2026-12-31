import Mathlib
import Conjectures.Erdos.P89.BandInduction
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossHeight

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.ScreenError and BandInduction.
The scene records the actual colors. Fixing one vertex bounds the number
of points of the other color in the real case.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive Growth
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors

namespace Signal
open Erdos89.Spatial Descent Erdos89.FinitePlace

namespace BiInitial

variable {P Q A B V : Finset ℂ} {F : StableField} {b X : ℝ}

structure CrossScene (P : Finset ℂ) (F : StableField) (b X : ℝ)
    extends Prepared P F (exp (0.00001*X)) where
  o : Fin r
  long : big 10 X ≤ chart.M o
  generate : ∀ E : Subfield ℂ, (∀ i, big 0.4 X ≤ chart.M i → chart.β i / chart.β o ∈ E) → F.K ≤ E
  deg : (F.degree:ℝ) ≤ exp (0.00001*X)
  scale : W P.card = b*X
  large : 1000 < b
  pos : 1 ≤ X
  card : 2 ≤ P.card
  few : Scale.CrossData P
  nonreal : Nonreal F

end BiInitial

namespace Initial

variable {P Q A B V : Finset ℂ} {F : StableField} {b X : ℝ}

abbrev CrossScene := BiInitial.CrossScene

namespace CrossScene

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem real_distances (co : Scale.CrossData P) (hr : bar F = 1)
    (hu : ∀ x ∈ P, x ∈ F.K) (hp : 0 < P.card) :
    co.B.card ≤ 2 * Cross661.count co.A co.B := by
  have hA : 0 < co.A.card := by
    have hcard := co.countP
    have heq := co.balance
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hA
  let D := Cross661.lengths co.A co.B
  have hs : co.B ⊆ (D.image fun d : ℝ => x + (d : ℂ)) ∪
      (D.image fun d : ℝ => x - (d : ℂ)) := by
    intro y hy
    have hd : dist y x ∈ D := Cross661.mem_lengths.mpr ⟨x, hx, y, hy, dist_comm _ _⟩
    have hh := conj_fixed hr (F.K.sub_mem (hu _ (co.subB hy)) (hu _ (co.subA hx)))
    obtain ⟨r, he⟩ := Complex.conj_eq_iff_real.mp hh
    rcases le_total 0 r with ht|ht
    · refine mem_union_left _ (mem_image.mpr ⟨dist y x, hd, ?_⟩)
      rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht, ← he, add_sub_cancel]
    · refine mem_union_right _ (mem_image.mpr ⟨dist y x, hd, ?_⟩)
      rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ht,
        Complex.ofReal_neg, ← he]
      ring
  apply (card_le_card hs).trans
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem nonreal_of_few :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → Scale.CrossData P →
      ∀ F : StableField, (∀ x ∈ P, x ∈ F.K) → Nonreal F := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
    with n hx hn P he co F hf
  subst n
  have h₁ : 1 ≤ √(L P.card) := le_sqrt_of_sq_le (by simpa using hx)
  have h₂ : 256 * Cross661.count co.A co.B ≤ P.card :=
    Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) h₁).trans co.small)
  intro hr
  have h₃ := real_distances co hr hf hn
  have h₄ := co.balance
  have h₅ := co.countP
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem setup (hb : 1000 < b) :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ∀ co : Scale.CrossData P,
      ∀ F : StableField, Prepared P F (exp (speed b * W n)) →
        ∃ sh : CrossScene P F b ((1/b)*W n), sh.few = co := by
  have hp : 0 < b := by linarith
  have hv : 0 < 1/b := by positivity
  have h₁ : 1/b < 1/1000 := by rw [div_lt_div_iff₀ hp (by norm_num)]; linarith
  have hf : Tendsto (fun n => (1/b)*W n) atTop atTop := tendsto_W.const_mul_atTop hv
  have hd : ∀ᶠ x : ℝ in atTop, 100*x^2 ≤ exp (speed b * x) := by
    have hs : 0 < speed b := mul_pos (by norm_num) hv
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals exact hs
  have hw : speed b + 0.4*(1/b) < 0.08 := by unfold speed;linarith
  have hl : speed b + 10*(1/b) < 1 := by unfold speed;linarith
  filter_upwards [Progress.CrossHeight.wide_field (by positivity : 0 < 0.4*(1/b)) hw,
    long_side (by positivity : 0 < 10*(1/b)) hl,nonreal_of_few,
    hf.eventually (eventually_ge_atTop 1),tendsto_W.eventually hd,eventually_ge_atTop 2]
    with n hG hL hn hx hs hc P he h F r
  subst n
  rw [speed,mul_assoc] at r hs hL hG
  have hu := hn P rfl h F (fun _ hp => in_K (whole_in (r.whole _ hp)))
  have hg := hG P rfl ⟨h⟩ r
  obtain ⟨i,hi⟩ := hL P rfl r.toLayout
  have hr := r.degree.trans hs
  refine ⟨⟨r,i,?_,?_,hr,?_,hb,hx,hc,h,hu⟩, rfl⟩
  · rw [big,← mul_assoc]; exact hi
  · intro E hE
    apply hg _ (r.chart.proper.nonzero i) E
    intro j hj
    apply hE j
    rwa [big,← mul_assoc]
  rw [← mul_assoc, mul_one_div_cancel hp.ne',one_mul]


open Progress.CrossHeight

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem of_doubling (hdegree : Erdos89.BiDegree) (hb : 1000 < b) :
    ∀ᶠ n in atTop, ∀ P A B : Finset ℂ, P.card = n → Colored P A B → score P A B ≤ 1/4 →
      ∀ V : Finset ℂ, ((P \ V).card : ℝ) ≤ 1/4 * P.card →
      ((V - V).card : ℝ) ≤ n * big (min (speed b / 1000) 0.0001) (W n) →
      ∃ Q ⊆ A, ∃ R ⊆ B, Colored (Q ∪ R) Q R ∧ n ≤ 4 * (Q ∪ R).card ∧
        ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
          ∃ sh : CrossScene (Progress.copy (Q ∪ R) u v) F b
            ((1/b) * W (Progress.copy (Q ∪ R) u v).card),
            sh.few.A = Progress.copy Q u v ∧ sh.few.B = Progress.copy R u v := by
  have hp : 0 < b := by linarith
  have hv : 0 < speed b := by unfold speed; positivity
  obtain ⟨m, h⟩ := eventually_atTop.1 ((setup hb).and (eventually_gt_atTop 0))
  filter_upwards [Progress.CrossHeight.compress hdegree hv, eventually_ge_atTop (4*m)]
    with n hc hn P A B he c hs V hl hd
  obtain ⟨Q, hQ, R, hR, c', hQR, u, v, F, hu, hs', ⟨r⟩⟩ := hc P A B he c hs V hl hd
  have hk := copy_card (Q ∪ R) hu v
  obtain ⟨ht, h₀⟩ := h (Progress.copy (Q ∪ R) u v).card (by omega)
  let co := (c'.affine hu v).data h₀ (by linarith only [hs, hs'])
  obtain ⟨sh, hsh⟩ := ht _ rfl co F r
  exact ⟨Q, hQ, R, hR, c', hQR, u, v, F, hu, sh,
    congrArg Scale.CrossData.A hsh, congrArg Scale.CrossData.B hsh⟩

end CrossScene
end Initial
end Signal
end Erdos89.Rotation
end
