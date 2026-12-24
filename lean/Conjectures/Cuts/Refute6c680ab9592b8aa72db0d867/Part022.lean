import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part021
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.TerminalProductLip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TerminalProductLip

set_option maxHeartbeats 650000 in
noncomputable def C (R : ℕ) : ℝ := (R:ℝ)*((R:ℝ)+1)^R*(4*(R:ℝ)^2)

set_option maxHeartbeats 650000 in
theorem C_nonneg (R : ℕ) : 0 ≤ C R := by
  unfold C
  positivity

set_option maxHeartbeats 650000 in
private theorem product_bound (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (l : List ℕ) : |(l.map f).prod| ≤ B^l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hf q) ih (abs_nonneg _) hB

set_option maxHeartbeats 650000 in
private theorem product_lip (f g : ℕ → ℝ) {B E : ℝ} (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ q, |f q| ≤ B) (hg : ∀ q, |g q| ≤ B)
    {l a : List ℕ} (hrel : l.Forall₂ (fun x y => |f x-g y| ≤ E) a) :
    |(l.map f).prod - (a.map g).prod| ≤ (l.length:ℝ)*B^l.length*E := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction hrel with
  | nil => simp
  | @cons x y l a hxy htail ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, pow_succ]
    have he : f x * (l.map f).prod - g y * (a.map g).prod =
        f x * ((l.map f).prod - (a.map g).prod) + (f x-g y) * (a.map g).prod := by ring
    rw [he]
    calc
      _ ≤ |f x * ((l.map f).prod - (a.map g).prod)| + |(f x-g y) * (a.map g).prod| :=
        abs_add_le _ _
      _ = |f x| * |(l.map f).prod - (a.map g).prod| + |f x-g y| * |(a.map g).prod| := by
        rw [abs_mul, abs_mul]
      _ ≤ B * ((l.length:ℝ)*B^l.length*E) + E*B^a.length := add_le_add (mul_le_mul (hf x) ih (abs_nonneg _) hB0)
          (mul_le_mul hxy (product_bound g hB0 hg a) (abs_nonneg _) hE)
      _ ≤ _ := by
        have hlen := htail.length_eq
        rw [← hlen]
        have hExtra : E*B^l.length ≤ E*B^l.length*B :=
          le_mul_of_one_le_right (mul_nonneg hE (pow_nonneg hB0 _)) hB
        linarith only [hExtra]

set_option maxHeartbeats 650000 in
theorem lip {p R m t j : ℕ} {l a : List ℕ} (hR : 0 < R) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) :
    |SlotValue.tests p R m j l - SlotValue.tests p R t j a| ≤ C R * TerminalPrefix.D m t j l a := by
  have hD : 0 ≤ TerminalPrefix.D m t j l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hj : R ≤ j
  · rw [TerminalVanish.vanish hj hm hR hl, TerminalVanish.vanish hj ht hR ha, sub_self, abs_zero]
    exact mul_nonneg (C_nonneg R) hD
  have hjR : j ≤ R := (lt_of_not_ge hj).le
  let f (q : ℕ) := SlotWeight.axis p R (Real.log q / Real.log m)
  let g (q : ℕ) := SlotWeight.axis p R (Real.log q / Real.log t)
  let B : ℝ := (R:ℝ)+1
  let E : ℝ := 4*(R:ℝ)^2*TerminalPrefix.D m t j l a
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : 1 ≤ B := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have hf (q : ℕ) : |f q| ≤ B := by
    obtain ⟨h0, h1⟩ := TerminalAxis.bound p hR (Real.log q / Real.log m)
    rw [show f q = SlotWeight.axis p R (Real.log q / Real.log m) from rfl, abs_of_nonneg h0]
    exact h1.trans (le_add_of_nonneg_right zero_le_one)
  have hg (q : ℕ) : |g q| ≤ B := by
    obtain ⟨h0, h1⟩ := TerminalAxis.bound p hR (Real.log q / Real.log t)
    rw [show g q = SlotWeight.axis p R (Real.log q / Real.log t) from rfl, abs_of_nonneg h0]
    exact h1.trans (le_add_of_nonneg_right zero_le_one)
  have hll := ((SlotRows.mem (by omega : 0 < m)).mp hl).1
  have haal := ((SlotRows.mem (by omega : 0 < t)).mp ha).1
  have hrel : l.Forall₂ (fun x y => |f x-g y| ≤ E) a := by
    refine List.forall₂_of_length_eq_of_get (hll.trans haal.symm) fun i hi hi' => ?_
    have h1 : SlotIndex.entry i l = l.get ⟨i, hi⟩ := by
      simp only [SlotIndex.entry, List.getElem?_eq_getElem hi, Option.getD_some, List.get_eq_getElem]
    have h2 : SlotIndex.entry i a = a.get ⟨i, hi'⟩ := by
      simp only [SlotIndex.entry, List.getElem?_eq_getElem hi', Option.getD_some, List.get_eq_getElem]
    rw [← h1, ← h2]
    calc
      _ ≤ (2*(R:ℝ)^2) * |TerminalTheta.θ i m l - TerminalTheta.θ i t a| :=
        TerminalAxis.lip p hR _ _
      _ ≤ (2*(R:ℝ)^2)*(2*TerminalPrefix.D m t j l a) :=
        mul_le_mul_of_nonneg_left (TerminalDifference.bound hm ht hl ha (by omega)) (by positivity)
      _ = _ := by unfold E; ring
  have hprod := product_lip f g hB hE hf hg hrel
  rw [hll] at hprod
  have hconst : (j:ℝ)*B^j*E ≤ C R * TerminalPrefix.D m t j l a := calc
    _ ≤ (R:ℝ)*B^R*E := mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hjR) (pow_le_pow_right₀ hB hjR)
        (pow_nonneg (zero_le_one.trans hB) _) (Nat.cast_nonneg _)) hE
    _ = _ := by unfold B E C; ring
  let d : ℝ := (j.factorial:ℝ)*((j-1).factorial:ℝ)
  have hFactorial (k : ℕ) : (1:ℝ) ≤ k.factorial := by exact_mod_cast (Nat.factorial_pos k)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le (hFactorial j) (hFactorial (j-1))
  change |(l.map f).prod/d - (a.map g).prod/d| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (zero_le_one.trans hd)]
  exact (div_le_self (abs_nonneg _) hd).trans (hprod.trans hconst)

end BPSW.TerminalProductLip
end

/- Adapted from BPSW.TerminalAverage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean

namespace BPSW.TerminalAverage

open BPSW.SlotJoin BPSW.TerminalPrefix BPSW.SlotReplace
variable {m t j i : ℕ} {l a : List ℕ} {B : ℝ} {f g : Test}

set_option maxHeartbeats 850000 in
theorem merged (hm : 1 < m) (hl : l ∈ rows m (j+1)) (hi : i < j) :
    merge i l ∈ rows m j := by
  have hp : 0 < m := by omega
  obtain ⟨he,hq⟩ := (mem hp).mp hl
  obtain ⟨h1,h2,_,_⟩ := contract (by omega : i+1 < l.length) (positive hp hl)
  exact (mem hp).mpr ⟨Nat.succ.inj (h1.trans he),h2.trans hq⟩

set_option maxHeartbeats 850000 in
theorem average (hm : 1 < m) (ht : 1 < t) (hB : 0 ≤ B)
    (hl : l ∈ rows m (j+2)) (ha : a ∈ rows t (j+2))
    (h : ∀ l ∈ rows m (j+1), ∀ a ∈ rows t (j+1),
      |f l - g a| ≤ B * D m t (j+1) l a / j) :
    |avg (j+1) f l - avg (j+1) g a| ≤ B * D m t (j+2) l a / ↑(j+1:ℕ) := by
  rw [avg,avg,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)),← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i hi => h _ (merged hm hl (Finset.mem_range.mp hi))
    _ (merged ht ha (Finset.mem_range.mp hi)))).trans ?_
  rw [← Finset.sum_div,← Finset.mul_sum,sum_merge (by omega : 1 ≤ j+1) hm ht hl ha,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  by_cases hj : j = 0
  · rw [hj,Nat.cast_zero,div_zero]
    exact mul_nonneg hB (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [mul_left_comm,mul_div_cancel_left₀ _ (by positivity)]

end BPSW.TerminalAverage
end

/- Adapted from BPSW.TerminalLevel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean

namespace BPSW.TerminalLevel

open BPSW.SlotTelescoping BPSW.SlotValue BPSW.TerminalPrefix BPSW.TerminalProductLip
variable {m t j R : ℕ} {l a : List ℕ}

set_option maxHeartbeats 850000 in
noncomputable def L (R j : ℕ) := (↑(min j R):ℝ) * (R*C R)

set_option maxHeartbeats 850000 in
theorem nonneg (R j : ℕ) : 0 ≤ L R j :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (C_nonneg R))

set_option maxHeartbeats 850000 in
theorem variation (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1)) :
    |level e (tests p R m) (j+1) l - level e (tests p R t) (j+1) a| ≤
      L R j * D m t (j+1) l a / j := by
  induction j generalizing l a with
  | zero => simp [level]
  | succ j ih =>
    have h := TerminalAverage.average hm ht (nonneg R j) hl ha
      (fun _ hl' _ ha' => ih hl' ha')
    rw [level,level,add_sub_add_comm]
    have hd : 0 ≤ D m t (j+2) l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hj : R ≤ j
    · rw [TerminalVanish.vanish (by omega : R ≤ j+2) hm hR hl,
        TerminalVanish.vanish (by omega : R ≤ j+2) ht hR ha,sub_self,add_zero]
      simpa only [L,min_eq_right hj,min_eq_right (by omega : R ≤ j+1)] using h
    have hc := TerminalProductLip.lip (p := p) hR hm ht hl ha
    have he : L R (j+1) = L R j + R*C R := by
      simp only [L,min_eq_left (by omega : j+1 ≤ R),min_eq_left (by omega : j ≤ R),
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_add_le _ _).trans ((add_le_add h hc).trans ?_)
    rw [he,add_mul,add_div]
    refine add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_comm (C R * _),mul_assoc (↑R:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (mul_nonneg (C_nonneg R) hd)

set_option maxHeartbeats 850000 in
theorem uniform (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1)) :
    |level e (tests p R m) (j+1) l - level e (tests p R t) (j+1) a| ≤
      L R R * D m t (j+1) l a / j := by
  refine (variation p e hR hm ht hl ha).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
  rw [L,L,min_self]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
    (mul_nonneg (Nat.cast_nonneg _) (C_nonneg R))

end BPSW.TerminalLevel
end

/- Adapted from BPSW.FreezeOrder in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeOrder

open BPSW.TerminalTheta

set_option maxHeartbeats 850000 in
noncomputable def gap (m t : ℕ) := (Real.log t - Real.log m) / Real.log t

variable {m t j : ℕ} {l a : List ℕ}

set_option maxHeartbeats 850000 in
theorem nonneg (hm : 1 < m) (hmt : m ≤ t) : 0 ≤ gap m t := by
  have ht := Real.log_pos (by exact_mod_cast hm.trans_le hmt : 1 < (t:ℝ))
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr hmt))) ht.le

set_option maxHeartbeats 850000 in
theorem subset (hm : 1 < m) (hmt : m ≤ t) (hl : l ∈ rows m j) (ha : a ∈ rows t j)
    (he : ∀ i < j, entry i l ≤ entry i a) {S : Finset ℕ} (hS : S ⊆ Finset.range j) :
    |(∑ i ∈ S, θ i m l) - (∑ i ∈ S, θ i t a)| ≤ gap m t := by
  have hm' := Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  have ht := Real.log_pos (by exact_mod_cast hm.trans_le hmt : 1 < (t:ℝ))
  let d (i : ℕ) := Real.log (entry i a) - Real.log (entry i l)
  have hd (i : ℕ) (hi : i ∈ Finset.range j) : 0 ≤ d i := by
    have h := Finset.mem_range.mp hi
    have hp := Nat.pos_of_mem_divisors (SlotDivisors.member (show 0 < m by omega) hl h)
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr (he i h)))
  have hp := Finset.sum_nonneg (s := S) (fun i hi => hd i (hS hi))
  have hu : ∑ i ∈ S, d i ≤ Real.log t - Real.log m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hd i hi)).trans_eq ?_
    unfold d
    rw [Finset.sum_sub_distrib,SlotAxis.log_sum (by omega : 0 < t) ha,
      SlotAxis.log_sum (by omega : 0 < m) hl]
  have h0 (i : ℕ) (hi : i ∈ Finset.range j) : 0 ≤ θ i m l :=
    (TerminalTheta.range hm hl (Finset.mem_range.mp hi)).1
  have hy : 0 ≤ ∑ i ∈ S, θ i m l := Finset.sum_nonneg fun i hi => h0 i (hS hi)
  have hz : ∑ i ∈ S, θ i m l ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => h0 i hi)).trans_eq (total hm hl)

  have heq : ((∑ i ∈ S, θ i m l) - (∑ i ∈ S, θ i t a)) * Real.log t =
      (∑ i ∈ S, θ i m l) * (Real.log t - Real.log m) - ∑ i ∈ S, d i := by
    unfold θ d
    rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_sub_distrib,
      sub_mul,div_mul_cancel₀ _ ht.ne',mul_sub,div_mul_cancel₀ _ hm'.ne']
    ring
  have hab (x : ℝ) : |x| * Real.log t = |x * Real.log t| := by rw [abs_mul,abs_of_pos ht]
  rw [gap,le_div_iff₀ ht,hab,heq]
  have hw := hp.trans hu
  have h1 := mul_nonneg hy hw
  have h2 := mul_le_mul_of_nonneg_right hz hw
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hp,hu]

end BPSW.FreezeOrder
end

/- Adapted from BPSW.FreezeMove in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeMove

open BPSW.TerminalPrefix BPSW.TerminalLevel BPSW.FreezeOrder
open BPSW.SlotTelescoping BPSW.SlotValue

set_option maxHeartbeats 850000 in
def Close (m t j : ℕ) (l a : List ℕ) := ∀ k ≤ j,
  |TerminalPrefix.prefixValue m l k - TerminalPrefix.prefixValue t a k| ≤ gap m t

variable {m t j i : ℕ} {l a : List ℕ}

set_option maxHeartbeats 850000 in
theorem close (hm : 1 < m) (hmt : m ≤ t) (hl : l ∈ rows m j) (ha : a ∈ rows t j)
    (he : ∀ i < j, entry i l ≤ entry i a) : Close m t j l a := by
  intro k hk
  exact FreezeOrder.subset hm hmt hl ha he (Finset.range_mono hk)

set_option maxHeartbeats 850000 in
theorem joined (hm : 1 < m) (ht : 1 < t) (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1))
    (h : Close m t (j+1) l a) (hi : i < j) : Close m t j (merge i l) (merge i a) := by
  intro k hk
  have hm' : 0 < m := by omega
  have ht' : 0 < t := by omega
  have hl' := ((mem hm').mp hl).1
  have ha' := ((mem ht').mp ha).1
  rw [prefix_merge (by omega : i+1 < l.length) (positive hm' hl),
    prefix_merge (by omega : i+1 < a.length) (positive ht' ha)]
  exact h _ (by split <;> omega)

set_option maxHeartbeats 850000 in
theorem levels (p : ℕ) {R : ℕ} (e : ℝ) (hR : 0 < R) (hm : 1 < m) (hmt : m ≤ t)
    (hl : l ∈ rows m j) (ha : a ∈ rows t j) (h : Close m t j l a) :
    |level e (tests p R m) j l - level e (tests p R t) j a| ≤ L R R * gap m t := by
  have hc := TerminalLevel.nonneg R R
  have hg := FreezeOrder.nonneg hm hmt
  cases j with
  | zero => simpa [level] using mul_nonneg hc hg
  | succ j =>
    have hd : D m t (j+1) l a ≤ j * gap m t := by
      rw [D,Nat.add_sub_cancel]
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range j) (fun k hk =>
          h (k+1) (Nat.succ_le_succ (Finset.mem_range.mp hk).le))
    refine (TerminalLevel.uniform p e hR hm (hm.trans_le hmt) hl ha).trans ?_
    by_cases hj : j = 0
    · rw [hj,Nat.cast_zero,div_zero]
      exact mul_nonneg hc hg
    refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [mul_assoc,mul_comm (gap m t)]
    exact mul_le_mul_of_nonneg_left hd hc

end BPSW.FreezeMove
end

/- Adapted from BPSW.FreezeControl in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeControl

set_option maxHeartbeats 850000 in
structure Holds (d C x y : ℝ) : Prop where
  left : |x| ≤ C
  right : |y| ≤ C
  diff : |x-y| ≤ C*d

variable {d C B x y u v z : ℝ}

set_option maxHeartbeats 850000 in
theorem sub (h : Holds d C x y) (g : Holds d B u v) : Holds d (C+B) (x-u) (y-v) := by
  refine ⟨(abs_sub _ _).trans (add_le_add h.left g.left),
    (abs_sub _ _).trans (add_le_add h.right g.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add h.diff g.diff)

set_option maxHeartbeats 850000 in
theorem prod (h : Holds d C x y) (g : Holds d B u v) :
    Holds d (2*C*B) (x*u) (y*v) := by
  have hc := (abs_nonneg _).trans h.left
  have hb := (abs_nonneg _).trans g.left
  have he : C*B ≤ 2*C*B := by linarith only [mul_nonneg hc hb]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) hc).trans he
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) hc).trans he
  rw [show x*u - y*v = (x-y)*u + y*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.diff g.left (abs_nonneg _) ((abs_nonneg _).trans h.diff))
    (mul_le_mul h.right g.diff (abs_nonneg _) hc)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem div (h : Holds d C x y) (hz : 1 ≤ z) : Holds d C (x/z) (y/z) := by
  have he (r : ℝ) : |r/z| ≤ |r| := by
    rw [abs_div,abs_of_nonneg (zero_le_one.trans hz)]
    exact div_le_self (abs_nonneg _) hz
  exact ⟨(he x).trans h.left,(he y).trans h.right,by
    rw [← sub_div]; exact (he _).trans h.diff⟩

set_option maxHeartbeats 850000 in
theorem scale (h : Holds d C x y) (hz : 0 ≤ z) : Holds d (z*C) (z*x) (z*y) := by
  constructor
  · rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left h.left hz
  · rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left h.right hz
  · rw [← mul_sub,abs_mul,abs_of_nonneg hz,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.diff hz

set_option maxHeartbeats 850000 in
theorem sum {α : Type*} {S : Finset α} {A f g : α → ℝ}
    (h : ∀ i ∈ S, Holds d (A i) (f i) (g i)) :
    Holds d (∑ i ∈ S, A i) (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  constructor
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).left)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).right)
  · rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).diff)

set_option maxHeartbeats 850000 in
theorem mono (h : Holds d C x y) (hd : 0 ≤ d) (hc : C ≤ B) :
    Holds d B x y := ⟨h.left.trans hc,h.right.trans hc,
      h.diff.trans (mul_le_mul_of_nonneg_right hc hd)⟩

set_option maxHeartbeats 850000 in
theorem zero (hd : 0 ≤ d) (hc : 0 ≤ C) : Holds d C 0 0 := by
  exact ⟨by simpa using hc,by simpa using hc,by simpa using mul_nonneg hc hd⟩

end BPSW.FreezeControl
end

/- Adapted from BPSW.FreezeKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeKernel

open BPSW.FreezeOrder BPSW.FreezeControl BPSW.SlotTelescoping BPSW.SlotValue
open BPSW.TerminalLevel BPSW.TerminalTheta BPSW.ShiftKernel BPSW.ShiftTriangle

set_option maxHeartbeats 850000 in
noncomputable def A (R n : ℕ) (e : ℝ) := SlotLevel.cap R n e + L R R

variable {m t j i n R : ℕ} {l a : List ℕ}

set_option maxHeartbeats 850000 in
theorem pos (R n : ℕ) (e : ℝ) : 0 ≤ A R n e := by
  have hc := TerminalLevel.nonneg R R
  unfold A SlotLevel.cap
  positivity

set_option maxHeartbeats 850000 in
theorem value (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (hmt : m ≤ t)
    (hj : j ≤ n) (hl : l ∈ rows m j) (ha : a ∈ rows t j) (h : FreezeMove.Close m t j l a) :
    Holds (gap m t) (A R n e) (level e (tests p R m) j l) (level e (tests p R t) j a) := by
  have hc : SlotLevel.cap R n e ≤ A R n e := le_add_of_nonneg_right (TerminalLevel.nonneg R R)
  have he : L R R ≤ A R n e := le_add_of_nonneg_left (by unfold SlotLevel.cap; positivity)
  have h1 := ((mem (show 0 < m by omega)).mp hl).1
  have h2 := ((mem (show 0 < t by omega)).mp ha).1
  exact ⟨(SlotLevel.bound e hR hj h1).trans hc,(SlotLevel.bound e hR hj h2).trans hc,
    (FreezeMove.levels p e hR hm hmt hl ha h).trans
      (mul_le_mul_of_nonneg_right he (FreezeOrder.nonneg hm hmt))⟩

set_option maxHeartbeats 850000 in
theorem theta (hm : 1 < m) (hmt : m ≤ t) (hl : l ∈ rows m j) (ha : a ∈ rows t j)
    (he : ∀ k < j, entry k l ≤ entry k a) (hi : i < j) :
    Holds (gap m t) 1 (θ i m l) (θ i t a) := by
  obtain ⟨h1,h2⟩ := TerminalTheta.range hm hl hi
  obtain ⟨h3,h4⟩ := TerminalTheta.range (hm.trans_le hmt) ha hi
  refine ⟨by rwa [abs_of_nonneg h1],by rwa [abs_of_nonneg h3],?_⟩
  simpa only [Finset.sum_singleton,one_mul] using FreezeOrder.subset hm hmt hl ha he
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi))

set_option maxHeartbeats 850000 in
theorem kernel (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (hmt : m ≤ t)
    (hj : j+1 ≤ n) (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1))
    (he : ∀ k < j+1, entry k l ≤ entry k a) (hi : i < j+1) :
    Holds (gap m t) (3*A R n e) (Ktest p R n e m j i l) (Ktest p R n e t j i a) := by
  have hc := pos R n e
  have hg := FreezeOrder.nonneg hm hmt
  have hh := FreezeMove.close hm hmt hl ha he
  rw [show 3*A R n e = 2*1*A R n e + A R n e by ring]
  unfold Ktest ShiftKernel.kernel Utest Vtest
  apply FreezeControl.sub
  · by_cases hn : j+1 < n
    · rw [if_pos hn,if_pos hn]
      exact FreezeControl.prod (theta hm hmt hl ha he hi) (value p e hR hm hmt hj hl ha hh)
    rw [if_neg hn,if_neg hn]
    exact FreezeControl.zero hg (by positivity)
  · by_cases h : i = 0
    · rw [if_pos h,if_pos h]
      exact FreezeControl.zero hg hc
    rw [if_neg h,if_neg h]
    have hi' : i-1 < j := by omega
    have ht := hm.trans_le hmt
    exact FreezeControl.div (value p e hR hm hmt (by omega : j ≤ n)
      (TerminalAverage.merged hm hl hi') (TerminalAverage.merged ht ha hi')
      (FreezeMove.joined hm ht hl ha hh hi')) (by exact_mod_cast (show 1 ≤ j by omega))

end BPSW.FreezeKernel
end

/- Adapted from BPSW.FreezeRows in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.SlotRows BPSW.SlotIndex

namespace BPSW.FreezeRows

set_option maxHeartbeats 650000 in
theorem row {u v j i : ℕ} {l : List ℕ} (hu : 0 < u) (hv : 0 < v)
    (hl : l ∈ rows v j) (hi : i < j+1) :
    TerminalSwap.swap 0 i (u::l) ∈ rows (u*v) (j+1) := by
  obtain ⟨hlen, hp⟩ := (SlotRows.mem hv).mp hl
  have hi' : i < (u::l).length := by simpa only [List.length_cons, hlen] using hi
  have he := TerminalSwap.perm (i := 0) (l := u::l) (by simp) hi'
  refine (SlotRows.mem (Nat.mul_pos hu hv)).mpr
    ⟨he.length_eq.trans ?_, he.prod_eq.trans ?_⟩
  · rw [List.length_cons, hlen]
  · rw [List.prod_cons, hp]

set_option maxHeartbeats 650000 in
theorem mono {u t v j i k : ℕ} {l : List ℕ} (hv : 0 < v)
    (hl : l ∈ rows v j) (hi : i < j+1) (hut : u ≤ t) (hk : k < j+1) :
    entry k (TerminalSwap.swap 0 i (u::l)) ≤ entry k (TerminalSwap.swap 0 i (t::l)) := by
  have hlen := ((SlotRows.mem hv).mp hl).1
  have he (q : ℕ) : entry k (TerminalSwap.swap 0 i (q::l)) =
      entry (Equiv.swap 0 i k) (q::l) :=
    TerminalSwap.entry (by simp)
      (by simpa only [List.length_cons, hlen] using hi)
      (by simpa only [List.length_cons, hlen] using hk)
  rw [he u, he t]
  cases Equiv.swap 0 i k with
  | zero => simpa [entry] using hut
  | succ r => simp only [entry, List.getElem?_cons_succ, le_refl]

end BPSW.FreezeRows
end

/- Adapted from BPSW.FreezeNorm in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.FreezeNorm

set_option maxHeartbeats 650000 in
noncomputable def a (h : ℝ) (m j : ℕ) :=
  h^(j+1) * SlotTelescoping.norm m (j+1)

set_option maxHeartbeats 650000 in
noncomputable def C (n : ℕ) : ℝ :=
  (n.factorial:ℝ) * (↑(n+1:ℕ):ℝ) * (2:ℝ)^n

set_option maxHeartbeats 650000 in
theorem C_pos (n : ℕ) : 0 < C n := by
  unfold C
  positivity

set_option maxHeartbeats 650000 in
theorem formula (h : ℝ) (m j : ℕ) :
    a h m j = (j.factorial:ℝ) * (h / Real.log m)^(j+1) := by
  rw [a, SlotTelescoping.norm, Nat.add_sub_cancel, div_pow]
  ring

set_option maxHeartbeats 650000 in
private theorem ratio_bounds {h : ℝ} {m : ℕ} (hh : 0 < h) (hm : h/2 ≤ Real.log m) :
    0 ≤ h / Real.log m ∧ h / Real.log m ≤ 2 := by
  have hp := (half_pos hh).trans_le hm
  exact ⟨div_nonneg hh.le hp.le, (div_le_iff₀ hp).mpr (by linarith only [hm])⟩

set_option maxHeartbeats 650000 in
theorem bound {h : ℝ} {m j n : ℕ} (hh : 0 < h) (hm : h/2 ≤ Real.log m) (hj : j+1 ≤ n) :
    |a h m j| ≤ C n := by
  obtain ⟨h0, h2⟩ := ratio_bounds hh hm
  have hFact : (j.factorial:ℝ) ≤ n.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hPow : (h / Real.log m)^(j+1) ≤ (2:ℝ)^n :=
    (pow_le_pow_left₀ h0 h2 _).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hn : (1:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  rw [formula, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))]
  calc
    _ ≤ (n.factorial:ℝ) * (2:ℝ)^n :=
      mul_le_mul hFact hPow (pow_nonneg h0 _) (Nat.cast_nonneg _)
    _ = (n.factorial:ℝ) * 1 * (2:ℝ)^n := by rw [mul_one]
    _ ≤ C n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) (by positivity)

set_option maxHeartbeats 650000 in
theorem lip {h : ℝ} {m t j n : ℕ} (hh : 0 < h) (hm : h/2 ≤ Real.log m)
    (ht : Real.log m ≤ Real.log t) (hj : j+1 ≤ n) :
    |a h m j - a h t j| ≤ C n * ((Real.log t - Real.log m)/Real.log t) := by
  let x := h / Real.log m
  let y := h / Real.log t
  let d := (Real.log t - Real.log m) / Real.log t
  have hmpos : 0 < Real.log m := (half_pos hh).trans_le hm
  have htpos : 0 < Real.log t := hmpos.trans_le ht
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht) htpos.le
  obtain ⟨hx0, hx2⟩ := ratio_bounds hh hm
  obtain ⟨hy0, hy2⟩ := ratio_bounds hh (hm.trans ht)
  have he : x - y = x*d := by
    unfold x y d
    field_simp [hmpos.ne', htpos.ne']
  have hdiff : |x - y| ≤ (2:ℝ)*d := by
    rw [he, abs_of_nonneg (mul_nonneg hx0 hd)]
    exact mul_le_mul_of_nonneg_right hx2 hd
  have hmax : max |x| |y| ≤ (2:ℝ) := max_le
    ((abs_of_nonneg hx0).trans_le hx2) ((abs_of_nonneg hy0).trans_le hy2)
  have hmax0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  have hpow : |x^(j+1) - y^(j+1)| ≤ (↑(j+1:ℕ):ℝ) * (2:ℝ)^(j+1) * d := calc
    _ ≤ |x-y| * (↑(j+1:ℕ):ℝ) * max |x| |y| ^ j := by
      simpa only [Nat.add_sub_cancel] using abs_pow_sub_pow_le x y (j+1)
    _ ≤ ((2:ℝ)*d) * (↑(j+1:ℕ):ℝ) * (2:ℝ)^j :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _))
        (pow_le_pow_left₀ hmax0 hmax j) (pow_nonneg hmax0 _) (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hF : (j.factorial:ℝ) ≤ n.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hj' : (↑(j+1:ℕ):ℝ) ≤ (↑(n+1:ℕ):ℝ) := Nat.cast_le.mpr (hj.trans (Nat.le_succ _))
  have h2 : (2:ℝ)^(j+1) ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hj
  rw [formula, formula, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]
  change (j.factorial:ℝ) * |x^(j+1) - y^(j+1)| ≤ C n * d
  calc
    _ ≤ (j.factorial:ℝ) * ((↑(j+1:ℕ):ℝ) * (2:ℝ)^(j+1) * d) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (j.factorial:ℝ) * (↑(j+1:ℕ):ℝ) * (2:ℝ)^(j+1) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hF hj' (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h2
        (by positivity) (by positivity)) hd

end BPSW.FreezeNorm
end

/- Adapted from BPSW.FreezeSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeSum

open BPSW.FreezeOrder BPSW.FreezeControl BPSW.FreezeKernel BPSW.ShiftTriangle

set_option maxHeartbeats 850000 in
noncomputable def C (n R : ℕ) (e : ℝ) :=
  2 * FreezeNorm.C n * ((n:ℝ) * (3*A R n e))

set_option maxHeartbeats 850000 in
theorem positive (n R : ℕ) (e : ℝ) : 0 ≤ C n R e := by
  have hc := FreezeNorm.C_pos n
  have ha := FreezeKernel.pos R n e
  unfold C
  positivity

variable {u v t j n R : ℕ} {l : List ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem control (p : ℕ) (e : ℝ) (hR : 0 < R) (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ t) (hm : 1 < u*v) (hh : 0 < h) (hb : h/2 ≤ Real.log (↑(u*v:ℕ):ℝ))
    (hj : j+1 ≤ n) (hl : l ∈ rows v j) :
    Holds (gap (u*v) (t*v)) (C n R e)
      (FreezeNorm.a h (u*v) j * row p R n e u v j l)
      (FreezeNorm.a h (t*v) j * row p R n e t v j l) := by
  have hmt := Nat.mul_le_mul_right v hut
  have ht := hu.trans_le hut
  have hlog := Real.log_le_log (show (0:ℝ) < ↑(u*v:ℕ) by positivity)
    (Nat.cast_le.mpr hmt)
  refine FreezeControl.prod (C := FreezeNorm.C n) (B := (n:ℝ) * (3*A R n e))
    ⟨FreezeNorm.bound hh hb hj,FreezeNorm.bound hh (hb.trans hlog) hj,
      FreezeNorm.lip hh hb hlog hj⟩ ?_
  have hA := FreezeKernel.pos R n e
  have hs : (∑ _i ∈ Finset.range (j+1), 3*A R n e) ≤ (n:ℝ) * (3*A R n e) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
  refine FreezeControl.mono ?_ (FreezeOrder.nonneg hm hmt) hs
  unfold row
  refine FreezeControl.sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact FreezeKernel.kernel p e hR hm hmt hj (FreezeRows.row hu hv hl hi')
    (FreezeRows.row ht hv hl hi') (fun k hk => FreezeRows.mono hv hl hi' hut hk) hi'

end BPSW.FreezeSum
end

/- Adapted from BPSW.FreezeHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.MassConvolution

namespace BPSW.FreezeHarmonic

set_option maxHeartbeats 650000 in
noncomputable def weight (h : ℝ) (w n v : ℕ) :=
  ∑ j ∈ Finset.Ico 1 n, (∑ l ∈ rows v j, (l.map (P w)).prod) / h^j

set_option maxHeartbeats 650000 in
noncomputable def C (n : ℕ) : ℝ := (↑(n+1:ℕ):ℝ) * (2:ℝ)^n

set_option maxHeartbeats 650000 in
theorem C_ge_one (n : ℕ) : 1 ≤ C n := by
  unfold C
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n+1 by omega))
    (one_le_pow₀ (by norm_num))

set_option maxHeartbeats 650000 in
private theorem prod_nonneg (w : ℕ) (l : List ℕ) : 0 ≤ (l.map (P w)).prod := by
  refine List.prod_nonneg fun q hq => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact SlotDivisors.nonneg w p

set_option maxHeartbeats 650000 in
theorem weight_nonneg {h : ℝ} (hh : 0 ≤ h) (w n v : ℕ) : 0 ≤ weight h w n v := by
  exact Finset.sum_nonneg fun j _ => div_nonneg
    (Finset.sum_nonneg fun l _ => prod_nonneg w l) (pow_nonneg hh _)

set_option maxHeartbeats 650000 in
private theorem slice {x n j : ℕ} (w : ℕ) (hx : 2 ≤ x) (hh : 6*(n:ℝ) ≤ Real.log x)
    (hj : j ∈ Finset.Ico 1 n) :
    (∑ v ∈ Finset.Icc 1 x, ((∑ l ∈ rows v j, (l.map (P w)).prod) / (Real.log x)^j) / (v:ℝ))
      ≤ (2:ℝ)^n := by
  let S := ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v j, (l.map (P w)).prod / (v:ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ =>
    div_nonneg (prod_nonneg w l) (Nat.cast_nonneg v)
  have hjn : j ≤ n := (Finset.mem_Ico.mp hj).2.le
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast (Nat.factorial_pos j)
  have hweighted : S ≤ (Real.log x + 6*j)^j := calc
    _ = 1*S := (one_mul _).symm
    _ ≤ (j.factorial:ℝ)*S := mul_le_mul_of_nonneg_right hf hS
    _ ≤ _ := TerminalLists.weighted w (by omega : 1 ≤ x) j
  have hbase : Real.log x + 6*j ≤ 2*Real.log x := by
    have hjn' : (j:ℝ) ≤ n := Nat.cast_le.mpr hjn
    linarith only [mul_le_mul_of_nonneg_left hjn' (by norm_num : (0:ℝ) ≤ 6), hh]
  calc
    _ = S / (Real.log x)^j := by
      unfold S
      rw [Finset.sum_div (Finset.Icc 1 x)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_div, div_div, div_div, mul_comm ((Real.log x)^j)]
    _ ≤ (Real.log x + 6*j)^j / (Real.log x)^j :=
      div_le_div_of_nonneg_right hweighted (pow_nonneg hp.le _)
    _ ≤ (2*Real.log x)^j / (Real.log x)^j :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (pow_nonneg hp.le _)
    _ = (2:ℝ)^j := by rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hjn

set_option maxHeartbeats 650000 in
theorem bound {x : ℕ} (hx : 2 ≤ x) (w n : ℕ) (hh : 6*(n:ℝ) ≤ Real.log x) :
    (∑ v ∈ Finset.Icc 1 x, weight (Real.log x) w n v / (v:ℝ)) ≤ C n := by
  calc
    _ = ∑ v ∈ Finset.Icc 1 x, ∑ j ∈ Finset.Ico 1 n,
          ((∑ l ∈ rows v j, (l.map (P w)).prod) / (Real.log x)^j) / (v:ℝ) := by
      simp only [weight, Finset.sum_div]
    _ = ∑ j ∈ Finset.Ico 1 n, ∑ v ∈ Finset.Icc 1 x,
          ((∑ l ∈ rows v j, (l.map (P w)).prod) / (Real.log x)^j) / (v:ℝ) := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.Ico 1 n, (2:ℝ)^n := Finset.sum_le_sum fun _ hj => slice w hx hh hj
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n-1 ≤ n+1 by omega)) (by positivity)

end BPSW.FreezeHarmonic
end

/- Adapted from BPSW.FreezeBound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeBound

open BPSW.FreezeOrder BPSW.FreezeControl BPSW.ShiftTriangle BPSW.MassConvolution

set_option maxHeartbeats 850000 in
noncomputable def H (N : ℕ) := Real.log (↑(2*N:ℕ):ℝ)
set_option maxHeartbeats 850000 in
noncomputable def major (N R w n : ℕ) (e : ℝ) (v : ℕ) :=
  FreezeHarmonic.weight (H N) w n v * FreezeSum.C n R e

variable {N u v t n R : ℕ}

set_option maxHeartbeats 850000 in
theorem rewriteB (p R w n : ℕ) (e : ℝ) (u v : ℕ) (hh : 0 < H N) :
    B N p R w n e u v =
      ∑ j ∈ Finset.Ico 1 n, ∑ l ∈ rows v j, ((l.map (P w)).prod / (H N)^j) *
        (FreezeNorm.a (H N) (u*v) j * row p R n e u v j l) := by
  rw [B,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [FreezeNorm.a,pow_succ]
  unfold H at *
  field_simp

set_option maxHeartbeats 850000 in
theorem coefficient (p w : ℕ) (e : ℝ) (hR : 0 < R) (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ t) (hm : 1 < u*v) (hh : 0 < H N) (hb : H N/2 ≤ Real.log (↑(u*v:ℕ):ℝ)) :
    Holds (gap (u*v) (t*v)) (major N R w n e v)
      (B N p R w n e u v) (B N p R w n e t v) := by
  rw [rewriteB _ _ _ _ _ _ _ hh,rewriteB _ _ _ _ _ _ _ hh,major,
    FreezeHarmonic.weight,Finset.sum_mul]
  refine FreezeControl.sum fun j hj => ?_
  rw [Finset.sum_div,Finset.sum_mul]
  refine FreezeControl.sum fun l hl => ?_
  exact FreezeControl.scale (FreezeSum.control p e hR hu hv hut hm hh hb
    (Finset.mem_Ico.mp hj).2 hl)
    (div_nonneg (TerminalTail.prod_pos _ _) (by positivity))

end BPSW.FreezeBound
end

/- Adapted from BPSW.FreezeFloor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.FreezeFloor

set_option maxHeartbeats 650000 in
theorem bounds {N u v : ℕ} (hN : 2 ≤ N) (hu : 0 < u) (hv : 0 < v)
    (hl : N < u*v) (hh : u*v ≤ 2*N) :
    let t := 2*N/v
    let h := Real.log (↑(2*N:ℕ):ℝ)
    u ≤ t ∧ N < t*v ∧ t*v ≤ 2*N ∧
      h/2 ≤ Real.log (↑(u*v:ℕ):ℝ) ∧ FreezeOrder.gap (u*v) (t*v) ≤ 2/h := by
  dsimp only
  let t := 2*N/v
  let h := Real.log (↑(2*N:ℕ):ℝ)
  have hut : u ≤ t := (Nat.le_div_iff_mul_le hv).mpr hh
  have hmid : u*v ≤ t*v := Nat.mul_le_mul_right v hut
  have hlow : N < t*v := hl.trans_le hmid
  have hup : t*v ≤ 2*N := Nat.div_mul_le_self _ _
  have hpos : 0 < h := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM0 : (0:ℝ) < (↑(u*v:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hu hv)
  have hT0 : (0:ℝ) < (↑(t*v:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : h = Real.log 2 + Real.log N := by
    unfold h
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN0.ne']
  have hlogm : Real.log N ≤ Real.log (↑(u*v:ℕ):ℝ) :=
    Real.log_le_log hN0 (Nat.cast_le.mpr hl.le)
  have hlog2 : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hN)
  have hhalf : h/2 ≤ Real.log (↑(u*v:ℕ):ℝ) := by
    linarith only [hsplit, hlogm, hlog2]
  refine ⟨hut, hlow, hup, hhalf, ?_⟩
  have htlog : Real.log (↑(t*v:ℕ):ℝ) ≤ h := Real.log_le_log hT0 (Nat.cast_le.mpr hup)
  have hmtlog : Real.log (↑(u*v:ℕ):ℝ) ≤ Real.log (↑(t*v:ℕ):ℝ) :=
    Real.log_le_log hM0 (Nat.cast_le.mpr hmid)
  have hlog2_one : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans_eq (by norm_num)
  have hd : Real.log (↑(t*v:ℕ):ℝ) - Real.log (↑(u*v:ℕ):ℝ) ≤ 1 := by
    linarith only [htlog, hlogm, hsplit, hlog2_one]
  have hT_half := hhalf.trans hmtlog
  change FreezeOrder.gap (u*v) (t*v) ≤ 2/h
  calc
    _ ≤ 1 / Real.log (↑(t*v:ℕ):ℝ) :=
      div_le_div_of_nonneg_right hd ((half_pos hpos).le.trans hT_half)
    _ ≤ 1 / (h/2) := one_div_le_one_div_of_le (half_pos hpos) hT_half
    _ = _ := one_div_div h 2

end BPSW.FreezeFloor
end

/- Adapted from BPSW.FreezeFixed in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeFixed

open BPSW.FreezeBound BPSW.ShiftTriangle
variable {N n R u v : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def beta (N p R w n : ℕ) (e : ℝ) (v : ℕ) :=
  B N p R w n e (2*N/v) v

set_option maxHeartbeats 850000 in
noncomputable def budget (n R : ℕ) (e : ℝ) := FreezeHarmonic.C n * FreezeSum.C n R e

set_option maxHeartbeats 850000 in
theorem mass (w R : ℕ) (e : ℝ) (hN : 2 ≤ N) (hh : 6*(n:ℝ) ≤ H N) :
    ∑ v ∈ Finset.Icc 1 (2*N), major N R w n e v / (v:ℝ) ≤ budget n R e := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (FreezeHarmonic.bound (by omega : 2 ≤ 2*N) w n hh) (FreezeSum.positive n R e))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by rw [major,H]; ring

set_option maxHeartbeats 850000 in
theorem price (p w n : ℕ) (e : ℝ) (hN : 2 ≤ N) (hR : 0 < R)
    (hu : 0 < u) (hv : 0 < v) (hl : N < u*v) (hh : u*v ≤ 2*N) :
    |beta N p R w n e v| ≤ major N R w n e v ∧
    |B N p R w n e u v - beta N p R w n e v| ≤ major N R w n e v * (2/H N) := by
  obtain ⟨hut,_,_,hb,hg⟩ := FreezeFloor.bounds hN hu hv hl hh
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  have hc := coefficient (n := n) p w e hR hu hv hut (by omega) hp hb
  exact ⟨hc.right,hc.diff.trans (mul_le_mul_of_nonneg_left hg
    ((abs_nonneg _).trans hc.right))⟩

end BPSW.FreezeFixed
end

/- Adapted from BPSW.MarginDyad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginDyad

variable {f : ℕ → ℝ} {a b : ℕ} {C : ℝ}

set_option maxHeartbeats 850000 in
theorem one (hf : ∀ i, 0 ≤ f i) (a : ℕ)
    (h : ∑ i ∈ Finset.Icc 1 (2^(a+1)), f i ≤ C * (↑(2^(a+1):ℕ):ℝ)) :
    ∑ i ∈ Finset.Ioc (2^a) (2^(a+1)), f i / i ≤ 2*C := by
  have hp : (0:ℝ) < ↑(2^a:ℕ) := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.Ioc (2^a) (2^(a+1)), f i / (↑(2^a:ℕ):ℝ) := by
      exact Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (hf _) hp
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).1.le)
    _ ≤ C * (↑(2^(a+1):ℕ):ℝ) / (↑(2^a:ℕ):ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right (le_trans ?_ h) hp.le
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1,
          (Finset.mem_Ioc.mp hi).2⟩) (fun i _ _ => hf i)
    _ = _ := by rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]; field_simp

set_option maxHeartbeats 850000 in
theorem interval (hf : ∀ i, 0 ≤ f i) (hab : a ≤ b)
    (h : ∀ y : ℕ, 2^a ≤ y → ∑ i ∈ Finset.Icc 1 y, f i ≤ C * y) :
    ∑ i ∈ Finset.Ioc (2^a) (2^b), f i / i ≤ 2*C*↑(b-a:ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hab
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ b)
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hl hu,Finset.sum_union
      (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    refine (add_le_add ih (one hf b (h _ (hl.trans hu)))).trans_eq ?_
    rw [show b+1-a = b-a+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

end BPSW.MarginDyad
end

/- Adapted from BPSW.MarginInitial in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginInitial

open BPSW.ShiftTriangle BPSW.SlotPrice

variable {a w : ℕ}

set_option maxHeartbeats 850000 in
theorem small (w k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ Finset.Icc 1 (2^k), |delta w c i| / i ≤ 2*(6+c)*((k:ℝ)+1) := by
  let f (i : ℕ) := |delta w c i|
  have h := MarginDyad.interval (f := f) (C := 6+c)
    (fun i => abs_nonneg _) (Nat.zero_le k) (fun y _ => FreezeDelta.bound w y hc)
  rw [pow_zero,Nat.sub_zero] at h
  have he := FreezeDelta.bound w 1 hc
  simp only [Finset.Icc_self,Finset.sum_singleton,Nat.cast_one,mul_one] at he
  rw [Finset.Icc_eq_cons_Ioc (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide)),Finset.sum_cons,Nat.cast_one,div_one]
  exact (add_le_add he h).trans (by linarith)

set_option maxHeartbeats 850000 in
theorem bound (ha : 1 ≤ a) :
    ∑ i ∈ Finset.Icc 1 (2^(442*a)), |delta (2^a) (C (2^a)) i| / i ≤
      200000 * ((a:ℝ)+1)^2 := by
  have hw : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨hp,hu⟩ := SlotEuler.upper hw
  have hlog : Real.log (↑(2^a:ℕ):ℝ) ≤ a := by
    rw [Nat.cast_pow,Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ↑(2:ℕ))
    norm_num at h ⊢
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
  have he : 6 + C (2^a) ≤ 200 * ((a:ℝ)+1) := by
    unfold C
    linarith only [hu,hlog,Nat.cast_nonneg (α := ℝ) a]
  have hc : 0 ≤ C (2^a) := div_nonneg zero_le_one hp.le
  refine (small _ _ hc).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  nlinarith only [Nat.cast_nonneg (α := ℝ) a,sq_nonneg (a:ℝ)]

end BPSW.MarginInitial
end

/- Adapted from BPSW.MarginSieve in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassConvolution BPSW.PrimeMask BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarginSieve

set_option maxHeartbeats 650000 in
private theorem base_zero (Y : ℕ) : PrimeSift.base 0 Y 1 0 = Finset.Icc 1 Y := by
  ext u
  simp [PrimeSift.base, Nat.ModEq, Nat.mod_one, Nat.succ_le_iff]

set_option maxHeartbeats 650000 in
private theorem mask_one (w : ℕ) : mask 1 w = MassRough.small w := by
  ext p
  simp only [PrimeMask.mask, MassRough.small, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hd => h.2.ne_one (Nat.dvd_one.mp hd)⟩⟩

set_option maxHeartbeats 650000 in
set_option maxRecDepth 20000 in
private theorem count_upper (w Y : ℕ) (hw : 1 ≤ w) :
    (∑ u ∈ Finset.Icc 1 Y, U w u 1) ≤ (Y:ℝ)*(2*MassClass.V w) + (w:ℝ)^440 := by
  have hbase : PrimeSift.scale 0 Y 1 = (Y:ℝ) := by simp [PrimeSift.scale]
  have hscale : 0 ≤ PrimeSift.scale 0 Y 1 := by rw [hbase]; positivity
  obtain ⟨s, hs, herr⟩ := ShortSieve.uniform w hw (mask 1 w) (prime 1 w)
    (fun _ hp => (PrimeMask.mem.mp hp).2.1) 218 ⟨109, rfl⟩ inv (fun _ hp => limits hp)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hg (q : ℕ) (hq : q ∈ mask 1 w) : 0 ≤ inv q ∧ inv q ≤ 1 :=
    ⟨(limits hq).1, (limits hq).2.1.trans (by norm_num)⟩
  have hV : 0 ≤ MassClass.V w := by
    unfold MassClass.V ShortPair.model
    exact Finset.prod_nonneg fun q hq => sub_nonneg.mpr (hg q hq).2
  have hDiv : MassClass.V w / (1-ShortTail.fee 218) ≤ 2*MassClass.V w := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hV]
  have hmain := (ShortSieve.estimate s hs herr (by linarith only [he]) hg hscale
    (PrimeSift.base 0 Y 1 0) (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors).2
  have hErr : ShortSieve.err s.U
      (ShortCount.price (PrimeSift.base 0 Y 1 0) (fun _ => 1) Nat.primeFactors)
      inv (PrimeSift.scale 0 Y 1) ≤ (w:ℝ)^440 := by
    simpa only [Nat.cast_pow, show 2*218+4 = 440 by decide] using
      (PrimeSift.error (A := 0) (B := Y) 0 s (Nat.zero_le Y) (by decide : 0 < 1))
  have hcount : ShortCount.count (PrimeSift.base 0 Y 1 0)
      (fun _ => 1) Nat.primeFactors (mask 1 w) = ∑ u ∈ Finset.Icc 1 Y, U w u 1 := by
    simp only [base_zero, mask_one, ShortCount.count, U]
  have hb := hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hDiv hscale) hErr)
  simpa only [hcount, hbase] using hb

set_option maxHeartbeats 650000 in
private theorem delta_le (w u : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |ShiftTriangle.delta w c u| ≤ P w u + U w u c := by
  have hp : 0 ≤ P w u := by
    unfold P
    split
    · next hu => exact Real.log_nonneg (by exact_mod_cast hu.1.one_le)
    · exact le_rfl
  have hU : 0 ≤ U w u c := by unfold U; split <;> first | exact hc | exact le_rfl
  change |P w u - U w u c| ≤ _
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hp, abs_neg, abs_of_nonneg hU])

set_option maxHeartbeats 650000 in
theorem mass {w Y : ℕ} (hw : 196 ≤ w) (hY : w^442 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 Y, (P w u + U w u (SlotPrice.C w)) ≤ 9*(Y:ℝ) := by
  let c := SlotPrice.C w
  have hw' : 1 < w := by omega
  obtain ⟨hV, hEuler⟩ := SlotEuler.upper hw'
  have hc : 0 ≤ c := div_nonneg zero_le_one hV.le
  have hcancel : c * MassClass.V w = 1 := div_mul_cancel₀ _ hV.ne'
  have hwR : (196:ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0:ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos hw0
  have hLinear : c ≤ 196*(w:ℝ) := hEuler.trans (by linarith only [hlog, hwR])
  have hsquare : c ≤ (w:ℝ)^2 := hLinear.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hwR hw0.le)
  have hcut : c*(w:ℝ)^440 ≤ (Y:ℝ) := calc
    _ ≤ (w:ℝ)^2*(w:ℝ)^440 := mul_le_mul_of_nonneg_right hsquare (by positivity)
    _ = (w:ℝ)^442 := (pow_add (w:ℝ) 2 440).symm
    _ ≤ _ := by exact_mod_cast hY
  have hU : (∑ u ∈ Finset.Icc 1 Y, U w u c) ≤ 3*(Y:ℝ) := calc
    _ = c * (∑ u ∈ Finset.Icc 1 Y, U w u 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by unfold U; split <;> simp
    _ ≤ c * ((Y:ℝ)*(2*MassClass.V w) + (w:ℝ)^440) :=
      mul_le_mul_of_nonneg_left (count_upper w Y (by omega)) hc
    _ = 2*(Y:ℝ) + c*(w:ℝ)^440 := by
      have he : c*((Y:ℝ)*(2*MassClass.V w)) = 2*(Y:ℝ) := by
        calc
          _ = (c*MassClass.V w)*(2*(Y:ℝ)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      rw [mul_add, he]
    _ ≤ _ := by linarith only [hcut]
  calc
    _ = (∑ u ∈ Finset.Icc 1 Y, P w u) + ∑ u ∈ Finset.Icc 1 Y, U w u c :=
      Finset.sum_add_distrib
    _ ≤ 6*(Y:ℝ) + 3*(Y:ℝ) := add_le_add (TerminalHarmonic.raw w Y) hU
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem bound {w Y : ℕ} (hw : 196 ≤ w) (hY : w^442 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 Y, |ShiftTriangle.delta w (SlotPrice.C w) u| ≤ 9*(Y:ℝ) :=
  (Finset.sum_le_sum fun u _ => delta_le w u (div_nonneg zero_le_one
    (SlotEuler.upper (show 1 < w by omega)).1.le)).trans (mass hw hY)

end BPSW.MarginSieve
end

/- Adapted from BPSW.MarginCut in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginCut

open BPSW.SlotPrice BPSW.ShiftTriangle

set_option maxHeartbeats 850000 in
def lost (b k : ℕ) : Finset ℕ :=
  Finset.Icc 1 (2^k) ∪ Finset.Ioc (2^(b/2-k)) (2^(b/2+k)) ∪
    Finset.Ioc (2^(b-k-1)) (2^b)

set_option maxHeartbeats 850000 in
noncomputable def fee (a k : ℕ) := 200000 * ((a:ℝ)+1)^2 + 18*(4*(k:ℝ)+1)

variable {a k b : ℕ} {f : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem split (ha : a ≤ k) (hk : 2*k+2 ≤ b/2)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ y : ℕ, 2^a ≤ y → ∑ i ∈ Finset.Icc 1 y, f i ≤ 9 * y) :
    ∑ i ∈ lost b k, f i / i ≤
      (∑ i ∈ Finset.Icc 1 (2^a), f i / i) + 18*(4*(k:ℝ)+1) := by
  have add (l r : ℕ) (hl : a ≤ l) (hr : l ≤ r) :
      ∑ i ∈ Finset.Ioc (2^l) (2^r), f i / i ≤ 18 * ↑(r-l:ℕ) := by
    have hh := MarginDyad.interval (C := 9) hf hr (fun y hy =>
      h y ((Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hy))
    norm_num at hh
    exact hh

  have hu (s t : Finset ℕ) :
      ∑ i ∈ s ∪ t, f i / i ≤ (∑ i ∈ s, f i / i) + ∑ i ∈ t, f i / i :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (s := s ∩ t)
      fun i _ => div_nonneg (hf i) (Nat.cast_nonneg _))).trans_eq
        Finset.sum_union_inter
  have hs : Finset.Icc 1 (2^k:ℕ) = Finset.Icc 1 (2^a) ∪ Finset.Ioc (2^a) (2^k) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hp : (0:ℕ) < 2^a := by positivity
    ext i
    simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
    omega
  rw [lost,hs]
  refine (hu _ _).trans ((add_le_add (hu _ _) (add _ _ (by omega) (by omega))).trans ?_)
  refine (add_le_add (add_le_add ((hu _ _).trans (add_le_add le_rfl (add a k le_rfl ha)))
    (add _ _ (by omega) (by omega))) le_rfl).trans ?_
  rw [show b/2+k-(b/2-k) = 2*k by omega,show b-(b-k-1) = k+1 by omega]
  have he : (↑(k-a:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  push_cast
  linarith only [he]

set_option maxHeartbeats 850000 in
theorem total (hw : 196 ≤ 2^a) (ha : 442*a ≤ k) (hk : 2*k+2 ≤ b/2) :
    ∑ i ∈ lost b k, |delta (2^a) (C (2^a)) i| / i ≤ fee a k := by
  have hp : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega,pow_zero] at hw
    omega
  have hh (y : ℕ) (hy : 2^(442*a) ≤ y) := MarginSieve.bound hw
    (show (2^a)^442 ≤ y by rw [← pow_mul,mul_comm a]; exact hy)
  exact (split ha hk (fun i => abs_nonneg _) hh).trans (add_le_add (MarginInitial.bound hp) le_rfl)

end BPSW.MarginCut
end

/- Adapted from BPSW.StairPartition in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairPartition

open BPSW.MarginCut

set_option maxHeartbeats 850000 in
def indices (b k : ℕ) := Finset.Ico k (b/2-k) ∪ Finset.Ico (b/2+k) (b-k-1)

variable {a b k : ℕ}

set_option maxHeartbeats 850000 in
theorem telescope (f : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g) (hab : a ≤ b) :
    (∑ u ∈ Finset.Ioc (g a) (g b), f u) =
      ∑ i ∈ Finset.Ico a b, ∑ u ∈ Finset.Ioc (g i) (g (i+1)), f u := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (hg hab) (hg (Nat.le_succ b)),
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.sum_Ico_succ_top hab,ih]

set_option maxHeartbeats 850000 in
private theorem disj (b k : ℕ) :
    Disjoint (Finset.Ico k (b/2-k)) (Finset.Ico (b/2+k) (b-k-1)) := by
  simp only [Finset.disjoint_left,Finset.mem_Ico]
  omega

set_option maxHeartbeats 850000 in
theorem dyads (f : ℕ → ℝ) (hk : 2*k+2 ≤ b/2) :
    (∑ u ∈ Finset.Icc 1 (2^b) \ lost b k, f u) =
      ∑ i ∈ indices b k, ∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), f u := by
  have hg : Monotone fun i : ℕ => (2:ℕ)^i := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have h1 := hg (by omega : k ≤ b/2-k)
  have h2 := hg (by omega : b/2-k ≤ b/2+k)
  have h3 := hg (by omega : b/2+k ≤ b-k-1)
  have h4 := hg (by omega : b-k-1 ≤ b)
  dsimp only at h1 h2 h3 h4
  have he : Finset.Icc 1 (2^b) \ lost b k =
      Finset.Ioc (2^k) (2^(b/2-k)) ∪ Finset.Ioc (2^(b/2+k)) (2^(b-k-1)) := by
    ext x
    simp only [lost,Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
    have hp : (0:ℕ) < 2^k := by positivity
    omega
  rw [he,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le h2),indices,
    Finset.sum_union (disj b k)]
  exact congrArg₂ (· + ·) (telescope f _ hg (by omega : k ≤ b/2-k))
    (telescope f _ hg (by omega : b/2+k ≤ b-k-1))

set_option maxHeartbeats 850000 in
theorem card (b k : ℕ) : (indices b k).card ≤ b := by
  rw [indices,Finset.card_union_of_disjoint
    (disj b k),Nat.card_Ico,Nat.card_Ico]
  omega

end BPSW.StairPartition
end

/- Adapted from BPSW.StairGeometry in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.StairGeometry

set_option maxHeartbeats 650000 in
theorem endpoints {N H J a c : ℕ} (ha : 0 < a) (hac : a < c)
    (hN : N = H*J) (hHa : H ≤ a) (hcH : c ≤ 2*H)
    (hround : a ≤ (c-a)*(2*(N/a)+1)) :
    N/a ≤ J ∧ J ≤ 2*N/c ∧ 2*N/c ≤ 2*(N/a) := by
  let V := N/a
  let B := 2*N/c
  change V ≤ J ∧ J ≤ B ∧ B ≤ 2*V
  have hc : 0 < c := ha.trans hac
  have hNa : N ≤ J*a := calc
    _ = J*H := by rw [hN, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left J hHa
  have hV : V ≤ J := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha).mpr
    (hNa.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self J) ha)))
  have hB : J ≤ B := (Nat.le_div_iff_mul_le hc).mpr (calc
    _ ≤ J*(2*H) := Nat.mul_le_mul_left J hcH
    _ = _ := by rw [hN]; ring)
  have he : N < (V+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self V)
  have hcb : 2*((V+1)*a) ≤ (2*V+1)*c := calc
    _ = (2*V+1)*a+a := by ring
    _ ≤ (2*V+1)*a+(c-a)*(2*V+1) := Nat.add_le_add_left hround _
    _ = (2*V+1)*(a+(c-a)) := by ring
    _ = _ := by rw [show a+(c-a) = c by omega]
  exact ⟨hV, hB, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc).mpr
    ((Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 2)).trans_le hcb))⟩

set_option maxHeartbeats 650000 in
theorem inside {N a c u v : ℕ} (ha : 0 < a) (hac : a < c) (hu : a < u) (huc : u ≤ c)
    (hv : v ∈ Finset.Ioc (N/a) (2*N/c)) :
    N < u*v ∧ u*v ≤ 2*N := by
  obtain ⟨hvl, hvu⟩ := Finset.mem_Ioc.mp hv
  have hN : N < a*v := by
    simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul ha).mp hvl
  have hX : c*v ≤ 2*N := by
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le (ha.trans hac)).mp hvu
  exact ⟨hN.trans_le (Nat.mul_le_mul_right v hu.le),
    (Nat.mul_le_mul_right v huc).trans hX⟩

set_option maxHeartbeats 650000 in
theorem outside {N a c Q u v : ℕ} (ha : 0 < a) (hac : a < c) (hQ : 0 < Q)
    (hwidth : Q*(c-a) ≤ a) (hu : a < u) (huc : u ≤ c)
    (_hlo : N < u*v) (hhi : u*v ≤ 2*N) (hv : v ∉ Finset.Ioc (N/a) (2*N/c)) :
    (v ≤ N/a ∧ Q*(u*v-N) ≤ N) ∨ (2*N/c < v ∧ Q*(2*N-u*v) < 2*N) := by
  by_cases hv' : v ≤ N/a
  · have hav : a*v ≤ N := by
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le ha).mp hv'
    have hleft : u*v - N ≤ (u-a)*v := by
      rw [Nat.sub_mul]
      omega
    refine Or.inl ⟨hv', ?_⟩
    calc
      _ ≤ Q*((u-a)*v) := Nat.mul_le_mul_left Q hleft
      _ = (Q*(u-a))*v := by ring
      _ ≤ a*v := Nat.mul_le_mul_right v
        ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_right huc a)).trans hwidth)
      _ ≤ _ := hav
  · have hvB : 2*N/c < v := lt_of_not_ge fun h => hv (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hv', h⟩)
    have hcv : 2*N < c*v := by
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul (ha.trans hac)).mp hvB
    have hright : 2*N - u*v < (c-u)*v := by
      rw [Nat.sub_mul]
      omega
    refine Or.inr ⟨hvB, ?_⟩
    calc
      _ < Q*((c-u)*v) := Nat.mul_lt_mul_of_pos_left hright hQ
      _ = (Q*(c-u))*v := by ring
      _ ≤ a*v := Nat.mul_le_mul_right v
        ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_left hu.le c)).trans hwidth)
      _ ≤ _ := (Nat.mul_le_mul_right v hu.le).trans hhi

end BPSW.StairGeometry
end

/- Adapted from BPSW.StairGap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairGap

variable {x y a c Q H J N u : ℕ}

set_option maxHeartbeats 850000 in
theorem gap (M : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hw : Q*(y-x) ≤ x) :
    Q*(M/x - M/y) ≤ M/x + Q := by
  have hy : 0 < y := hx.trans_le hxy
  have he : y * (M/x - M/y) ≤ (y-x)*(M/x) + y := by
    have hu := Nat.div_mul_le_self M x
    have hr := Nat.mod_lt M hy
    have hh := Nat.mod_add_div M y
    rw [Nat.mul_sub,Nat.sub_mul]
    have h1 := Nat.mul_le_mul_right (M/x) hxy
    rw [mul_comm (M/x)] at hu
    omega
  apply Nat.le_of_mul_le_mul_left _ hy
  rw [mul_left_comm y Q, mul_add y]
  refine (Nat.mul_le_mul_left Q he).trans ?_
  rw [mul_add,← mul_assoc,mul_comm Q y]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hw.trans hxy)) _

set_option maxHeartbeats 850000 in
theorem omitted (hj : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J)
    (hHa : H ≤ a) (hu : a < u) (huc : u ≤ c) (hw : Q*(c-a) ≤ a) :
    Q * ((Finset.Ioc (N/u) (2*N/u)) \ Finset.Ioc (N/a) (2*N/c)).card ≤ 4*J := by
  have ha := hh.trans_le hHa
  have hp := ha.trans hu
  have h1 := gap N ha hu.le
    ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_right huc a)).trans hw)
  have h2 := gap (2*N) hp huc
    ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_left hu.le c)).trans (hw.trans hu.le))

  have h3 : N/a ≤ J := by
    refine le_trans (Nat.div_le_div_left hHa hh) ?_
    rw [hj,Nat.mul_div_cancel_left _ hh]
  have h4 : 2*N/u ≤ 2*J := by
    refine le_trans (Nat.div_le_div_left (hHa.trans hu.le) hh) ?_
    rw [hj,mul_left_comm,Nat.mul_div_cancel_left _ hh]
  have he : Finset.Ioc (N/u) (2*N/u) \ Finset.Ioc (N/a) (2*N/c) ⊆
      Finset.Ioc (N/u) (N/a) ∪ Finset.Ioc (2*N/c) (2*N/u) := by
    intro v hv
    simp only [Finset.mem_sdiff,Finset.mem_Ioc,Finset.mem_union] at hv ⊢
    omega
  refine (Nat.mul_le_mul_left Q ((Finset.card_le_card he).trans (Finset.card_union_le _ _))).trans ?_
  rw [Nat.card_Ioc,Nat.card_Ioc,mul_add]
  omega

end BPSW.StairGap
end

/- Adapted from BPSW.StairGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairGrid

open BPSW.StairPartition

set_option maxHeartbeats 850000 in
def edge (H Q j : ℕ) := H + j*(H/Q)
set_option maxHeartbeats 850000 in
def strip (H Q j : ℕ) := Finset.Ioc (edge H Q j) (edge H Q (j+1))

variable {H J Q j N : ℕ}

set_option maxHeartbeats 850000 in
theorem bands (hQ : Q ∣ H) (f : ℕ → ℝ) :
    (∑ u ∈ Finset.Ioc H (2*H), f u) =
      ∑ j ∈ Finset.range Q, ∑ u ∈ strip H Q j, f u := by
  have hg : Monotone (edge H Q) := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hh := telescope f (edge H Q) hg (Nat.zero_le Q)
  rw [show edge H Q 0 = H by simp [edge],show edge H Q Q = 2*H by
    rw [edge,Nat.mul_div_cancel' hQ,two_mul],← Finset.range_eq_Ico] at hh
  exact hh

set_option maxHeartbeats 850000 in
theorem limits (hh : 0 < H) (hQ : Q ∣ H) (hj : j < Q) :
    H ≤ edge H Q j ∧ edge H Q j < edge H Q (j+1) ∧ edge H Q (j+1) ≤ 2*H ∧
    Q*(edge H Q (j+1)-edge H Q j) = H := by
  have he := Nat.mul_div_cancel' hQ
  have hp : 0 < H/Q := Nat.pos_of_mul_pos_left (show 0 < Q*(H/Q) by omega)
  have hl := Nat.mul_le_mul_right (H/Q) hj
  change (j+1)*(H/Q) ≤ Q*(H/Q) at hl
  have hx : edge H Q (j+1) = edge H Q j + H/Q := by rw [edge,edge,add_mul,one_mul,add_assoc]
  rw [hx,Nat.add_sub_cancel_left,he]
  unfold edge
  rw [add_mul,one_mul] at hl
  omega

end BPSW.StairGrid
end

/- Adapted from BPSW.StairError in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairError

open BPSW.StairGrid

variable {N H J Q a c u : ℕ} {F : ℕ → ℕ → ℝ} {D : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def piece (N a c : ℕ) (F : ℕ → ℕ → ℝ) (u : ℕ) :=
  ∑ v ∈ Finset.Ioc (N/a) (2*N/c), F u v

set_option maxHeartbeats 850000 in
noncomputable def full (N : ℕ) (F : ℕ → ℕ → ℝ) (u : ℕ) :=
  ∑ v ∈ Finset.Ioc (N/u) (2*N/u), F u v

set_option maxHeartbeats 850000 in
theorem inner (hN : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J) (hq : 0 < Q)
    (hHa : H ≤ a) (hu : a < u) (huc : u ≤ c) (hw : Q*(c-a) ≤ a)
    (ha : 0 ≤ A) (hf : ∀ v ∈ Finset.Ioc (N/u) (2*N/u), |F u v| ≤ A) :
    |full N F u - piece N a c F u| ≤ 4*(J:ℝ)/Q * A := by
  let S := Finset.Ioc (N/u) (2*N/u)
  let T := Finset.Ioc (N/a) (2*N/c)
  have he : T ⊆ S := Finset.Ioc_subset_Ioc
    (Nat.div_le_div_left hu.le (hh.trans_le hHa)) (Nat.div_le_div_left huc ((hh.trans_le hHa).trans hu))
  have hc : ((S \ T).card:ℝ) ≤ 4*(J:ℝ)/Q := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast StairGap.omitted hN hh hQ hHa hu huc hw

  rw [full,piece,← Finset.sum_sdiff_eq_sub he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := S \ T) (fun v hv => hf v (Finset.mem_sdiff.mp hv).1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc ha

set_option maxHeartbeats 850000 in
noncomputable def rectangles (N H Q : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ j ∈ Finset.range Q, ∑ u ∈ strip H Q j,
    piece N (edge H Q j) (edge H Q (j+1)) F u

set_option maxHeartbeats 850000 in
theorem band (hN : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J) (hq : 0 < Q) (hd : Q ∣ H)
    (ha : 0 ≤ A) (hf : ∀ u ∈ Finset.Ioc H (2*H), ∀ v ∈ Finset.Ioc (N/u) (2*N/u),
      |F u v| ≤ A * |D u|)
    (hs : ∑ u ∈ Finset.Icc 1 (2*H), |D u| ≤ 9 * (↑(2*H:ℕ):ℝ)) :
    |(∑ u ∈ Finset.Ioc H (2*H), full N F u) - rectangles N H Q F| ≤
      72*A*N/Q := by
  let L := 4*(J:ℝ)/Q
  calc
    _ ≤ ∑ u ∈ Finset.Ioc H (2*H), L * (A * |D u|) := by
      rw [bands hd,bands hd,rectangles,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [← Finset.sum_sub_distrib]
      obtain ⟨hl,_,hr,he⟩ := limits hh hd (Finset.mem_range.mp hj)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      obtain ⟨hu',hu''⟩ := Finset.mem_Ioc.mp hu
      exact inner hN hh hQ hq hl hu' hu'' (he.le.trans hl) (by positivity)
        (hf u (Finset.Ioc_subset_Ioc hl hr hu))
    _ ≤ L * (A * (9 * (↑(2*H:ℕ):ℝ))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold L; positivity)
      apply mul_le_mul_of_nonneg_left _ ha
      refine le_trans ?_ hs
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1,
          (Finset.mem_Ioc.mp hi).2⟩) (fun _ _ _ => abs_nonneg _)
    _ = _ := by unfold L; rw [hN]; push_cast; ring

end BPSW.StairError
end

/- Adapted from BPSW.StairBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.StairBand

set_option maxHeartbeats 650000 in
private theorem indices_cases {b k i : ℕ} (hi : i ∈ StairPartition.indices b k) :
    (k ≤ i ∧ i < b/2-k) ∨ (b/2+k ≤ i ∧ i < b-k-1) := by
  simpa only [StairPartition.indices, Finset.mem_union, Finset.mem_Ico] using hi

set_option maxHeartbeats 650000 in
theorem bounds {b k i : ℕ} (hk : 2*k+2 ≤ b/2) (hi : i ∈ StairPartition.indices b k) :
    let H : ℕ := 2^i
    let N : ℕ := 2^(b-1)
    let J : ℕ := 2^(b-1-i)
    N = H*J ∧ 2^k ≤ H ∧ 2*2^k ≤ J ∧ H ≤ 2^b ∧ 2*H ≤ 2*N := by
  have hc := indices_cases hi
  have hil : k ≤ i := by omega
  have hiu : i ≤ b-1 := by omega
  have hj : k+1 ≤ b-1-i := by omega
  change (2:ℕ)^(b-1) = 2^i * 2^(b-1-i) ∧ 2^k ≤ 2^i ∧ 2*2^k ≤ 2^(b-1-i) ∧
    2^i ≤ 2^b ∧ 2*2^i ≤ 2*2^(b-1)
  refine ⟨?_, Nat.pow_le_pow_right (by decide) hil, ?_,
    Nat.pow_le_pow_right (by decide) (by omega),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hiu)⟩
  · rw [← pow_add, show i+(b-1-i) = b-1 by omega]
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hj

set_option maxHeartbeats 650000 in
theorem separated {b k i V : ℕ} (hk : 2*k+2 ≤ b/2) (hi : i ∈ StairPartition.indices b k)
    (he : Even b) (hV : V ≤ 2^(b-1-i)) (hJ : 2^(b-1-i) ≤ 2*V) :
    (2:ℕ)^(2*k)*2^i ≤ V ∨ 2^(2*k)*V ≤ 2^i := by
  have hb : 2*(b/2) = b := by
    obtain ⟨q, hq⟩ := he
    omega
  rcases indices_cases hi with h | h
  · left
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = (2:ℕ)^(2*k+i+1) := by rw [← pow_add, pow_succ']
      _ ≤ 2^(b-1-i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := hJ
  · right
    calc
      _ ≤ (2:ℕ)^(2*k)*2^(b-1-i) := Nat.mul_le_mul_left _ hV
      _ = 2^(2*k+(b-1-i)) := (pow_add 2 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.StairBand
end

/- Adapted from BPSW.MarginTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginTail

open BPSW.MassConvolution BPSW.FreezeHarmonic

variable {x j n : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem raw (w j : ℕ) (hx : 1 ≤ x) :
    (∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), (l.map (P w)).prod) ≤
      6 * x * (Real.log x + 6*j)^j := by
  let S := ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), (l.map (P w)).prod
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => TerminalTail.prod_pos _ _
  have he : S = ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), TerminalTail.clipped w x l := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hv
    obtain ⟨hlen,hprod⟩ := (mem hp).mp hl
    have hh := positive hp hl
    cases l with
    | nil => simp at hlen
    | cons q l =>
      have hq := hh q (by simp)
      rw [List.prod_cons] at hprod
      exact (if_pos ((Nat.le_mul_of_pos_left l.prod hq).trans (hprod.le.trans hu))).symm
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  refine (le_mul_of_one_le_left hs hf).trans ?_
  rw [he]
  exact TerminalTail.restricted w j hx le_rfl

set_option maxHeartbeats 850000 in
theorem slice (w : ℕ) (hx : 1 ≤ x) (hh : 0 < h) (hl : Real.log x ≤ h)
    (hn : 6*(n:ℝ) ≤ h) (hj : j ∈ Finset.Ico 1 n) :
    (∑ v ∈ Finset.Icc 1 x, (∑ l ∈ rows v j, (l.map (P w)).prod) / h^j) ≤
      6 * x * (2:ℝ)^n / h := by
  obtain ⟨hj,hjn⟩ := Finset.mem_Ico.mp hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hk : k ≤ n := by omega
  have hx' := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  have hk' : (k:ℝ) ≤ n := Nat.cast_le.mpr hk
  have hu : Real.log x + 6*k ≤ 2*h := by linarith
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right ((raw w k hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_pow,pow_succ,← mul_assoc,mul_comm (h^k) h,mul_div_mul_right _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hk) (by positivity)) hh.le

set_option maxHeartbeats 850000 in
theorem bound (w : ℕ) (hx : 1 ≤ x) (hh : 0 < h) (hl : Real.log x ≤ h)
    (hn : 6*(n:ℝ) ≤ h) :
    (∑ v ∈ Finset.Icc 1 x, weight h w n v) ≤ (6 * C n / h) * x := by
  unfold weight
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j hj => slice w hx hh hl hn hj)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n-1 ≤ n+1 by omega))
    (by positivity)).trans_eq ?_
  unfold C
  ring

end BPSW.MarginTail
end

/- Adapted from BPSW.MarginPoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.MarginPoint

set_option maxHeartbeats 650000 in
private theorem rows_bound (w : ℕ) {v j : ℕ} (hv : 0 < v) (hj : 1 ≤ j) :
    (∑ l ∈ rows v j, (l.map (P w)).prod) ≤ (Real.log v)^j := by
  have h0 : 0 < j := hj
  have hlog : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  calc
    _ ≤ ∑ l ∈ rows v j, others (P w) 0 l * Real.log v := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hd := SlotDivisors.member hv hl h0
      have hentry : P w (entry 0 l) ≤ Real.log v := by
        unfold P
        split
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
            (Nat.cast_le.mpr (Nat.le_of_dvd hv (Nat.mem_divisors.mp hd).1))
        · exact hlog
      have hi := h0.trans_eq ((SlotRows.mem hv).mp hl).1.symm
      rw [← SlotAxis.restore (P w) hi]
      exact mul_le_mul_of_nonneg_left hentry (SlotDivisors.pos w 0 l)
    _ = (∑ l ∈ rows v j, others (P w) 0 l) * Real.log v := (Finset.sum_mul ..).symm
    _ ≤ (Real.log v)^(j-1)*Real.log v :=
      mul_le_mul_of_nonneg_right (SlotProduct.sum_other w hv hj h0) hlog
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hj]

set_option maxHeartbeats 650000 in
theorem bound {h : ℝ} {v : ℕ} (hh : 0 < h) (hv : 0 < v) (hlog : Real.log v ≤ h)
    (w n : ℕ) : FreezeHarmonic.weight h w n v ≤ (n:ℝ) := by
  have hvlog : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  unfold FreezeHarmonic.weight
  calc
    _ ≤ ∑ _j ∈ Finset.Ico 1 n, (1:ℝ) := by
      refine Finset.sum_le_sum fun j hj => (div_le_one (pow_pos hh j)).mpr ?_
      exact (rows_bound w hv (Finset.mem_Ico.mp hj).1).trans (pow_le_pow_left₀ hvlog hlog j)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_one]
      exact Nat.cast_le.mpr (Nat.sub_le n 1)

set_option maxHeartbeats 650000 in
theorem one (h : ℝ) (w n : ℕ) : FreezeHarmonic.weight h w n 1 = 0 := by
  unfold FreezeHarmonic.weight
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := (Finset.mem_Ico.mp hj).1
  have hsum : (∑ l ∈ rows 1 j, (l.map (P w)).prod) ≤ 0 := by
    simpa only [Nat.cast_one, Real.log_one, zero_pow (Nat.ne_of_gt hj')] using
      rows_bound w (by decide : 0 < (1:ℕ)) hj'
  have h0 : 0 ≤ ∑ l ∈ rows 1 j, (l.map (P w)).prod := by
    refine Finset.sum_nonneg fun l _ => List.prod_nonneg fun x hx => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact SlotDivisors.nonneg w q
  rw [le_antisymm hsum h0, zero_div]

end BPSW.MarginPoint
end

/- Adapted from BPSW.FreezeSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.MassConvolution

namespace BPSW.FreezeSupport

set_option maxHeartbeats 650000 in
private theorem factor_zero {w q a : ℕ} (hq : q.Prime) (hw : q ≤ w) (hd : q ∣ a) :
    P w a = 0 := by
  unfold P
  split
  · next ha =>
      have he := (Nat.dvd_prime_two_le ha.1 hq.two_le).mp hd
      exact False.elim ((not_le_of_gt ha.2) (he ▸ hw))
  · rfl

set_option maxHeartbeats 650000 in
private theorem product_zero {w q : ℕ} (hq : q.Prime) (hw : q ≤ w) (l : List ℕ)
    (hd : q ∣ l.prod) : (l.map (P w)).prod = 0 := by
  induction l with
  | nil =>
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | hl
    · simp only [List.map_cons, List.prod_cons, factor_zero hq hw ha, zero_mul]
    · simp only [List.map_cons, List.prod_cons, ih hl, mul_zero]

set_option maxHeartbeats 650000 in
theorem row {v w j : ℕ} {l : List ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (hl : l ∈ rows v j) :
    (l.map (P w)).prod = 0 := by
  obtain ⟨q, hq, hqv⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hqI, hprime⟩ := Finset.mem_filter.mp hq
  have hwq := (Finset.mem_Icc.mp hqI).2
  have hp := ((SlotRows.mem hv).mp hl).2
  exact product_zero hprime hwq l (hp.symm ▸ Nat.dvd_of_mem_primeFactors hqv)

set_option maxHeartbeats 650000 in
theorem weight {v w : ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (h : ℝ) (n : ℕ) :
    FreezeHarmonic.weight h w n v = 0 := by
  unfold FreezeHarmonic.weight
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero (fun l hl => row hv hd hl), zero_div]

set_option maxHeartbeats 650000 in
theorem beta {v w : ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (N p R n : ℕ) (e : ℝ) :
    FreezeFixed.beta N p R w n e v = 0 := by
  rw [FreezeFixed.beta, ShiftTriangle.B]
  apply mul_eq_zero.mpr
  right
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero (fun l hl => by rw [row hv hd hl, zero_mul]), mul_zero]

end BPSW.FreezeSupport
end

/- Adapted from BPSW.MarginBeta in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginBeta

open BPSW.FreezeBound BPSW.FreezeFixed

variable {N v n R y : ℕ}

set_option maxHeartbeats 850000 in
theorem large (_hN : 2 ≤ N) (hv : v ∈ Finset.Icc 1 (2*N)) :
    N < (2*N/v)*v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have he := Nat.mod_add_div (2*N) v
  have hr := Nat.mod_lt (2*N) hl
  have hpos : 1 ≤ 2*N/v := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hu)
  have ht := Nat.le_mul_of_pos_right v hpos
  rw [mul_comm (2*N/v)]
  omega

set_option maxHeartbeats 850000 in
theorem point (hN : 2 ≤ N) (hR : 0 < R) (hv : v ∈ Finset.Icc 1 (2*N))
    (p w n : ℕ) (e : ℝ) :
    |beta N p R w n e v| ≤ major N R w n e v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have hpos : 1 ≤ 2*N/v := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hu)
  exact (price p w n e hN hR hpos hl (large hN hv) (Nat.div_mul_le_self _ _)).1

set_option maxHeartbeats 850000 in
theorem bounded (hN : 2 ≤ N) (hR : 0 < R) (hv : v ∈ Finset.Icc 1 (2*N))
    (p w n : ℕ) (e : ℝ) :
    |beta N p R w n e v| ≤ n * FreezeSum.C n R e := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  exact (point hN hR hv p w n e).trans (mul_le_mul_of_nonneg_right
    (MarginPoint.bound hp hl (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)) w n)
    (FreezeSum.positive _ _ _))

set_option maxHeartbeats 850000 in
theorem initial (hN : 2 ≤ N) (hR : 0 < R) (hn : 6*(n:ℝ) ≤ H N)
    (hy : 1 ≤ y) (hu : y ≤ 2*N) (p w : ℕ) (e : ℝ) :
    ∑ v ∈ Finset.Icc 1 y, |beta N p R w n e v| ≤
      (6 * budget n R e / H N) * y := by
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  refine (Finset.sum_le_sum (s := Finset.Icc 1 y) (fun v hv =>
    point hN hR (Finset.Icc_subset_Icc le_rfl hu hv) p w n e)).trans ?_
  unfold major
  rw [← Finset.sum_mul]
  have hl : Real.log y ≤ H N := Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)
  exact (mul_le_mul_of_nonneg_right (MarginTail.bound w hy hp hl hn)
    (FreezeSum.positive _ _ _)).trans_eq (by unfold budget; ring)

end BPSW.MarginBeta
end

/- Adapted from BPSW.StairTriangle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairTriangle

open BPSW.SlotReplace BPSW.ShiftTriangle BPSW.MarginCut BPSW.StairPartition BPSW.StairError

set_option maxHeartbeats 850000 in
noncomputable def term (G D B : Weight) (u v : ℕ) := G (u*v) * D u * B v

set_option maxHeartbeats 850000 in
noncomputable def stair (N b k Q : ℕ) (F : ℕ → ℕ → ℝ) :=
  (1/(N:ℝ)) * ∑ i ∈ indices b k, rectangles N (2^i) Q F

variable {N b k q : ℕ} {G D B : Weight} {A : ℝ}

set_option maxHeartbeats 850000 in
theorem expand (G D B : Weight) (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) :
    tri N G (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) =
      (1/(N:ℝ)) * ∑ i ∈ indices b k,
        ∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), full N (term G D B) u := by
  have he : 2*N = 2^b := by
    rw [hN,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [tri,← dyads _ hk,← he,Finset.sdiff_eq_filter,Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hp := (Finset.mem_Icc.mp hu).1
  by_cases h : u ∈ lost b k
  · simp [h]
  simp only [if_neg h,if_pos h]
  have hset : Finset.Ioc (N/u) (2*N/u) =
      (Finset.Icc 1 (2*N/u)).filter (fun v => N < u*v) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Icc,Nat.div_lt_iff_lt_mul hp,
      mul_comm v u]
    have he' : N < u*v → 1 ≤ v := by
      intro hx
      exact Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hx)
    exact ⟨fun ⟨h1,h2⟩ => ⟨⟨he' h1,h2⟩,h1⟩,fun ⟨h1,h2⟩ => ⟨h2,h1.2⟩⟩
  rw [full,hset,Finset.sum_filter]
  rfl

set_option maxHeartbeats 850000 in
theorem price (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k) (ha : 0 ≤ A)
    (hf : ∀ u v : ℕ, 0 < u → v ∈ Finset.Ioc (N/u) (2*N/u) → |term G D B u v| ≤ A * |D u|)
    (hs : ∀ y : ℕ, 2^k ≤ y → ∑ u ∈ Finset.Icc 1 y, |D u| ≤ 9 * y) :
    |tri N G (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) -
      stair N b k (2^q) (term G D B)| ≤ 72*A*b/(↑(2^q:ℕ):ℝ) := by
  have hn : 0 < N := by rw [hN]; positivity
  rw [expand G D B hN hk,stair,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 1/(N:ℝ)),← Finset.sum_sub_distrib]
  let L := 72*A*N/(↑(2^q:ℕ):ℝ)
  have he (i : ℕ) (hi : i ∈ indices b k) :
      |(∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), full N (term G D B) u) -
        rectangles N (2^i) (2^q) (term G D B)| ≤ L := by
    obtain ⟨hj,hH,hJ,_,_⟩ := StairBand.bounds hk hi
    have hqi : q ≤ i := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hH)
    rw [pow_succ']
    exact band (hN.trans hj) (by positivity)
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hq)).trans hJ)
      (by positivity) (pow_dvd_pow 2 hqi) ha
      (fun u hu v hv => hf u v ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hv)
      (hs _ (hH.trans (Nat.le_mul_of_pos_left _ (by decide))))
  refine le_trans (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)) (by positivity)) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hl : 0 ≤ L := by unfold L; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card b k)) hl) (by positivity)).trans_eq ?_
  unfold L
  field_simp

end BPSW.StairTriangle
end

/- Adapted from BPSW.MarginRemove in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginRemove

open BPSW.SlotReplace BPSW.ShiftTriangle

variable {N : ℕ} {G D B : Weight} {A K : ℝ}

set_option maxHeartbeats 850000 in
theorem estimate (hN : 0 < N) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hb : ∀ y : ℕ, 1 ≤ y → y ≤ 2*N → ∑ v ∈ Finset.Icc 1 y, |B v| ≤ K*y)
    (D : Weight) (S : Finset ℕ) :
    |tri N G D (fun _ => B) - tri N G (fun u => if u ∈ S then 0 else D u) (fun _ => B)| ≤
      2*A*K * ∑ u ∈ S, |D u| / u := by
  let F (u v : ℕ) := if N < u*v then G (u*v) * D u * B v else 0
  let L := A*K*(↑(2*N:ℕ):ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have he : tri N G D (fun _ => B) - tri N G (fun u => if u ∈ S then 0 else D u) (fun _ => B) =
      (1/(N:ℝ)) * ∑ u ∈ (Finset.Icc 1 (2*N)).filter (· ∈ S), ∑ v ∈ Finset.Icc 1 (2*N/u), F u v := by
    rw [tri,tri,← mul_sub,← Finset.sum_sub_distrib,Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u ∈ S <;> simp [h,F]

  have hrow (u : ℕ) (hu : u ∈ Finset.Icc 1 (2*N)) :
      |∑ v ∈ Finset.Icc 1 (2*N/u), F u v| ≤ L*(|D u| / u) := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Icc.mp hu
    have hy : 1 ≤ 2*N/u := (Nat.le_div_iff_mul_le hl').mpr (by simpa using hu')
    have hq : (↑(2*N/u:ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)/u := Nat.cast_div_le
    calc
      _ ≤ ∑ v ∈ Finset.Icc 1 (2*N/u), |F u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.Icc 1 (2*N/u), A * |D u| * |B v| := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h := (Nat.le_div_iff_mul_le hl').mp (Finset.mem_Icc.mp hv).2
        unfold F
        split
        · next h0 =>
          rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg _ (Finset.mem_Ioc.mpr ⟨h0,(mul_comm _ _).le.trans h⟩))
              (abs_nonneg _)) (abs_nonneg _)
        · rw [abs_zero]; positivity
      _ ≤ A * |D u| * (K * ((↑(2*N:ℕ):ℝ)/u)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hb _ hy (Nat.div_le_self _ _)).trans
          (mul_le_mul_of_nonneg_left hq hk)) (by positivity)
      _ = _ := by unfold L; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := (Finset.Icc 1 (2*N)).filter (· ∈ S)) (fun u hu => hrow u (Finset.mem_filter.mp hu).1))
  rw [← Finset.mul_sum] at hh
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Icc 1 (2*N)).filter (· ∈ S))
    (t := S) (f := fun u => |D u| / u) (fun u h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht hl))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  unfold L
  push_cast
  field_simp

end BPSW.MarginRemove
end

/- Adapted from BPSW.MarginScales in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.MarginScales

set_option maxHeartbeats 650000 in
private theorem bits_ge {s m : ℕ} (hs : 100 ≤ s) : m ≤ bits s m := by
  have hs0 : 0 < s := by omega
  exact Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)

set_option maxHeartbeats 650000 in
theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let a := SlotCut.index s m
      let k := b/d
      196 ≤ 2^a ∧ 442*a ≤ k ∧ 2*k+2 ≤ b/2 ∧ 1 ≤ k ∧ b ≤ 2*d*k := by
  filter_upwards [SlotCut.lower hs 196, SlotCut.small hs (442*d), eventually_ge_atTop (2*d)]
    with m hW hsmall hm
  let b := bits s m
  let a := SlotCut.index s m
  let k := b/d
  change 196 ≤ 2^a ∧ 442*a ≤ k ∧ 2*k+2 ≤ b/2 ∧ 1 ≤ k ∧ b ≤ 2*d*k
  have hmb : m ≤ b := bits_ge hs
  have hd0 : 0 < d := by omega
  have hb : d ≤ b := by omega
  have hk : 1 ≤ k :=
    (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [one_mul] using hb)
  have hlo : 442*a ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (calc
    _ = a*(442*d) := by ring
    _ ≤ m := hsmall
    _ ≤ b := hmb)
  have hdiv : k*d ≤ b := Nat.div_mul_le_self _ _
  have hk8 : 8*k ≤ b := calc
    _ = k*8 := by ring
    _ ≤ k*d := Nat.mul_le_mul_left k hd
    _ ≤ b := hdiv
  have hmid : 2*k+2 ≤ b/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have htop : b < (k+1)*d := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self k)
  refine ⟨hW, hlo, hmid, hk, ?_⟩
  calc
    _ ≤ (k+1)*d := htop.le
    _ ≤ (2*k)*d := Nat.mul_le_mul_right d (by omega)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem decay {s : ℕ} (hs : 100 ≤ s) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      A * (↑(SlotCut.index s m+1:ℕ):ℝ)^2 ≤ δ * Real.log (↑(2*N s m:ℕ):ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℕ := max 1 ⌈4*A/(δ*Real.log 2)⌉₊
  filter_upwards [eventually_ge_atTop (max 1 (L^4))] with m hm
  obtain ⟨hm1, hmL⟩ := max_le_iff.mp hm
  let a := SlotCut.index s m
  have hmb : m ≤ bits s m := bits_ge hs
  have hLa : L ≤ a := (SlotCut.root s m L).mpr (hmL.trans hmb)
  have ha1 : 1 ≤ a := (le_max_left _ _).trans hLa
  have hab : a^4 ≤ bits s m := (SlotCut.root s m a).mp le_rfl
  have hac : (4*A/(δ*Real.log 2)) ≤ (a:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hLa))
  have hlarge : 4*A ≤ (δ*Real.log 2)*(a:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hd hlog2)).mp hac
  have hbitsPos := hm1.trans hmb
  have hN : 2*N s m = 2^(bits s m) := by
    rw [N, mul_comm, ← pow_succ, Nat.sub_add_cancel hbitsPos]
  have hLogN : Real.log (↑(2*N s m:ℕ):ℝ) = (bits s m:ℝ)*Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have ha2 : (a:ℝ) ≤ (a:ℝ)^2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1' (Nat.cast_nonneg a)
  have hstep : (↑(a+1:ℕ):ℝ)^2 ≤ 4*(a:ℝ)^2 := calc
    _ ≤ (2*(a:ℝ))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [ha1']
    _ = _ := by ring
  change A * (↑(a+1:ℕ):ℝ)^2 ≤ _
  calc
    _ ≤ A * (4*(a:ℝ)^2) := mul_le_mul_of_nonneg_left hstep hA
    _ = (4*A)*(a:ℝ)^2 := by ring
    _ ≤ ((δ*Real.log 2)*(a:ℝ))*(a:ℝ)^2 :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ ≤ ((δ*Real.log 2)*(a:ℝ)^2)*(a:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (mul_nonneg hd.le hlog2.le))
        (by positivity)
    _ = (δ*Real.log 2)*(a:ℝ)^4 := by ring
    _ ≤ (δ*Real.log 2)*(bits s m:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (mul_nonneg hd.le hlog2.le)
    _ = _ := by rw [hLogN]; ring

end BPSW.MarginScales
end

/- Adapted from BPSW.MarginPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginPrice

open BPSW.BoxDyadic BPSW.SlotCut BPSW.FreezeBound BPSW.MassData BPSW.MarginCut

variable {s : ℕ}

set_option maxHeartbeats 850000 in
theorem height (hs : 100 ≤ s) : ∀ᶠ m : ℕ in atTop,
    H (N s m) = (bits s m:ℝ) * Real.log 2 := by
  filter_upwards [eventually_ge_atTop (step 0 1 * 17)] with m hm
  have he := (MassData.bounds hs (by decide : 1 ≤ 1) (le_refl 17) hm).equal
  rw [H,← he,X,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

set_option maxHeartbeats 850000 in
theorem small (hs : 100 ≤ s) (A : ℝ) (ha : 0 ≤ A) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      A * fee (index s m) (bits s m/d) ≤ δ * H (N s m) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < δ/2 * Real.log 2 := by positivity
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (A*72/(δ/2 * Real.log 2))
  filter_upwards [eventually_ge_atTop d₀] with d hd'
  have hD : A*72 ≤ d * (δ/2 * Real.log 2) :=
    (div_le_iff₀ hc).mp (hd₀.le.trans (Nat.cast_le.mpr hd'))
  filter_upwards [MarginScales.decay hs (A*200018) (by positivity) (δ/2)
    (by positivity),height hs] with m he ht
  have hb : (↑(bits s m/d:ℕ):ℝ) * d ≤ (bits s m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (bits s m) d
  have h1 := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (bits s m/d))
  have h2 := mul_le_mul_of_nonneg_right hb hc.le
  have h3 : A*72*↑(bits s m/d:ℕ) ≤ δ/2*H (N s m) := by
    rw [ht]
    linarith only [h1,h2]
  change A * 200018 * (↑(index s m+1:ℕ):ℝ)^2 ≤ δ/2 * H (N s m) at he
  rw [Nat.cast_add,Nat.cast_one] at he
  unfold fee
  have hp := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (index s m))
  have hq := mul_nonneg ha (sq_nonneg (index s m:ℝ))
  linarith only [h3,he,hp,hq]

end BPSW.MarginPrice
end

/- Adapted from BPSW.FreezeTriangle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeTriangle

open BPSW.SlotReplace BPSW.ShiftTriangle

variable {N : ℕ} {G D M : Weight} {b f : ℕ → Weight} {A B C ε : ℝ}

set_option maxHeartbeats 850000 in
theorem difference (hN : 0 < N) (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ y : ℕ, ∑ u ∈ Finset.Icc 1 y, |D u| ≤ C * y)
    (hm : ∀ v ∈ Finset.Icc 1 (2*N), 0 ≤ M v)
    (hb : ∑ v ∈ Finset.Icc 1 (2*N), M v / v ≤ B)
    (hp : ∀ u v : ℕ, 0 < u → 0 < v → N < u*v → u*v ≤ 2*N →
      |b u v - f u v| ≤ M v * ε) :
    |tri N G D b - tri N G D f| ≤ 2*A*C*ε*B := by
  let F (u v : ℕ) := if N < u*v then G (u*v) * D u * (b u v - f u v) else 0
  have hsub : tri N G D b - tri N G D f =
      (1/(N:ℝ)) * ∑ v ∈ Finset.Icc 1 (2*N), ∑ u ∈ Finset.Icc 1 (2*N/v), F u v := by
    rw [tri,tri,← mul_sub,← TerminalRows.flip (2*N) F,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold F
    split <;> simp only [mul_sub,sub_zero]
  let L := A*ε*C*(↑(2*N:ℕ):ℝ)
  have hL : 0 ≤ L := by unfold L; positivity

  have hrow (v : ℕ) (hv : v ∈ Finset.Icc 1 (2*N)) :
      |∑ u ∈ Finset.Icc 1 (2*N/v), F u v| ≤ L*(M v / v) := by
    have hv' := (Finset.mem_Icc.mp hv).1
    have hm' := hm v hv
    have hq : (↑(2*N/v:ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)/v := by
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (2*N) v)
    calc
      _ ≤ ∑ u ∈ Finset.Icc 1 (2*N/v), |F u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.Icc 1 (2*N/v), A * (M v * ε) * |D u| := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hu',hx⟩ := Finset.mem_Icc.mp hu
        have h := (Nat.le_div_iff_mul_le hv').mp hx
        unfold F
        split
        · next h0 =>
          rw [abs_mul,abs_mul,mul_right_comm A]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hg _ (Finset.mem_Ioc.mpr ⟨h0,h⟩))
            (abs_nonneg _)) (hp u v hu' hv' h0 h) (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
      _ ≤ A * (M v * ε) * (C * ((↑(2*N:ℕ):ℝ)/v)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hd _).trans (mul_le_mul_of_nonneg_left hq hc))
          (by positivity)
      _ = _ := by unfold L; ring
  rw [hsub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow)
  rw [← Finset.mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hb hL))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  unfold L
  push_cast
  field_simp

end BPSW.FreezeTriangle
end

/- Adapted from BPSW.FreezeDecay in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.FreezeDecay

set_option maxHeartbeats 650000 in
theorem decay {s : ℕ} (hs : 100 ≤ s) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      A * (6 + SlotPrice.C (SlotCut.W s m)) /
        Real.log (↑(2*N s m:ℕ):ℝ) ≤ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℕ := ⌈384*A/δ⌉₊
  let M : ℕ := ⌈20*A/(δ*Real.log 2)⌉₊
  have hL : 384*A ≤ δ*(L:ℝ) := by
    simpa only [L, mul_comm] using (div_le_iff₀ hd).mp (Nat.le_ceil (384*A/δ))
  filter_upwards [SlotCut.lower hs 2, SlotCut.small hs L, eventually_ge_atTop (max 1 M)]
    with m hw hidx hm
  obtain ⟨hm1, hmM⟩ := max_le_iff.mp hm
  have hMC : 20*A ≤ (m:ℝ)*(δ*Real.log 2) :=
    (div_le_iff₀ (mul_pos hd hlog2)).mp
      ((Nat.le_ceil (20*A/(δ*Real.log 2))).trans (Nat.cast_le.mpr hmM))
  have hs0 : 0 < s := by omega
  have hbits : m ≤ bits s m := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hbitsPos : 1 ≤ bits s m := hm1.trans hbits
  have hN : 2*N s m = 2^(bits s m) := by
    rw [N, mul_comm, ← pow_succ, Nat.sub_add_cancel hbitsPos]
  have hLogN : Real.log (↑(2*N s m:ℕ):ℝ) = (bits s m:ℝ)*Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hden : 0 < Real.log (↑(2*N s m:ℕ):ℝ) := by
    rw [hLogN]
    exact mul_pos (Nat.cast_pos.mpr hbitsPos) hlog2
  have hCW : SlotPrice.C (SlotCut.W s m) ≤ 4*(1 + 48*((SlotCut.index s m:ℝ)*Real.log 2)) := by
    have hu := (SlotEuler.upper (w := SlotCut.W s m) hw).2
    rw [SlotCut.W, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hu
    exact hu
  have hidx' : (SlotCut.index s m:ℝ)*(L:ℝ) ≤ (m:ℝ) := by exact_mod_cast hidx
  have hscaled : 384*A*(SlotCut.index s m:ℝ) ≤ δ*(m:ℝ) := calc
    _ ≤ (δ*(L:ℝ))*(SlotCut.index s m:ℝ) :=
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
    _ = δ*((SlotCut.index s m:ℝ)*(L:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hidx' hd.le
  apply (div_le_iff₀ hden).mpr
  rw [hLogN]
  have hden' : (m:ℝ)*Real.log 2 ≤ (bits s m:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbits) hlog2.le
  nlinarith only [mul_le_mul_of_nonneg_left hCW hA, hMC,
    mul_le_mul_of_nonneg_right hscaled hlog2.le, mul_le_mul_of_nonneg_left hden' hd.le]

end BPSW.FreezeDecay
end

/- Adapted from BPSW.TerminalMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalMoment

open BPSW.TerminalTheta

variable {N n i j w : ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
theorem mass (j : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (fun _ _ => 1) ≤ 24 := by
  filter_upwards [TerminalLimit.uniform j zero_lt_one,eventually_ge_atTop 2] with N h hn
  intro w
  have hh := h w (2*N) (by omega) le_rfl (by rw [one_mul])
  rw [one_pow,mul_one] at hh
  refine le_trans (TerminalMean.mono hn ?_) hh
  intro m hm l hl
  obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨he,hp⟩ := (mem (by omega : 0 < m)).mp hl
  cases l with
  | nil => simp at he
  | cons q l =>
    rw [List.prod_cons] at hp
    have hq := Nat.pos_of_mul_pos_right (show 0 < q*l.prod by omega)
    rw [test,if_pos (show (q::l).tail.prod ≤ 2*N from
      (Nat.le_mul_of_pos_left _ hq).trans (hp.le.trans hu))]

set_option maxHeartbeats 850000 in
theorem tail (j : ℕ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ w i : ℕ, i < j+1 →
      μ N w (j+1) (event δ i) ≤ 24*(1-δ)^j := by
  filter_upwards [TerminalLimit.uniform j (sub_pos.mpr hu),eventually_ge_atTop 2] with N h hn
  intro w i hi
  obtain ⟨y,hy,hx,he,ha⟩ := major hn hu j
  have hz : 0 < j+1 := by omega
  have ht := TerminalMean.swap (N := N) (w := w) hi hz (event δ 0)
  refine le_trans (le_of_eq ?_) ((TerminalMean.mono hn ha).trans (h w y hy hx he))
  refine Eq.trans ?_ ht
  refine TerminalMean.congr fun m hm l hl => ?_
  have hp := ((mem ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)).mp hl).1
  unfold event θ
  rw [TerminalSwap.entry (hi.trans_eq hp.symm) (hz.trans_eq hp.symm) (hz.trans_eq hp.symm),
    Equiv.swap_apply_right]

set_option maxHeartbeats 850000 in
noncomputable def energy (n : ℕ) : Func := fun m l => ∑ i ∈ Finset.range n, θ i m l ^ 2

set_option maxHeartbeats 850000 in
theorem second (j : ℕ) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (energy (j+1)) ≤
      24*δ + (↑(j+1:ℕ):ℝ)*(24*(1-δ)^j) := by
  filter_upwards [mass j,tail j hu,eventually_ge_atTop 2] with N h ht hn
  intro w
  have he : μ N w (j+1) (energy (j+1)) ≤ μ N w (j+1)
      (fun m l => δ * 1 + ∑ i ∈ Finset.range (j+1), event δ i m l) := by
    refine TerminalMean.mono hn fun m hm l hl => ?_
    have hp : 1 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [← total hp hl,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hl',hu'⟩ := TerminalTheta.range hp hl (Finset.mem_range.mp hi)
    by_cases h : δ ≤ θ i m l
    · rw [event,if_pos h]
      nlinarith only [mul_nonneg hd.le hl',mul_le_mul_of_nonneg_right hu' hl',hu']
    rw [event,if_neg h,add_zero,sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hl'
  rw [TerminalMean.add,TerminalMean.mul,TerminalMean.sum] at he
  refine he.trans (add_le_add (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left (h w) hd.le) ?_)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range (j+1)) (fun i hi => ht w i (Finset.mem_range.mp hi))

end BPSW.TerminalMoment
end

/- Adapted from BPSW.TerminalCovariance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalCovariance

open BPSW.TerminalTheta

set_option maxHeartbeats 850000 in
noncomputable def x (n i : ℕ) : Func := fun m l => θ i m l - 1/n
set_option maxHeartbeats 850000 in
noncomputable def cross (n i j : ℕ) : Func := fun m l => x n i m l * x n j m l

variable {N n i j k w m : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem centered (hm : 1 < m) (hn : 0 < n) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, x n i m l = 0 := by
  unfold x
  rw [Finset.sum_sub_distrib,total hm hl,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one_div,div_self (by positivity),sub_self]

set_option maxHeartbeats 850000 in
theorem equal (N w : ℕ) (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) :
    μ N w n (cross n i j) = μ N w n (cross n i k) := by
  rw [← TerminalMean.swap hj hk (cross n i j)]
  refine TerminalMean.congr fun m hm l hl => ?_
  have hp := ((mem ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)).mp hl).1
  unfold cross x θ
  have hh {v : ℕ} (hv : v < l.length) := TerminalSwap.entry (hj.trans_eq hp.symm) (hk.trans_eq hp.symm) hv
  rw [hh (hi.trans_eq hp.symm),hh (hj.trans_eq hp.symm),Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hij hik]

set_option maxHeartbeats 850000 in
theorem negative (w : ℕ) (hN : 2 ≤ N) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    μ N w n (cross n i j) ≤ 0 := by
  have hz : μ N w n (fun _ _ => 0) = 0 := by
    simp [μ,SlotTelescoping.T,SlotReplace.pureSum]
  have hs : ∑ k ∈ Finset.range n, μ N w n (cross n i k) = 0 := by
    rw [← TerminalMean.sum]
    refine Eq.trans (TerminalMean.congr ?_) hz
    intro m hm l hl
    have hh := (Finset.mem_Ioc.mp hm).1
    unfold cross
    rw [← Finset.mul_sum,centered (by omega : 1 < m) (by omega : 0 < n) hl,mul_zero]
  by_contra! h
  have hp : 0 < ∑ k ∈ Finset.range n, μ N w n (cross n i k) := by
    refine Finset.sum_pos' ?_ ⟨j,Finset.mem_range.mpr hj,h⟩
    intro k hk
    by_cases he : i = k
    · subst k
      exact hz.symm.le.trans (TerminalMean.mono hN (fun _ _ _ _ => mul_self_nonneg _))
    exact h.le.trans_eq (equal N w hi hj (Finset.mem_range.mp hk) hij he)
  exact (ne_of_gt hp) hs

end BPSW.TerminalCovariance
end

/- Adapted from BPSW.TerminalVariance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalVariance

open BPSW.TerminalTheta BPSW.TerminalCovariance BPSW.TerminalMoment

variable {N n k w m : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem diagonal (hm : 1 < m) (hn : 0 < n) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, cross n i i m l ≤ energy n m l := by
  have he (i : ℕ) : cross n i i m l =
      θ i m l ^ 2 - (2/n)*x n i m l - (1/(n:ℝ))^2 := by
    unfold cross x
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,centered hm hn hl,
    mul_zero,sub_zero,energy]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
noncomputable def dev (n k : ℕ) : Func := fun m l => ∑ i ∈ Finset.range k, x n i m l

set_option maxHeartbeats 850000 in
theorem partial_bound (w : ℕ) (hN : 2 ≤ N) (hn : 0 < n) (hk : k ≤ n) :
    μ N w n (fun m l => dev n k m l ^ 2) ≤ μ N w n (energy n) := by
  have hdiag : μ N w n (fun m l => ∑ i ∈ Finset.range k, cross n i i m l) ≤
      μ N w n (energy n) := by
    refine TerminalMean.mono hN fun m hm l hl => ?_
    have := (Finset.mem_Ioc.mp hm).1
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => mul_self_nonneg _)).trans (diagonal (by omega) hn hl)
  refine le_trans ?_ hdiag
  have he (m : ℕ) (l : List ℕ) :
      dev n k m l ^ 2 = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, cross n i j m l := by
    simp only [dev,sq,Finset.sum_mul,Finset.mul_sum,cross]
    exact Finset.sum_comm
  simp only [he,TerminalMean.sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Finset.mem_range.mp hi).trans_le hk
  calc
    _ ≤ ∑ j ∈ Finset.range k, if i = j then μ N w n (cross n i i) else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      split
      · next h => subst j; exact le_rfl
      · next h => exact negative w hN hi' ((Finset.mem_range.mp hj).trans_le hk) h
    _ = _ := by simp [hi]

end BPSW.TerminalVariance
end

/- Adapted from BPSW.TerminalDistance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalDistance

open BPSW.TerminalTheta BPSW.TerminalCovariance BPSW.TerminalMoment
open BPSW.TerminalVariance BPSW.TerminalPrefix

set_option maxHeartbeats 850000 in
def base (n : ℕ) := List.replicate n 2
set_option maxHeartbeats 850000 in
noncomputable def dist (n : ℕ) : Func := fun m l => D m (2^n) n l (base n)

variable {n k i N : ℕ} {ε : ℝ}

set_option maxHeartbeats 850000 in
theorem valid (n : ℕ) : base n ∈ rows (2^n) n := by
  rw [mem (by positivity : 0 < (2:ℕ)^n)]
  simp [base,List.prod_replicate]

set_option maxHeartbeats 850000 in
theorem reference (hi : i < n) :
    θ i (2^n) (base n) = 1/n := by
  have he : entry i (base n) = 2 := by
    simp [entry,base,hi]
  rw [θ,he,Nat.cast_pow,Real.log_pow]
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hz : 0 < Real.log (↑(2:ℕ):ℝ) := Real.log_pos (by norm_num)
  field_simp

set_option maxHeartbeats 850000 in
private theorem abs_est (y : ℝ) (h : 0 < ε) : |y| ≤ ε*1 + (1/ε)*y^2 := by
  rw [mul_one,one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ h]
  nlinarith only [sq_nonneg (|y|-ε),sq_abs y,mul_nonneg (abs_nonneg y) h.le]

set_option maxHeartbeats 850000 in
theorem estimate (w : ℕ) (hN : 2 ≤ N) (hn : 0 < n) (h : 0 < ε) :
    μ N w n (dist n) ≤ (↑(n-1:ℕ):ℝ) *
      (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) := by
  rw [show (↑(n-1:ℕ):ℝ) *
      (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) =
      ∑ _ ∈ Finset.range (n-1), (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]]
  unfold dist D
  rw [TerminalMean.sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k+1 ≤ n := by have := Finset.mem_range.mp hk; omega
  have he : μ N w n (fun m l => |TerminalPrefix.prefixValue m l (k+1) -
      TerminalPrefix.prefixValue (2^n) (base n) (k+1)|) ≤
      μ N w n (fun m l => ε*1 + (1/ε)*dev n (k+1) m l ^ 2) := by
    refine TerminalMean.mono hN fun m _ l _ => ?_
    have ht : TerminalPrefix.prefixValue m l (k+1) -
        TerminalPrefix.prefixValue (2^n) (base n) (k+1) = dev n (k+1) m l := by
      rw [TerminalPrefix.prefixValue,TerminalPrefix.prefixValue,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      change θ i m l - θ i (2^n) (base n) = θ i m l - 1/n
      rw [reference ((Finset.mem_range.mp hi).trans_le hk')]
    rw [ht]
    exact abs_est _ h
  rw [TerminalMean.add,TerminalMean.mul,TerminalMean.mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (partial_bound w hN hn hk') (by positivity)))

end BPSW.TerminalDistance
end

/- Adapted from BPSW.TerminalConcentration in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalConcentration

open BPSW.TerminalMoment BPSW.TerminalDistance
variable {B : ℝ}

set_option maxHeartbeats 850000 in
theorem small (hB : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (energy (j+1)) ≤ B := by
  let δ := min (B/48) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hl := sub_nonneg.mpr hu.le
  have hr : 1-δ < 1 := by linarith
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hl hr).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl hr)).const_mul 24
  rw [zero_add,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hB))] with j hj
  filter_upwards [second j hd hu] with N hn
  intro w
  have hh : 24 * ((j:ℝ)*(1-δ)^j + (1-δ)^j) < B/2 := hj
  have hd' : δ ≤ B/48 := min_le_left _ _
  refine (hn w).trans ?_
  push_cast
  linarith only [hh,hd']

set_option maxHeartbeats 850000 in
theorem uniform (hB : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      μ N w (j+1) (TerminalDistance.dist (j+1)) ≤ j*B := by
  let ε := B/48
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [small (show 0 < ε*(B/2) by positivity)] with j hj
  filter_upwards [mass j,hj,eventually_ge_atTop 2] with N hn hs hN
  intro w
  have hh := estimate w hN (show 0 < j+1 by omega) he
  rw [Nat.add_sub_cancel] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left (hn w) he.le)
    (mul_le_mul_of_nonneg_left (hs w) (show 0 ≤ 1/ε by positivity))).trans ?_
  rw [← mul_assoc (1/ε),div_mul_cancel₀ _ he.ne',one_mul]
  unfold ε
  linarith

end BPSW.TerminalConcentration
end

/- Adapted from BPSW.TerminalConstant in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotJoin BPSW.SlotTelescoping

namespace BPSW.TerminalConstant

set_option maxHeartbeats 650000 in
theorem translate (e : ℝ) (g : ℕ → SlotReplace.Test) (j : ℕ) (l : List ℕ) :
    level e g (j+1) l = level 0 g (j+1) l - e := by
  induction j generalizing l with
  | zero => simp [level]
  | succ j ih =>
    change avg (j+1) (level e g (j+1)) l + g (j+2) l =
      avg (j+1) (level 0 g (j+1)) l + g (j+2) l - e
    unfold avg
    simp only [ih, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
    ring

end BPSW.TerminalConstant
end

/- Adapted from BPSW.TerminalChoice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalChoice

open BPSW.SlotTelescoping BPSW.SlotValue BPSW.TerminalDistance BPSW.TerminalLevel

set_option maxHeartbeats 850000 in
noncomputable def offset (p R n : ℕ) :=
  level 0 (tests p R (2^n)) n (base n)

set_option maxHeartbeats 850000 in
noncomputable def cost (p R n : ℕ) (e : ℝ) : Func :=
  fun i l => |level e (tests p R i) n l|

variable {N j R : ℕ} {B : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (p w : ℕ) (hN : 2 ≤ N) (hR : 0 < R) (j : ℕ) :
    μ N w (j+1) (cost p R (j+1) (offset p R (j+1))) ≤
      (L R R / j) * μ N w (j+1) (TerminalDistance.dist (j+1)) := by
  rw [← TerminalMean.mul]
  refine TerminalMean.mono hN fun m hm l hl => ?_
  have h : 1 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have ht : 1 < (2:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  rw [cost,TerminalConstant.translate,offset,div_mul_eq_mul_div]
  exact TerminalLevel.uniform p 0 hR h ht hl (valid _)

set_option maxHeartbeats 850000 in
theorem choose (p : ℕ) (hR : 0 < R) (hB : 0 < B) :
    ∃ n : ℕ, ∃ e : ℝ, R ≤ n ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w n (cost p R n e) ≤ B := by
  have hc := TerminalLevel.nonneg R R
  let δ := B / (L R R + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop R).and (TerminalConcentration.uniform hd)).exists
  refine ⟨j+1,offset p R (j+1),by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with N hn hN
  intro w
  have hp : 0 < j := by omega
  refine (bound p w hN hR j).trans ?_
  refine (mul_le_mul_of_nonneg_left (hn w) (show 0 ≤ L R R / j by positivity)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith : L R R ≤ L R R + 1) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end BPSW.TerminalChoice
end

/- Adapted from BPSW.TerminalPair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassBox BPSW.MassConvolution BPSW.SlotTelescoping BPSW.TerminalMean

namespace BPSW.TerminalPair

set_option maxHeartbeats 650000 in
theorem bound {N : ℕ} (hN : 2 ≤ N) (w n : ℕ) (f : Func) (g : ℕ → ℝ)
    {A : ℝ} (_hA : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |g i| ≤ A) :
    scale N * (∑ i ∈ Finset.Ioc N (2*N), T (P w) i n (f i) * g i) ≤
      A * μ N w n (fun i l => |f i l|) := by
  calc
    _ = μ N w n (fun i l => f i l * g i) := by
      unfold μ
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold T SlotReplace.pureSum
      have hs : (∑ l ∈ SlotRows.rows i n, (l.map (P w)).prod * (f i l * g i)) =
          (∑ l ∈ SlotRows.rows i n, (l.map (P w)).prod * f i l) * g i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    _ ≤ μ N w n (fun i l => A * |f i l|) := by
      refine TerminalMean.mono hN fun i hi l _ => ?_
      calc
        f i l * g i ≤ |f i l * g i| := le_abs_self _
        _ = |f i l| * |g i| := abs_mul _ _
        _ ≤ |f i l| * A := mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = _ := TerminalMean.mul N w n A (fun i l => |f i l|)

end BPSW.TerminalPair
end

/- Adapted from BPSW.SlotGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassRamp BPSW.MassData BPSW.SlotSum

namespace BPSW.SlotGrid

variable {s r p n : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hn : denom s r p ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, w ≤ 2^(m/step r p) → Grid s r p m n w := by
  let d := step r p
  have hp := c.pos
  have hd : 0 < d := by unfold d step; positivity
  have hk : 1 ≤ K s := by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have he : 2 ≤ denom s r p := by
    have hh : 4 ≤ 4*K s*d :=
      (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_mul_of_pos_right _ hd)
    exact le_trans (by decide) hh
  filter_upwards [MassReady.ready hs c,eventually_ge_atTop ((4*p+3)*d)] with m h hm
  intro w hw
  let u := m/d
  have hu : 4*p+3 ≤ u := (Nat.le_div_iff_mul_le hd).mpr hm
  have hu' : 1 ≤ u := by omega
  have hb : 2^u ≤ lo p u :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hp)
  refine ⟨by omega,he.trans hn,2^u,one_lt_pow₀ (by decide) (by omega),hw,?_,?_⟩
  · rw [← h.dyad,BoxDyadic.X,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hh : m < d*(u+1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self u)
    have hn' : 4*K s*d ≤ n := hn
    have hu'' : u+1 ≤ 4*u := by omega
    change K s*m ≤ u*n
    calc
      _ ≤ K s*(d*(4*u)) := Nat.mul_le_mul_left _ (hh.le.trans (Nat.mul_le_mul_left _ hu''))
      _ = u*(4*K s*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn'
  · intro i hi q hq hq'
    exact (MassRamp.both hs hp hu rfl hi h.dyad).1 q hq (hq'.trans hb)

end BPSW.SlotGrid
end

/- Adapted from BPSW.SlotTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotTail

open BPSW.SlotCut BPSW.MassRamp
variable {s r p n : ℕ}

set_option maxHeartbeats 850000 in
def Terminal (s r p n : ℕ) (e : ℝ) (m : ℕ) :=
  centerSum s m (lastTerm p (denom s r p) (W s m) n e) ≤ center s m/64

set_option maxHeartbeats 850000 in
def Exchange (s r p n : ℕ) (e : ℝ) (m : ℕ) :=
  centerSum s m (shift p (denom s r p) (W s m) n e (C (W s m))) ≤ center s m/64

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hn : denom s r p ≤ n) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, Terminal s r p n e m → Exchange s r p n e m →
      MassTarget.Correlation s r p m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨L,A,hA⟩ := SlotSingle.eventual hs e
  obtain ⟨B,hB⟩ := SlotPrice.eventual p n e hs hr
  filter_upwards [SlotGrid.eventual hs c hn,hA,hB,SlotCut.lower hs A,
    SlotCut.lower hs B,SlotCut.small hs L,SlotCut.small hs (step r p)]
    with m hg ha hb ha' hb' hL ht
  have hh : W s m ≤ 2^(m/step r p) :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hw).mpr ht)
  have he : W s m ^ L ≤ 2^m := by
    rw [W,← pow_mul]; exact Nat.pow_le_pow_right (by decide) hL
  exact fun hl hv => SlotSum.enough (hg _ hh) e (C (W s m)) hl (ha _ ha' he) hv (hb _ hb')

end BPSW.SlotTail
end

/- Adapted from BPSW.TerminalEstimate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalEstimate

open BPSW.MassBox BPSW.MassData BPSW.SlotSum BPSW.SlotTail BPSW.MassRamp
open BPSW.SlotCenter

variable {s r p : ℕ}

set_option maxHeartbeats 850000 in
theorem grows (hs : 100 ≤ s) : Tendsto (N s) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a+1)] with m hm
  have hs' : 0 < s := by omega
  have h : m ≤ BoxDyadic.bits s m := Nat.le_mul_of_pos_left _ (by positivity)
  exact le_trans (show a ≤ BoxDyadic.bits s m - 1 by omega) Nat.lt_two_pow_self.le

set_option maxHeartbeats 850000 in
theorem terminal (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p) :
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨hl,hq⟩ := SlotCenter.positive hs
  obtain ⟨n,e,hn,he⟩ := TerminalChoice.choose p hr (show 0 < 1 / (64 * ratio s) by positivity)
  refine ⟨n,e,hn,?_⟩
  filter_upwards [SlotCenter.eventual hs,(grows hs).eventually he] with m hc hh
  obtain ⟨hN,hc,hf⟩ := hc
  have hc' : 0 < center s m := hl.trans_le hc
  have hx : 0 ≤ ratio s * center s m := by positivity
  refine (TerminalPair.bound hN (SlotCut.W s m) n
    (fun i => SlotTelescoping.level e (SlotValue.tests p (denom s r p) i) n)
    (fun i => F s m i - center s m) hx hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (hh (SlotCut.W s m)) hx).trans_eq ?_
  field_simp

end BPSW.TerminalEstimate
end

/- Adapted from BPSW.FreezeExchange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeExchange

open BPSW.MassBox BPSW.MassData BPSW.SlotSum BPSW.SlotCut BPSW.SlotCenter
open BPSW.FreezeBound BPSW.FreezeFixed BPSW.ShiftTriangle

set_option maxHeartbeats 850000 in
noncomputable def compare (s p R n : ℕ) (e : ℝ) (m : ℕ) :=
  tri (N s m) (fun i => F s m i - center s m)
    (delta (W s m) (SlotPrice.C (W s m))) (fun _ => beta (N s m) p R (W s m) n e)

variable {s n R : ℕ}

set_option maxHeartbeats 850000 in
theorem height (hs : 100 ≤ s) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, 6*(n:ℝ) ≤ H (N s m) := by
  have ht : Tendsto (fun m => 2 * N s m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (TerminalEstimate.grows hs)
  exact (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp ht)).eventually (eventually_ge_atTop _)

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (p : ℕ) (e : ℝ) (hR : 0 < R) (hn : 1 ≤ n) :
    ∀ᶠ m : ℕ in atTop,
      |centerSum s m (shift p R (W s m) n e (SlotPrice.C (W s m))) - compare s p R n e m| ≤
        center s m / 128 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  have ht := FreezeDecay.decay hs (4 * ratio s * budget n R e) (by positivity)
    (1/128) (by norm_num)
  filter_upwards [ht,SlotCenter.eventual hs,SlotCut.lower hs 2,height hs n]
    with m h hcenter hw hh
  obtain ⟨hN,hc',hf⟩ := hcenter
  have hz := (SlotCenter.positive hs).1.trans_le hc'
  have hv : 0 ≤ SlotPrice.C (W s m) := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp : 0 < H (N s m) := lt_of_lt_of_le (by positivity) hh

  rw [ShiftTriangle.identity _ _ _ _ _ hn,compare]
  have hmaj (v : ℕ) (_ : v ∈ Finset.Icc 1 (2*N s m)) :
      0 ≤ major (N s m) R (W s m) n e v := mul_nonneg
    (FreezeHarmonic.weight_nonneg hp.le _ _ _) (FreezeSum.positive _ _ _)
  refine (FreezeTriangle.difference (by omega : 0 < N s m)
    (show 0 ≤ ratio s * center s m by positivity) (show 0 ≤ 6 + SlotPrice.C (W s m) by positivity)
    (show 0 ≤ 2/H (N s m) by positivity) hf (fun y => FreezeDelta.bound _ y hv)
    hmaj (mass _ _ _ hN hh) (fun u v hu hv' hl hx =>
      (price p (W s m) n e hN hR hu hv' hl hx).2)).trans ?_
  have hlast := mul_le_mul_of_nonneg_right h hz.le
  unfold H
  refine le_trans (le_of_eq ?_) (hlast.trans_eq ?_) <;> ring

end BPSW.FreezeExchange
end

