import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band21
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section TerminalProductLip. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TerminalProductLip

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

end FiveCycle.TerminalProductLip
end

/- Upstream section TerminalAverage. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean

namespace FiveCycle.TerminalAverage

open FiveCycle.SlotJoin FiveCycle.TerminalPrefix FiveCycle.SlotReplace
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

end FiveCycle.TerminalAverage
end

/- Upstream section TerminalLevel. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean

namespace FiveCycle.TerminalLevel

open FiveCycle.SlotTelescoping FiveCycle.SlotValue FiveCycle.TerminalPrefix FiveCycle.TerminalProductLip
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

end FiveCycle.TerminalLevel
end

/- Upstream section FreezeOrder. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeOrder

open FiveCycle.TerminalTheta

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

end FiveCycle.FreezeOrder
end

/- Upstream section FreezeMove. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeMove

open FiveCycle.TerminalPrefix FiveCycle.TerminalLevel FiveCycle.FreezeOrder
open FiveCycle.SlotTelescoping FiveCycle.SlotValue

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

end FiveCycle.FreezeMove
end

/- Upstream section FreezeControl. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeControl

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

end FiveCycle.FreezeControl
end

/- Upstream section FreezeKernel. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeKernel

open FiveCycle.FreezeOrder FiveCycle.FreezeControl FiveCycle.SlotTelescoping FiveCycle.SlotValue
open FiveCycle.TerminalLevel FiveCycle.TerminalTheta FiveCycle.ShiftKernel FiveCycle.ShiftTriangle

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

end FiveCycle.FreezeKernel
end

/- Upstream section FreezeRows. -/
section
open FiveCycle.SlotRows FiveCycle.SlotIndex

namespace FiveCycle.FreezeRows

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

end FiveCycle.FreezeRows
end

/- Upstream section FreezeNorm. -/
section
namespace FiveCycle.FreezeNorm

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

end FiveCycle.FreezeNorm
end

/- Upstream section FreezeSum. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeSum

open FiveCycle.FreezeOrder FiveCycle.FreezeControl FiveCycle.FreezeKernel FiveCycle.ShiftTriangle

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

end FiveCycle.FreezeSum
end

/- Upstream section FreezeHarmonic. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.MassConvolution

namespace FiveCycle.FreezeHarmonic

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

end FiveCycle.FreezeHarmonic
end

/- Upstream section FreezeBound. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeBound

open FiveCycle.FreezeOrder FiveCycle.FreezeControl FiveCycle.ShiftTriangle FiveCycle.MassConvolution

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

end FiveCycle.FreezeBound
end

/- Upstream section FreezeFloor. -/
section
namespace FiveCycle.FreezeFloor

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

end FiveCycle.FreezeFloor
end

/- Upstream section FreezeFixed. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeFixed

open FiveCycle.FreezeBound FiveCycle.ShiftTriangle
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

end FiveCycle.FreezeFixed
end

/- Upstream section MarginDyad. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginDyad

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

end FiveCycle.MarginDyad
end

/- Upstream section MarginInitial. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginInitial

open FiveCycle.ShiftTriangle FiveCycle.SlotPrice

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

end FiveCycle.MarginInitial
end

/- Upstream section MarginSieve. -/
section
open scoped BigOperators Classical
open FiveCycle.MassConvolution FiveCycle.PrimeMask FiveCycle.PrimeModel FiveCycle.ShortPair

namespace FiveCycle.MarginSieve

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

end FiveCycle.MarginSieve
end

/- Upstream section MarginCut. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginCut

open FiveCycle.SlotPrice FiveCycle.ShiftTriangle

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

end FiveCycle.MarginCut
end

/- Upstream section StairPartition. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairPartition

open FiveCycle.MarginCut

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

end FiveCycle.StairPartition
end

/- Upstream section StairGeometry. -/
section
namespace FiveCycle.StairGeometry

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

end FiveCycle.StairGeometry
end

/- Upstream section StairGap. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairGap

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

end FiveCycle.StairGap
end

/- Upstream section StairGrid. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairGrid

open FiveCycle.StairPartition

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

end FiveCycle.StairGrid
end
