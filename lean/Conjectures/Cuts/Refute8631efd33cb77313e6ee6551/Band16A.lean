import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band15
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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


/- Upstream section SlotRows. -/
section
open scoped BigOperators Classical
open FiveCycle.MassFilter

namespace FiveCycle.SlotRows

set_option maxHeartbeats 850000 in
def lists (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j+1 => (S ×ˢ lists S j).image (fun t => t.1 :: t.2)

set_option maxHeartbeats 850000 in
def rows (m j : ℕ) := (lists m.divisors j).filter fun l => l.prod = m

variable {m j : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
private theorem lists_mem (S : Finset ℕ) :
    l ∈ lists S j ↔ l.length = j ∧ ∀ a ∈ l, a ∈ S := by
  induction j generalizing l with
  | zero => cases l <;> simp [lists]
  | succ j ih =>
    cases l with
    | nil => simp [lists]
    | cons a l =>
      simp only [lists,Finset.mem_image,Prod.exists,Finset.mem_product,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons,ih]
      exact ⟨by rintro ⟨_,_,⟨ha,hl,h⟩,rfl,rfl⟩; exact ⟨hl,ha,h⟩,
        fun ⟨hl,ha,h⟩ => ⟨a,l,⟨ha,hl,h⟩,rfl,rfl⟩⟩

set_option maxHeartbeats 850000 in
theorem mem (hm : 0 < m) : l ∈ rows m j ↔ l.length = j ∧ l.prod = m := by
  rw [rows,Finset.mem_filter,lists_mem]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro a ha
  exact Nat.mem_divisors.mpr ⟨h.2 ▸ List.dvd_prod ha,hm.ne'⟩

set_option maxHeartbeats 850000 in
theorem prime_rows (hm : 0 < m) :
    (rows m j).filter (fun l => ∀ a ∈ l, a.Prime) =
      (orders m).filter (fun l => l.length = j) := by
  ext l
  simp only [Finset.mem_filter,mem hm,orders,List.mem_toFinset,List.mem_permutations]
  refine ⟨fun h => ⟨Nat.primeFactorsList_unique h.1.2 h.2,h.1.1⟩,?_⟩
  rintro ⟨hl,he⟩
  exact ⟨⟨he,hl.prod_eq.trans (Nat.prod_primeFactorsList hm.ne')⟩,
    fun _ h => Nat.prime_of_mem_primeFactorsList (hl.mem_iff.mp h)⟩

set_option maxHeartbeats 850000 in
theorem positive (hm : 0 < m) (h : l ∈ rows m j) : ∀ a ∈ l, 0 < a := by
  intro a ha
  obtain ⟨_,he⟩ := (mem hm).mp h
  exact Nat.pos_of_dvd_of_pos (he ▸ List.dvd_prod ha) hm

end FiveCycle.SlotRows
end

/- Upstream section SlotIndex. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows

namespace FiveCycle.SlotIndex

set_option maxHeartbeats 850000 in
def entry (i : ℕ) (l : List ℕ) := l[i]?.getD 1

set_option maxHeartbeats 850000 in
def splitAtFactor (d : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, a :: l => d :: (a/d) :: l
  | i+1, a :: l => a :: splitAtFactor d i l

set_option maxHeartbeats 850000 in
def merge : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, [a] => [a]
  | 0, a :: b :: l => (a*b) :: l
  | i+1, a :: l => a :: merge i l

variable {i d m j : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem expand (hi : i < l.length) (hd : d ∈ (entry i l).divisors) :
    let a := splitAtFactor d i l
    a.length = l.length+1 ∧ a.prod = l.prod ∧ merge i a = l ∧ entry i a = d := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      have hh : d ∣ x := (Nat.mem_divisors.mp hd).1
      simp only [splitAtFactor,List.length_cons,List.prod_cons,merge,entry,
        List.getElem?_cons_zero,Option.getD_some,← mul_assoc,Nat.mul_div_cancel' hh,and_self]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      simp only [entry,List.getElem?_cons_succ] at hd
      obtain ⟨hl,hp,hm,he⟩ := ih hi hd
      simp only [splitAtFactor,merge,List.length_cons,List.prod_cons,hl,hp,hm]
      exact ⟨trivial,trivial,trivial,he⟩

set_option maxHeartbeats 850000 in
theorem contract (hi : i+1 < l.length) (h : ∀ x ∈ l, 0 < x) :
    let a := merge i l
    a.length+1 = l.length ∧ a.prod = l.prod ∧ entry i l ∈ (entry i a).divisors ∧
      splitAtFactor (entry i l) i a = l := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp at hi
    | [_] => simp at hi
    | x :: y :: l =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      simp only [merge,entry,List.getElem?_cons_zero,Option.getD_some,List.length_cons,
        List.prod_cons,mul_assoc,splitAtFactor,Nat.mul_div_cancel_left _ hx]
      exact ⟨trivial,trivial,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hx hy).ne'⟩,trivial⟩
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      obtain ⟨hl,hp,hd,hs⟩ := ih hi (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [merge,List.length_cons,List.prod_cons,hp,splitAtFactor]
      exact ⟨congrArg Nat.succ hl,trivial,hd,congrArg (List.cons x) hs⟩

set_option maxHeartbeats 850000 in
theorem sum_expand (hm : 0 < m) (hi : i < j) (G : List ℕ → ℝ) :
    (∑ l ∈ rows m j, ∑ d ∈ (entry i l).divisors, G (splitAtFactor d i l)) =
      ∑ a ∈ rows m (j+1), G a := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => splitAtFactor t.2 i t.1)
    (fun a _ => ⟨merge i a,entry i a⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨l,d⟩ h
    obtain ⟨hl,hd⟩ := Finset.mem_sigma.mp h
    obtain ⟨he,hp⟩ := (mem hm).mp hl
    obtain ⟨h1,h2,_,_⟩ := expand (l := l) (hi.trans_eq he.symm) hd
    exact (mem hm).mpr ⟨h1.trans (congrArg Nat.succ he),h2.trans hp⟩
  · intro l hl
    obtain ⟨he,hp⟩ := (mem hm).mp hl
    obtain ⟨h1,h2,hd,_⟩ := contract (by omega : i+1 < l.length) (positive hm hl)
    exact Finset.mem_sigma.mpr ⟨(mem hm).mpr ⟨Nat.succ.inj (h1.trans he),h2.trans hp⟩,hd⟩
  · rintro ⟨l,d⟩ h
    obtain ⟨hl,hd⟩ := Finset.mem_sigma.mp h
    have he := ((mem hm).mp hl).1
    obtain ⟨_,_,h1,h2⟩ := expand (l := l) (hi.trans_eq he.symm) hd
    dsimp only
    rw [h1,h2]
  · intro l hl
    have he := ((mem hm).mp hl).1
    exact (contract (by omega : i+1 < l.length) (positive hm hl)).2.2.2

end FiveCycle.SlotIndex
end

/- Upstream section MassConvolution. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MassConvolution

set_option maxHeartbeats 650000 in
noncomputable def U (w m : ℕ) (c : ℝ) :=
  if Disjoint (MassRough.small w) m.primeFactors then c else 0

set_option maxHeartbeats 650000 in
noncomputable def P (w p : ℕ) :=
  if p.Prime ∧ w < p then Real.log p else 0

set_option maxHeartbeats 650000 in
private theorem large_of_rough {w m p : ℕ} (h : Disjoint (MassRough.small w) m.primeFactors)
    (hp : p ∈ m.primeFactors) : w < p := by
  apply lt_of_not_ge
  intro hle
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact Finset.disjoint_left.mp h
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime⟩) hp

set_option maxHeartbeats 650000 in
private theorem rough_div_iff {w m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hw : w < p)
    (hd : p ∣ m) :
    Disjoint (MassRough.small w) (m/p).primeFactors ↔
      Disjoint (MassRough.small w) m.primeFactors := by
  have hmul := Nat.mul_div_cancel' hd
  have hpos : m/p ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hm.ne' hmul.symm
  have hFactors : m.primeFactors = {p} ∪ (m/p).primeFactors := by
    calc
      _ = (p*(m/p)).primeFactors := congrArg Nat.primeFactors hmul.symm
      _ = _ := by rw [Nat.primeFactors_mul hp.ne_zero hpos, hp.primeFactors]
  have hsmall : Disjoint (MassRough.small w) ({p} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq h
    obtain rfl := Finset.mem_singleton.mp h
    exact (not_le_of_gt hw) (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  rw [hFactors, Finset.disjoint_union_right]
  exact ⟨fun h => ⟨hsmall, h⟩, And.right⟩

set_option maxHeartbeats 650000 in
theorem convolution {w m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (∑ p ∈ m.divisors, P w p * U w (m/p) c) =
      U w m c * Real.log (∏ p ∈ m.primeFactors, (p : ℝ)) := by
  have hterm (p : ℕ) (hp : p ∈ m.divisors) :
      P w p * U w (m/p) c = if p.Prime then U w m c * Real.log p else 0 := by
    by_cases h : p.Prime
    · by_cases hw : w < p
      · have hU : U w (m/p) c = U w m c := by
          simp only [U, rough_div_iff hm h hw (Nat.mem_divisors.mp hp).1]
        rw [P, if_pos ⟨h, hw⟩, hU, if_pos h, mul_comm]
      · have hd : ¬ Disjoint (MassRough.small w) m.primeFactors := fun hd =>
          hw (large_of_rough hd (Nat.mem_primeFactors.mpr ⟨h, (Nat.mem_divisors.mp hp).1,
            Nat.ne_of_gt hm⟩))
        simp [P, U, h, hw, hd]
    · simp [P, h]
  have hprimes : m.divisors.filter Nat.Prime = m.primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun h => ⟨⟨h.2.1, h.2.2⟩, h.1⟩⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hprimes, ← Finset.mul_sum]
  rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]

set_option maxHeartbeats 650000 in
theorem bound {w m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    let S := ∑ p ∈ m.divisors, P w p * U w (m/p) c
    0 ≤ U w m c * Real.log m - S ∧
      U w m c * Real.log m - S ≤
        if ∃ p : ℕ, p.Prime ∧ w < p ∧ p^2 ∣ m then U w m c * Real.log m else 0 := by
  dsimp only
  rw [convolution hm c]
  by_cases hr : Disjoint (MassRough.small w) m.primeFactors
  · rw [U, if_pos hr]
    have hOne : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, ← Nat.cast_one, Nat.cast_le]
      exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
    have hLe : (∏ p ∈ m.primeFactors, (p : ℝ)) ≤ (m : ℝ) := by
      rw [← Nat.cast_prod, Nat.cast_le]
      exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have hLog := Real.log_le_log (zero_lt_one.trans_le hOne) hLe
    refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hLog hc), ?_⟩
    split_ifs with h
    · exact sub_le_self _ (mul_nonneg hc (Real.log_nonneg hOne))
    · have hsq : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
        have hdv : p^2 ∣ m := by simpa only [pow_two] using hd
        have hf := Nat.mem_primeFactors.mpr
          ⟨hp, (dvd_mul_right p p).trans hd, Nat.ne_of_gt hm⟩
        h ⟨p, hp, large_of_rough hr hf, hdv⟩
      have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hsq)
      rw [Nat.cast_prod] at he
      simp only [he, sub_self, le_refl]
  · simp [U, hr]

end FiveCycle.MassConvolution
end

/- Upstream section SlotAxis. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotIndex

namespace FiveCycle.SlotAxis

set_option maxHeartbeats 850000 in
noncomputable def others (P : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | 0, _ :: l => (l.map P).prod
  | i+1, a :: l => P a * others P i l

variable {l : List ℕ} {m i d j : ℕ}

set_option maxHeartbeats 850000 in
theorem restore (P : ℕ → ℝ) (hi : i < l.length) :
    others P i l * P (entry i l) = (l.map P).prod := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l => simp [others,entry,mul_comm]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      rw [others,mul_assoc]
      exact congrArg (P x * ·) (ih hi)

set_option maxHeartbeats 850000 in
theorem factor (P U : ℕ → ℝ) (hi : i < l.length) :
    others P (i+1) (splitAtFactor d i l) * U (entry (i+1) (splitAtFactor d i l)) =
      others P i l * (P d * U (entry i l / d)) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [others,splitAtFactor,entry,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.getD_some]
      ring
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      rw [splitAtFactor,others,others,mul_assoc,mul_assoc (P x) (others P i l)]
      exact congrArg (P x * ·) (ih hi)

set_option maxHeartbeats 850000 in
private theorem logs (h : ∀ a ∈ l, 0 < a) :
    (∑ i ∈ Finset.range l.length, Real.log (entry i l)) = Real.log l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, 0 < x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hp : l.prod ≠ 0 := by
      intro he
      exact (lt_irrefl 0) (hl 0 (List.prod_eq_zero_iff.mp he))
    rw [List.length_cons,Finset.sum_range_succ',List.prod_cons,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast hp),add_comm]
    exact congrArg (Real.log a + ·) (ih hl)

set_option maxHeartbeats 850000 in
theorem log_sum (hm : 0 < m) (h : l ∈ rows m j) :
    (∑ i ∈ Finset.range j, Real.log (entry i l)) = Real.log m := by
  obtain ⟨hl,he⟩ := (mem hm).mp h
  rw [← hl,logs (positive hm h),he]

end FiveCycle.SlotAxis
end

/- Upstream section SlotReplace. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotAxis

namespace FiveCycle.SlotReplace

set_option maxHeartbeats 850000 in
abbrev Test := List ℕ → ℝ
set_option maxHeartbeats 850000 in
abbrev Weight := ℕ → ℝ

set_option maxHeartbeats 850000 in
noncomputable def pureSum (P : Weight) (m j : ℕ) (H : Test) :=
  ∑ l ∈ rows m j, (l.map P).prod * H l

set_option maxHeartbeats 850000 in
noncomputable def marked (P U : Weight) (m j i : ℕ) (H : Test) :=
  ∑ l ∈ rows m j, others P i l * U (entry i l) * H l

set_option maxHeartbeats 850000 in
noncomputable def part (i : ℕ) (H : Test) : Test :=
  fun l => Real.log (entry i l) * H l

set_option maxHeartbeats 850000 in
noncomputable def rem (P U : Weight) (a : ℕ) :=
  U a * Real.log a - ∑ d ∈ a.divisors, P d * U (a/d)

variable {m j i : ℕ} (P U : Weight)

set_option maxHeartbeats 850000 in
theorem insert_all (hm : 0 < m) (hi : i < j) (H : Test) :
    marked P P m j i H = pureSum P m j H := by
  refine Finset.sum_congr rfl fun l h => ?_
  rw [restore P (hi.trans_eq ((mem hm).mp h).1.symm)]

set_option maxHeartbeats 850000 in
theorem unfold_one (hm : 0 < m) (hi : i < j) (H : Test) :
    marked P U m j i (part i H) =
      marked P U m (j+1) (i+1) (H ∘ merge i) + marked P (rem P U) m j i H := by
  rw [marked,marked,marked,← sum_expand hm hi,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l h => ?_
  have hi' := hi.trans_eq ((mem hm).mp h).1.symm
  have he : (∑ d ∈ (entry i l).divisors,
      others P (i+1) (splitAtFactor d i l) * U (entry (i+1) (splitAtFactor d i l)) *
        (H ∘ merge i) (splitAtFactor d i l)) =
      others P i l * (∑ d ∈ (entry i l).divisors, P d * U (entry i l /d)) * H l := by
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [factor P U hi',Function.comp_apply,(expand hi' hd).2.2.1]
  rw [he,part,rem]
  ring

set_option maxHeartbeats 850000 in
theorem combine (hm : 0 < m) (H : Test) (j : ℕ) :
    (∑ i ∈ Finset.range j, marked P P m j i (part i H)) =
      pureSum P m j H * Real.log m := by
  calc
    _ = ∑ i ∈ Finset.range j, pureSum P m j (part i H) :=
      Finset.sum_congr rfl fun _ hi => insert_all P hm (Finset.mem_range.mp hi) _
    _ = _ := by
      unfold pureSum part
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← Finset.mul_sum,← Finset.sum_mul,log_sum hm hl]
      ring

end FiveCycle.SlotReplace
end

/- Upstream section SlotJoin. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotReplace

namespace FiveCycle.SlotJoin

set_option maxHeartbeats 850000 in
noncomputable def avg (j : ℕ) (H : Test) : Test :=
  fun l => (∑ i ∈ Finset.range j, H (merge i l)) / j

set_option maxHeartbeats 850000 in
def first (P U : Weight) (j : ℕ) : Weight := if j = 1 then U else P

variable {m j : ℕ} (P U : Weight)

set_option maxHeartbeats 850000 in
noncomputable def exchanged (m j : ℕ) (H : Test) :=
  ∑ i ∈ Finset.range j, (marked P (first P U j - U) m j i (part i H) -
    marked P (P - U) m (j+1) (i+1) (H ∘ merge i))

set_option maxHeartbeats 850000 in
noncomputable def squares (m j : ℕ) (H : Test) :=
  ∑ i ∈ Finset.range j, marked P (SlotReplace.rem P U) m j i H

set_option maxHeartbeats 850000 in
theorem collect (hm : 0 < m) (hj : 0 < j) (H : Test) :
    (∑ i ∈ Finset.range j, marked P P m (j+1) (i+1) (H ∘ merge i)) =
      pureSum P m (j+1) (avg j H) * j := by
  calc
    _ = ∑ i ∈ Finset.range j, pureSum P m (j+1) (H ∘ merge i) :=
      Finset.sum_congr rfl fun _ hi => insert_all P hm (Nat.succ_lt_succ (Finset.mem_range.mp hi)) _
    _ = _ := by
      unfold pureSum avg
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum,mul_assoc,div_mul_cancel₀ _ (by positivity)]
      rfl

set_option maxHeartbeats 850000 in
theorem adjust (hm : 0 < m) (H : Test) (j : ℕ) :
    (∑ i ∈ Finset.range j, marked P (first P U j) m j i (part i H)) =
      pureSum (first P U j) m j H * Real.log m := by
  by_cases he : j = 1
  · subst j
    rw [← combine (first P U 1) hm H]
    simp only [Finset.sum_range_one]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h := ((mem hm).mp hl).1
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    rfl
  · simpa only [first,if_neg he] using combine P hm H j

set_option maxHeartbeats 850000 in
private theorem sub (A B : Weight) (m j i : ℕ) (H : Test) :
    marked P (A-B) m j i H = marked P A m j i H - marked P B m j i H := by
  simp only [marked,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

set_option maxHeartbeats 850000 in
theorem raw (hm : 0 < m) (hj : 0 < j) (H : Test) :
    pureSum (first P U j) m j H * Real.log m - pureSum P m (j+1) (avg j H) * j =
      exchanged P U m j H + squares P U m j H := by
  rw [← adjust P U hm,← collect P hm hj,← Finset.sum_sub_distrib,exchanged,squares,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sub,sub,unfold_one P U hm (Finset.mem_range.mp hi)]
  ring

end FiveCycle.SlotJoin
end

/- Upstream section SlotTelescoping. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.SlotJoin

namespace FiveCycle.SlotTelescoping

set_option maxHeartbeats 850000 in
noncomputable def norm (m j : ℕ) := ((j-1).factorial:ℝ) / Real.log m ^ j

set_option maxHeartbeats 850000 in
noncomputable def T (P : Weight) (m j : ℕ) (H : Test) := pureSum P m j H * norm m j

set_option maxHeartbeats 850000 in
noncomputable def level (e : ℝ) (g : ℕ → Test) : ℕ → Test
  | 0 => fun _ => 0
  | 1 => fun _ => -e
  | j+2 => fun l => avg (j+1) (level e g (j+1)) l + g (j+2) l

variable {m j n : ℕ} (P U : Weight) (e : ℝ) (g : ℕ → Test)

set_option maxHeartbeats 850000 in
noncomputable def V (m j : ℕ) :=
  exchanged P U m j (level e g j) * (norm m j / Real.log m)

set_option maxHeartbeats 850000 in
noncomputable def E (m j : ℕ) :=
  squares P U m j (level e g j) * (norm m j / Real.log m)

set_option maxHeartbeats 850000 in
theorem step (hm : 1 < m) (hj : 0 < j) :
    T (first P U j) m j (level e g j) - T P m (j+1) (level e g (j+1)) +
      T P m (j+1) (g (j+1)) = V P U e g m j + E P U e g m j := by
  have hh : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have he : norm m (j+1) = j * (norm m j / Real.log m) := by
    unfold norm
    have hf : j.factorial = j*(j-1).factorial := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact Nat.factorial_succ i
    rw [Nat.add_sub_cancel,hf,Nat.cast_mul,pow_succ]
    ring
  have hl : pureSum P m (j+1) (level e g (j+1)) =
      pureSum P m (j+1) (avg j (level e g j)) + pureSum P m (j+1) (g (j+1)) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp only [pureSum,level,mul_add,Finset.sum_add_distrib]
  rw [V,E,← add_mul,← raw P U (by omega : 0 < m) hj,T,T,T,hl,he,sub_mul]
  have hc : Real.log m * (norm m j / Real.log m) = norm m j :=
    mul_div_cancel₀ _ hh.ne'
  rw [mul_assoc _ (Real.log m),hc]
  ring

set_option maxHeartbeats 850000 in
theorem anchor (hm : 1 < m) :
    T (first P U 1) m 1 (level e g 1) = -(e * (U m / Real.log m)) := by
  have he : rows m 1 = {[m]} := by
    ext l
    rw [mem (by omega : 0 < m),Finset.mem_singleton]
    constructor
    · rintro ⟨hh,hp⟩
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hh
      simpa using hp
    · rintro rfl; simp
  simp only [T,pureSum,he,Finset.sum_singleton,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,first,ite_true,level,norm,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,pow_one]
  ring

set_option maxHeartbeats 850000 in
theorem identity (hm : 1 < m) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, T P m (j+1) (g (j+1))) =
      T (first P U n) m n (level e g n) + e * (U m / Real.log m) +
      (∑ j ∈ Finset.Ico 1 n, V P U e g m j) +
      (∑ j ∈ Finset.Ico 1 n, E P U e g m j) := by
  induction n, hn using Nat.le_induction with
  | base => simp [anchor P U e g hm]
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn,Finset.sum_Ico_succ_top hn,Finset.sum_Ico_succ_top hn,ih,
      show first P U (n+1) = P by unfold first; rw [if_neg (by omega)]]
    linarith only [step P U e g hm (show 0 < n by omega)]

end FiveCycle.SlotTelescoping
end

/- Upstream section SlotWeight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SlotWeight

set_option maxHeartbeats 650000 in
noncomputable def axis (p R : ℕ) (x : ℝ) :=
  MassRamp.cut p R x / max ((↑(4*p+1:ℕ):ℝ)/R) x

set_option maxHeartbeats 650000 in
noncomputable def g (p R j m : ℕ) (l : List ℕ) :=
  (l.map (fun (q : ℕ) => axis p R (Real.log q / Real.log m))).prod /
    ((j.factorial:ℝ)*(↑((j-1).factorial):ℝ))

set_option maxHeartbeats 650000 in
private theorem axis_mul {p R : ℕ} (hR : 0 < R) (x : ℝ) :
    x * axis p R x = MassRamp.cut p R x := by
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  by_cases h : x ≤ (↑(4*p+1:ℕ):ℝ)/R
  · have hsmall := (le_div_iff₀ hR').mp h
    have hc : MassRamp.cut p R x = 0 := by
      unfold MassRamp.cut
      rw [max_eq_left (by linarith only [hsmall]), min_eq_right zero_le_one]
    simp [axis, hc]
  · have hlarge := lt_of_not_ge h
    have hx : 0 < x := (div_pos (by positivity) hR').trans hlarge
    rw [axis, max_eq_right hlarge.le]
    field_simp [hx.ne']

set_option maxHeartbeats 650000 in
private theorem factor {p R m w q : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0) (hq : q.Prime) :
    MassConvolution.P w q * axis p R (Real.log q / Real.log m) =
      Real.log m * MassRamp.ramp p R m q := by
  by_cases h : w < q
  · rw [MassConvolution.P, if_pos ⟨hq, h⟩]
    have hlog : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
    have hqlog : Real.log q = Real.log m * (Real.log q / Real.log m) := by
      field_simp [hlog]
    calc
      _ = (Real.log m * (Real.log q / Real.log m)) *
          axis p R (Real.log q / Real.log m) := congrArg (· * _) hqlog
      _ = _ := by rw [mul_assoc, axis_mul hR]; rfl
  · simp [MassConvolution.P, hq, h, hw q hq.one_le (le_of_not_gt h)]

set_option maxHeartbeats 650000 in
private theorem list_product {p R m w : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0)
    {l : List ℕ} (hp : ∀ q ∈ l, q.Prime) :
    (l.map (MassConvolution.P w)).prod *
      (l.map (fun (q : ℕ) => axis p R (Real.log q / Real.log m))).prod =
        (Real.log m)^l.length * (l.map (MassRamp.ramp p R m)).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq := factor hm hR hw (hp q List.mem_cons_self)
    have hl := ih fun a ha => hp a (List.mem_cons_of_mem q ha)
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      _ = (MassConvolution.P w q * axis p R (Real.log q / Real.log m)) *
          ((l.map (MassConvolution.P w)).prod *
            (l.map (fun (a : ℕ) => axis p R (Real.log a / Real.log m))).prod) := by ring
      _ = _ := by rw [hq, hl]; ring

set_option maxHeartbeats 650000 in
private theorem eq_piece {p R m w j : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0)
    {l : List ℕ} (hlen : l.length = j) (hp : ∀ q ∈ l, q.Prime) :
    (l.map (MassConvolution.P w)).prod * g p R j m l *
        ((↑((j-1).factorial):ℝ)/(Real.log m)^j) = MassFilter.piece p R m l := by
  have hlog : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj' : ((j-1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j-1))
  have hl := list_product hm hR hw hp
  rw [hlen] at hl
  rw [g, ← mul_div_assoc ((l.map (MassConvolution.P w)).prod), hl, MassFilter.piece, hlen]
  field_simp [hlog, hj, hj']

set_option maxHeartbeats 650000 in
theorem sum_eq {p R m w : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0) (j : ℕ) :
    (∑ l ∈ SlotRows.rows m j, (l.map (MassConvolution.P w)).prod * g p R j m l *
      ((↑((j-1).factorial):ℝ)/(Real.log m)^j)) =
      ∑ l ∈ (MassFilter.orders m).filter (fun l => l.length = j), MassFilter.piece p R m l := by
  let f (l : List ℕ) := (l.map (MassConvolution.P w)).prod * g p R j m l *
    ((↑((j-1).factorial):ℝ)/(Real.log m)^j)
  change (∑ l ∈ SlotRows.rows m j, f l) = _
  have hm' : 0 < m := (by decide : 0 < 1).trans hm
  let S := (SlotRows.rows m j).filter (fun l => ∀ q ∈ l, q.Prime)
  calc
    _ = ∑ l ∈ S, f l := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hn
      have hh : ¬ ∀ q ∈ l, q.Prime := fun hp => hn (Finset.mem_filter.mpr ⟨hl, hp⟩)
      push Not at hh
      obtain ⟨q, hq, hp⟩ := hh
      have hzero : (l.map (MassConvolution.P w)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, by simp [MassConvolution.P, hp]⟩)
      simp [f, hzero]
    _ = ∑ l ∈ S, MassFilter.piece p R m l := by
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨hrow, hprime⟩ := Finset.mem_filter.mp hl
      exact eq_piece hm hR hw ((SlotRows.mem hm').mp hrow).1 hprime
    _ = _ := by
      dsimp only [S]
      rw [SlotRows.prime_rows hm']

end FiveCycle.SlotWeight
end

/- Upstream section SlotValue. -/
section
open scoped BigOperators Classical
open FiveCycle.MassFilter FiveCycle.MassRamp FiveCycle.MassConvolution
open FiveCycle.SlotReplace FiveCycle.SlotTelescoping

namespace FiveCycle.SlotValue

variable {m p R n t w : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def tests (p R m : ℕ) (j : ℕ) := SlotWeight.g p R j m

set_option maxHeartbeats 850000 in
private theorem large {l : List ℕ} (ht : ∀ q ∈ l, t ≤ q) : t^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (ht a List.mem_cons_self) (ih (fun q h => ht q (List.mem_cons_of_mem _ h)))

set_option maxHeartbeats 850000 in
theorem support (hm : 1 < m) (ht : 1 < t) (hx : m ≤ t^n)
    (hu : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R m q = 0)
    {l : List ℕ} (hl : l ∈ orders m) (he : piece p R m l ≠ 0) : l.length ≤ n := by
  have ha := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have hh : ∀ q ∈ l, t ≤ q := by
    intro q hq
    by_contra! h
    have hp := Nat.prime_of_mem_primeFactorsList (ha.mem_iff.mp hq)
    have hz : (l.map (ramp p R m)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨q,hq,hu q hp.pos h.le⟩)
    exact he (by rw [piece,hz,zero_div])
  have hb : l.prod = m := ha.prod_eq.trans (Nat.prod_primeFactorsList (by omega))
  exact (Nat.pow_le_pow_iff_right ht).mp ((large hh).trans (hb.le.trans hx))

set_option maxHeartbeats 850000 in
theorem value (hm : 1 < m) (ht : 1 < t) (hx : m ≤ t^n) (hR : 0 < R) (hw : w ≤ t)
    (hu : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R m q = 0) :
    (∑ j ∈ Finset.Ico 1 n, T (P w) m (j+1) (tests p R m (j+1))) =
      if m.Prime then 0 else weight p R m := by
  have hs : ∀ j : ℕ, T (P w) m j (tests p R m j) =
      ∑ l ∈ orders m, if l.length = j then piece p R m l else 0 := by
    intro j
    rw [T,pureSum,Finset.sum_mul,← Finset.sum_filter]
    exact SlotWeight.sum_eq hm hR (fun q h h' => hu q h (h'.trans hw)) j
  simp only [hs]
  rw [Finset.sum_comm]
  by_cases hp : m.Prime
  · rw [if_pos hp]
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun j hj => if_neg ?_
    have he := (List.mem_permutations.mp (List.mem_toFinset.mp hl)).length_eq
    rw [Nat.primeFactorsList_prime hp,List.length_singleton] at he
    have := (Finset.mem_Ico.mp hj).1
    omega
  rw [if_neg hp,weight]
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases he : piece p R m l = 0
  · simp [he]
  have hhi := support hm ht hx hu hl he
  have hlo : 2 ≤ l.length := by
    have ha := List.mem_permutations.mp (List.mem_toFinset.mp hl)
    have hb := ha.prod_eq.trans (Nat.prod_primeFactorsList (by omega : m ≠ 0))
    match l with
    | [] => simp at hb; omega
    | [a] =>
      have h := Nat.prime_of_mem_primeFactorsList (ha.mem_iff.mp List.mem_cons_self)
      simp at hb
      exact False.elim (hp (hb ▸ h))
    | _ :: _ :: _ => simp
  rw [Finset.sum_eq_single_of_mem (l.length-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    (fun j _ hj => if_neg (by omega)),if_pos (by omega)]

end FiveCycle.SlotValue
end

/- Upstream section SlotSum. -/
section
open scoped BigOperators Classical
open FiveCycle.MassBox FiveCycle.MassTarget FiveCycle.MassFilter FiveCycle.MassRamp FiveCycle.MassData
open FiveCycle.SlotReplace FiveCycle.SlotTelescoping FiveCycle.SlotValue FiveCycle.MassConvolution

namespace FiveCycle.SlotSum

set_option maxHeartbeats 850000 in
noncomputable def centerSum (s m : ℕ) (f : Weight) :=
  scale (N s m) * ∑ i ∈ Finset.Ioc (N s m) (2*N s m), f i * (F s m i - center s m)

set_option maxHeartbeats 850000 in
noncomputable def lastTerm (p R w n : ℕ) (e : ℝ) (i : ℕ) :=
  T (P w) i n (level e (tests p R i) n)

set_option maxHeartbeats 850000 in
noncomputable def single (w : ℕ) (c : ℝ) (i : ℕ) := U w i c / Real.log i

set_option maxHeartbeats 850000 in
noncomputable def shift (p R w n : ℕ) (e c : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.Ico 1 n, V (P w) (fun d => U w d c) e (tests p R i) i j

set_option maxHeartbeats 850000 in
noncomputable def square (p R w n : ℕ) (e c : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.Ico 1 n, E (P w) (fun d => U w d c) e (tests p R i) i j

set_option maxHeartbeats 850000 in
structure Grid (s r p m n w : ℕ) : Prop where
  positive : 0 < denom s r p
  height : 2 ≤ n
  exists_cut : ∃ t : ℕ, 1 < t ∧ w ≤ t ∧ 2*N s m ≤ t^n ∧
    ∀ i ∈ Finset.Ioc (N s m) (2*N s m), ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p (denom s r p) i q = 0

variable {s r p m n w : ℕ} (a : Grid s r p m n w) (e c : ℝ)

include a in
set_option maxHeartbeats 850000 in
theorem identity : total s r p m =
    centerSum s m (lastTerm p (denom s r p) w n e) +
    e * centerSum s m (single w c) +
    centerSum s m (shift p (denom s r p) w n e c) +
    centerSum s m (square p (denom s r p) w n e c) := by
  let I := Finset.Ioc (N s m) (2*N s m)
  let R := denom s r p
  have he : composites (N s m) = I.filter (fun i => ¬ i.Prime) := by
    ext i
    simp only [composites,primes,I,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  obtain ⟨t,ht,hw,hx,hu⟩ := a.exists_cut
  have hn := a.height
  have hh (i : ℕ) (hi : i ∈ I) :
      (if i.Prime then 0 else weight p R i) =
      lastTerm p R w n e i + e * single w c i + shift p R w n e c i + square p R w n e c i := by
    obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hi
    have hm : 1 < i := lt_of_le_of_lt (by unfold N; exact Nat.pow_pos (by decide)) hl
    have h := SlotTelescoping.identity (P w) (fun d => U w d c) e (tests p R i)
      hm (show 1 ≤ n by omega)
    rw [SlotJoin.first,if_neg (by omega : n ≠ 1)] at h
    rw [← value hm ht (hh.trans hx) a.positive hw (hu i hi)]
    exact h
  rw [total,he,Finset.sum_filter]
  unfold centerSum
  rw [mul_left_comm e,← mul_add,← mul_add,← mul_add,Finset.mul_sum _ _ e,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := hh i hi
  unfold R at hi'
  by_cases hp : i.Prime
  · rw [if_pos hp] at hi'
    rw [if_neg (not_not.mpr hp)]
    linarith only [congrArg (fun x => x * (F s m i - center s m)) hi']
  · rw [if_neg hp] at hi'
    rw [if_pos hp,hi']
    ring

include a in
set_option maxHeartbeats 850000 in
theorem enough
    (hl : centerSum s m (lastTerm p (denom s r p) w n e) ≤ center s m/64)
    (hu : e * centerSum s m (single w c) ≤ center s m/64)
    (hv : centerSum s m (shift p (denom s r p) w n e c) ≤ center s m/64)
    (hq : centerSum s m (square p (denom s r p) w n e c) ≤ center s m/64) :
    Correlation s r p m := by
  rw [Correlation,identity a e c]
  linarith only [hl,hu,hv,hq]

end FiveCycle.SlotSum
end

/- Upstream section ShiftLayer. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution FiveCycle.SlotJoin FiveCycle.SlotTelescoping FiveCycle.SlotIndex

namespace FiveCycle.ShiftLayer

set_option maxHeartbeats 850000 in
noncomputable def front (P U : Weight) (m j : ℕ) (H : Test) :=
  (∑ i ∈ Finset.range j, marked P (first P U j - U) m j i (part i H)) *
    (SlotTelescoping.norm m j / Real.log m)

set_option maxHeartbeats 850000 in
noncomputable def back (P U : Weight) (m j : ℕ) (H : Test) :=
  (∑ i ∈ Finset.range j, marked P (P - U) m (j+1) (i+1) (H ∘ merge i)) *
    (SlotTelescoping.norm m j / Real.log m)

variable {n : ℕ}

set_option maxHeartbeats 850000 in
theorem translate (hn : 1 ≤ n) (f : ℕ → ℝ) (hf : f 1 = 0) :
    (∑ j ∈ Finset.Ico 1 n, f j) =
    ∑ j ∈ Finset.Ico 1 n, if j+1 < n then f (j+1) else 0 := by
  let g (j : ℕ) := if j < n then f j else 0
  have he := Finset.sum_Ico_sub g hn
  rw [Finset.sum_sub_distrib] at he
  have h : (∑ j ∈ Finset.Ico 1 n, g j) = ∑ j ∈ Finset.Ico 1 n, f j :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_Ico.mp hj).2
  rw [h,show g n = 0 by simp [g],show g 1 = 0 by simp [g,hf],sub_zero] at he
  exact (sub_eq_zero.mp he).symm

set_option maxHeartbeats 850000 in
theorem levels (P U : Weight) (m : ℕ) (e : ℝ) (g : ℕ → Test) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, V P U e g m j) =
      ∑ j ∈ Finset.Ico 1 n, ((if j+1 < n then front P U m (j+1) (level e g (j+1)) else 0)
          - back P U m j (level e g j)) := by
  have h (j : ℕ) : V P U e g m j =
      front P U m j (level e g j) - back P U m j (level e g j) := by
    rw [V,exchanged,Finset.sum_sub_distrib,sub_mul,front,back]
  simp only [h,Finset.sum_sub_distrib]
  rw [translate hn (fun j => front P U m j (level e g j)) (by simp [front,first,marked])]

end FiveCycle.ShiftLayer
end

/- Upstream section ShiftKernel. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution FiveCycle.SlotJoin FiveCycle.SlotTelescoping FiveCycle.SlotIndex

namespace FiveCycle.ShiftKernel

open FiveCycle.ShiftLayer

set_option maxHeartbeats 850000 in
noncomputable def Utest (n m j i : ℕ) (H : Test) : Test := fun l =>
  if j+1 < n then (Real.log (entry i l)/Real.log m) * H l else 0

set_option maxHeartbeats 850000 in
noncomputable def Vtest (j i : ℕ) (H : Test) : Test := fun l =>
  if i = 0 then 0 else H (merge (i-1) l) / j

set_option maxHeartbeats 850000 in
noncomputable def kernel (n m j i : ℕ) (H : ℕ → Test) : Test := fun l =>
  Utest n m j i (H (j+1)) l - Vtest j i (H j) l

variable {j : ℕ} (P U : Weight) (m n : ℕ)

set_option maxHeartbeats 850000 in
theorem upper (hj : 1 ≤ j) (H : Test) :
    (if j+1 < n then front P U m (j+1) H else 0) =
    SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked P (P-U) m (j+1) i (Utest n m j i H) := by
  by_cases hn : j+1 < n
  · rw [if_pos hn,front,first,if_neg (by omega : j+1 ≠ 1),Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [marked,marked,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Utest,if_pos hn,part]
    ring
  simp [hn,marked,Utest]

set_option maxHeartbeats 850000 in
theorem lower (hj : 1 ≤ j) (H : Test) :
    back P U m j H =
    SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked P (P-U) m (j+1) i (Vtest j i H) := by
  have he : SlotTelescoping.norm m (j+1) =
      j * (SlotTelescoping.norm m j / Real.log m) := by
    have hf : j.factorial = j*(j-1).factorial := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact Nat.factorial_succ i
    rw [SlotTelescoping.norm,SlotTelescoping.norm,Nat.add_sub_cancel,hf,Nat.cast_mul,pow_succ]
    ring
  have hz : marked P (P-U) m (j+1) 0 (Vtest j 0 H) = 0 := by simp [marked,Vtest]
  rw [Finset.sum_range_succ',hz,add_zero,he,back,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marked,marked,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Vtest,if_neg (by omega : i+1 ≠ 0),Nat.add_sub_cancel,Function.comp_apply]
  have hp : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  field_simp

set_option maxHeartbeats 850000 in
theorem combine (hj : 1 ≤ j) (H : ℕ → Test) :
    (if j+1 < n then front P U m (j+1) (H (j+1)) else 0) - back P U m j (H j) =
    SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked P (P-U) m (j+1) i (kernel n m j i H) := by
  rw [upper P U m n hj,lower P U m hj,← mul_sub,← Finset.sum_sub_distrib]
  simp only [marked,kernel,mul_sub,Finset.sum_sub_distrib]

end FiveCycle.ShiftKernel
end

/- Upstream section TerminalSwap. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TerminalSwap

set_option maxHeartbeats 650000 in
def swap (i j : ℕ) (l : List ℕ) : List ℕ :=
  if h : i < l.length ∧ j < l.length then
    List.ofFn (l.get ∘ Equiv.swap (⟨i, h.1⟩ : Fin l.length) ⟨j, h.2⟩)
  else l

variable {i j k : ℕ} {l : List ℕ}

set_option maxHeartbeats 650000 in
private theorem fin_swap_val {n : ℕ} (hi : i < n) (hj : j < n) (k : Fin n) :
    (Equiv.swap (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ k).val = Equiv.swap i j k.val := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

set_option maxHeartbeats 650000 in
theorem perm (hi : i < l.length) (hj : j < l.length) : (swap i j l).Perm l := by
  rw [swap, dif_pos ⟨hi, hj⟩]
  simpa only [List.ofFn_get] using
    (Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩).ofFn_comp_perm l.get

set_option maxHeartbeats 650000 in
private theorem entry_eq_elem (hk : k < l.length) : SlotIndex.entry k l = l[k] := by
  simp [SlotIndex.entry, List.getElem?_eq_getElem hk]

set_option maxHeartbeats 650000 in
private theorem entry_ofFn {n : ℕ} (f : Fin n → ℕ) (hk : k < n) :
    SlotIndex.entry k (List.ofFn f) = f ⟨k, hk⟩ := by
  have h : k < (List.ofFn f).length := by simpa using hk
  rw [entry_eq_elem h, List.getElem_ofFn]

set_option maxHeartbeats 650000 in
private theorem swap_lt (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    Equiv.swap i j k < l.length := by
  rw [← fin_swap_val hi hj ⟨k, hk⟩]
  exact (Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩ ⟨k, hk⟩).isLt

set_option maxHeartbeats 650000 in
theorem entry (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    SlotIndex.entry k (swap i j l) = SlotIndex.entry (Equiv.swap i j k) l := by
  rw [swap, dif_pos ⟨hi, hj⟩, entry_ofFn _ hk, entry_eq_elem (swap_lt hi hj hk)]
  exact congrArg l.get (Fin.ext (fin_swap_val hi hj ⟨k, hk⟩))

set_option maxHeartbeats 650000 in
theorem involutive (hi : i < l.length) (hj : j < l.length) :
    swap i j (swap i j l) = l := by
  have hlen := (perm hi hj).length_eq
  have hi' : i < (swap i j l).length := by omega
  have hj' : j < (swap i j l).length := by omega
  refine List.ext_getElem ((perm hi' hj').length_eq.trans hlen) fun k hk hk' => ?_
  rw [← entry_eq_elem hk, ← entry_eq_elem hk']
  rw [entry hi' hj' (by omega : k < (swap i j l).length)]
  rw [entry hi hj (swap_lt hi hj hk'), Equiv.swap_apply_self]

set_option maxHeartbeats 650000 in
theorem sum_eq {m n : ℕ} (hm : 0 < m) (hi : i < n) (hj : j < n)
    (P : ℕ → ℝ) (f : List ℕ → ℝ) :
    (∑ l ∈ SlotRows.rows m n, (l.map P).prod * f (swap i j l)) =
      ∑ l ∈ SlotRows.rows m n, (l.map P).prod * f l := by
  let S := SlotRows.rows m n
  have hbounds (a : List ℕ) (ha : a ∈ S) : i < a.length ∧ j < a.length := by
    have hlen := ((SlotRows.mem hm).mp ha).1
    omega
  have hperm (a : List ℕ) (ha : a ∈ S) : (swap i j a).Perm a :=
    perm (hbounds a ha).1 (hbounds a ha).2
  have hmem (a : List ℕ) (ha : a ∈ S) : swap i j a ∈ S := by
    obtain ⟨hlen, hp⟩ := (SlotRows.mem hm).mp ha
    exact (SlotRows.mem hm).mpr
      ⟨(hperm a ha).length_eq.trans hlen, (hperm a ha).prod_eq.trans hp⟩
  have hinv (a : List ℕ) (ha : a ∈ S) : swap i j (swap i j a) = a :=
    involutive (hbounds a ha).1 (hbounds a ha).2
  calc
    _ = ∑ a ∈ S, ((swap i j a).map P).prod * f (swap i j a) := by
      exact Finset.sum_congr rfl fun a ha =>
        congrArg (· * f (swap i j a)) ((hperm a ha).map P).prod_eq.symm
    _ = _ := Finset.sum_bij' (fun a _ => swap i j a) (fun a _ => swap i j a)
      hmem hmem hinv hinv (fun _ _ => rfl)

end FiveCycle.TerminalSwap
end

/- Upstream section ShiftSwap. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotAxis FiveCycle.SlotIndex

namespace FiveCycle.ShiftSwap

set_option maxHeartbeats 650000 in
private theorem others_eraseIdx (P : ℕ → ℝ) (i : ℕ) (l : List ℕ) :
    others P i l = ((l.eraseIdx i).map P).prod := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons q l =>
      simp only [others, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, ih]

set_option maxHeartbeats 650000 in
private theorem entry_cons_erase_perm {i : ℕ} {l : List ℕ} (hi : i < l.length) :
    (entry i l :: l.eraseIdx i).Perm l := by
  rw [entry, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_cons_eraseIdx_perm hi

set_option maxHeartbeats 650000 in
theorem others_swap (P : ℕ → ℝ) {i : ℕ} {l : List ℕ} (hi : i < l.length) :
    others P i (TerminalSwap.swap 0 i l) = others P 0 l := by
  have h0 : 0 < l.length := (Nat.zero_le i).trans_lt hi
  have hp := TerminalSwap.perm h0 hi
  have hi' : i < (TerminalSwap.swap 0 i l).length := hi.trans_eq hp.length_eq.symm
  have he := TerminalSwap.entry h0 hi hi
  rw [Equiv.swap_apply_right] at he
  have hmove := (entry_cons_erase_perm hi').trans hp
  rw [he] at hmove
  have htail := (hmove.trans (entry_cons_erase_perm h0).symm).cons_inv
  simp only [others_eraseIdx]
  exact (htail.map P).prod_eq

set_option maxHeartbeats 650000 in
theorem marked_eq {N j i : ℕ} (hN : 0 < N) (hi : i < j)
    (P D : SlotReplace.Weight) (F : SlotReplace.Test) :
    SlotReplace.marked P D N j i F =
      ∑ l ∈ rows N j, others P 0 l * D (entry 0 l) * F (TerminalSwap.swap 0 i l) := by
  let W (l : List ℕ) := others P i l * D (entry i l) * F l
  have h0 : 0 < j := (Nat.zero_le i).trans_lt hi
  have hsum := TerminalSwap.sum_eq hN h0 hi (fun _ => 1) W
  have hone (l : List ℕ) : (l.map (fun _ => (1:ℝ))).prod = 1 := by
    refine List.prod_eq_one fun v hv => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    rfl
  simp only [hone, one_mul] at hsum
  calc
    _ = ∑ l ∈ rows N j, W (TerminalSwap.swap 0 i l) := hsum.symm
    _ = _ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hil := hi.trans_eq ((SlotRows.mem hN).mp hl).1.symm
      have h0l := (Nat.zero_le i).trans_lt hil
      dsimp only [W]
      rw [others_swap P hil, TerminalSwap.entry h0l hil hil, Equiv.swap_apply_right]

end FiveCycle.ShiftSwap
end

/- Upstream section TerminalPower. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalPower

set_option maxHeartbeats 850000 in
noncomputable def A (f : Weight) (x : ℕ) := ∑ i ∈ Finset.Icc 1 x, f i

variable {x : ℕ} {a b y : ℝ} {f : Weight}

set_option maxHeartbeats 850000 in
theorem step (ha : 0 ≤ a) (hb : a ≤ b) (k : ℕ) :
    ((k:ℝ)+1) * (b-a)*a^k ≤ b^(k+1)-a^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_right ih ha
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb (k+1)) (sub_nonneg.mpr hb)
    rw [Nat.cast_succ,pow_succ b (k+1),pow_succ a (k+1)]
    rw [pow_succ a k] at hh hu ⊢
    linarith only [hh,hu]

set_option maxHeartbeats 850000 in
theorem sum (hf : ∀ i, 0 ≤ f i) (hx : A f x ≤ y) (k : ℕ) :
    ((k:ℝ)+1) * (∑ i ∈ Finset.Icc 1 x, f i*(y-A f i)^k) ≤ y^(k+1) - (y-A f x)^(k+1) := by
  induction x with
  | zero => simp [A]
  | succ x ih =>
    have he : A f (x+1) = A f x + f (x+1) := by
      unfold A
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ x+1)]
    have hl := hf (x+1)
    have h : y-A f (x+1) ≤ y-A f x := by linarith only [he,hl]
    have hh := step (sub_nonneg.mpr hx) h k
    rw [show (y-A f x)-(y-A f (x+1)) = f (x+1) by linarith only [he]] at hh
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ x+1)]
    linarith only [hh,ih (by linarith only [hx,he,hl])]

end FiveCycle.TerminalPower
end

/- Upstream section TerminalProduct. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalProduct

open FiveCycle.TerminalPower

set_option maxHeartbeats 850000 in
noncomputable def H (f : Weight) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, x => ∑ i ∈ Finset.Icc 1 x, f i * H f k (x/i)

variable {x : ℕ} {f : Weight}

set_option maxHeartbeats 850000 in
theorem upper (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 1 ≤ i → A f i ≤ Real.log i + 6)
    (hx : 1 ≤ x) (k : ℕ) :
    (k.factorial:ℝ) * H f k x ≤ (Real.log x + 6*k)^k := by
  induction k generalizing x with
  | zero => simp [H]
  | succ k ih =>
    let y := Real.log x + 6*((k:ℝ)+1)
    have hy : A f x ≤ y := by unfold y; linarith [ha x hx,Nat.cast_nonneg (α := ℝ) k]
    have hu (i : ℕ) (hi : i ∈ Finset.Icc 1 x) :
        (k.factorial:ℝ) * H f k (x/i) ≤ (y-A f i)^k := by
      obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
      have hd : 1 ≤ x/i := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hh)
      have he := Real.log_le_log (by positivity : 0 < (↑(x/i:ℕ):ℝ))
        (Nat.cast_div_le (α := ℝ))
      rw [Real.log_div (by positivity) (by positivity)] at he
      refine (ih hd).trans (pow_le_pow_left₀
        (add_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (by positivity)) ?_ k)
      unfold y
      linarith only [he,ha i hl]
    rw [H,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc,Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => ?_))
      (show 0 ≤ (k:ℝ)+1 by positivity))
      ((TerminalPower.sum hf hy k).trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hy) _)))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu i hi) (hf i)

end FiveCycle.TerminalProduct
end

/- Upstream section TerminalRows. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalRows

set_option maxHeartbeats 850000 in
theorem cons (x j : ℕ) (f : List ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 x, ∑ l ∈ rows m (j+1), f l) =
      ∑ q ∈ Finset.Icc 1 x, ∑ t ∈ Finset.Icc 1 (x/q), ∑ l ∈ rows t j, f (q::l) := by
  symm
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.1*a.2.1,a.1::a.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q,t,l⟩ h
    simp only [Finset.mem_sigma,Finset.mem_Icc] at h
    obtain ⟨⟨hq,hx⟩,⟨ht,hu⟩,hl⟩ := h
    obtain ⟨he,hp⟩ := (mem ht).mp hl
    have hh := Nat.mul_pos hq ht
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hh,?_⟩,(mem hh).mpr ?_⟩
    · exact (mul_comm q t).le.trans ((Nat.le_div_iff_mul_le hq).mp hu)
    · simp [he,hp]
  · rintro ⟨q,t,l⟩ hl ⟨q',t',l'⟩ hl' he
    simp only [Finset.mem_sigma,Finset.mem_Icc] at hl hl'
    have h := (mem hl.2.1.1).mp hl.2.2
    have h' := (mem hl'.2.1.1).mp hl'.2.2
    have hi : q::l = q'::l' := congrArg (fun z : Σ _m : ℕ, List ℕ => z.2) he
    obtain ⟨rfl,rfl⟩ := List.cons.inj hi
    rw [← h.2,← h'.2]
  · rintro ⟨m,l⟩ h
    simp only [Finset.mem_sigma,Finset.mem_Icc] at h
    obtain ⟨⟨hm,hx⟩,hl⟩ := h
    obtain ⟨he,hp⟩ := (mem hm).mp hl
    cases l with
    | nil => simp at he
    | cons q l =>
      rw [List.prod_cons] at hp
      have hh : 0 < q*l.prod := hp.symm ▸ hm
      have hq := Nat.pos_of_mul_pos_right hh
      have ht := Nat.pos_of_mul_pos_left hh
      refine ⟨⟨q,l.prod,l⟩,?_,?_⟩
      · simp only [Finset.mem_sigma,Finset.mem_Icc]
        exact ⟨⟨hq,(Nat.le_mul_of_pos_right _ ht).trans (hp.le.trans hx)⟩,
          ⟨ht,(Nat.le_div_iff_mul_le hq).mpr ((mul_comm _ _).le.trans (hp.le.trans hx))⟩,
          (mem ht).mpr ⟨Nat.succ.inj he,rfl⟩⟩
      · dsimp only; rw [hp]

set_option maxHeartbeats 850000 in
theorem flip (x : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 x, ∑ t ∈ Finset.Icc 1 (x/q), f q t) =
      ∑ t ∈ Finset.Icc 1 x, ∑ q ∈ Finset.Icc 1 (x/t), f q t := by
  have he (i : ℕ) (hi : i ∈ Finset.Icc 1 x) :
      Finset.Icc 1 (x/i) = (Finset.Icc 1 x).filter (fun j => j*i ≤ x) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Icc]
    have h := (Finset.mem_Icc.mp hi).1
    rw [← Nat.le_div_iff_mul_le h]
    exact ⟨fun ⟨hl,hu⟩ => ⟨⟨hl,hu.trans (Nat.div_le_self _ _)⟩,hu⟩,
      fun ⟨⟨hl,_⟩,hu⟩ => ⟨hl,hu⟩⟩
  calc
    _ = ∑ q ∈ Finset.Icc 1 x, ∑ t ∈ Finset.Icc 1 x, if t*q ≤ x then f q t else 0 :=
      Finset.sum_congr rfl fun q hq => by rw [he q hq,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [he t ht,Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ => by rw [mul_comm t q]

end FiveCycle.TerminalRows
end

/- Upstream section ShiftRows. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotAxis FiveCycle.SlotIndex FiveCycle.SlotReplace

namespace FiveCycle.ShiftRows

set_option maxHeartbeats 650000 in
theorem sum (N j : ℕ) {i : ℕ} (hi : i < j+1) (P D A : Weight) (H : ℕ → Test) :
    (∑ m ∈ Finset.Ioc N (2*N), A m * marked P D m (j+1) i (H m)) =
      ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        if N < u*v then A (u*v) * D u *
          (∑ l ∈ rows v j, (l.map P).prod * H (u*v) (TerminalSwap.swap 0 i (u::l)))
        else 0 := by
  let F (l : List ℕ) :=
    if N < l.prod then A l.prod * (others P 0 l * D (entry 0 l) *
      H l.prod (TerminalSwap.swap 0 i l)) else 0
  have hI : Finset.Ioc N (2*N) = (Finset.Icc 1 (2*N)).filter (fun m => N < m) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ = ∑ m ∈ Finset.Icc 1 (2*N), ∑ l ∈ rows m (j+1), F l := by
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
      by_cases h : N < m
      · rw [if_pos h, ShiftSwap.marked_eq hm0 hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hp := ((SlotRows.mem hm0).mp hl).2
        simp only [F, hp, if_pos h]
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun l hl => ?_
        have hp := ((SlotRows.mem hm0).mp hl).2
        simp only [F, hp, if_neg h]
    _ = ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        ∑ l ∈ rows v j, F (u::l) := TerminalRows.cons (2*N) j F
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
      have hv0 : 0 < v := (Finset.mem_Icc.mp hv).1
      by_cases h : N < u*v
      · rw [if_pos h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hp := ((SlotRows.mem hv0).mp hl).2
        simp only [F, List.prod_cons, hp, others, entry, List.getElem?_cons_zero,
          Option.getD_some, if_pos h]
        ring
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hp := ((SlotRows.mem hv0).mp hl).2
        simp only [F, List.prod_cons, hp, if_neg h]

end FiveCycle.ShiftRows
end

/- Upstream section ShiftFold. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotReplace

namespace FiveCycle.ShiftFold

set_option maxHeartbeats 650000 in
theorem sum (N : ℕ) (S : Finset ℕ) (P D : Weight) (A : ℕ → Weight)
    (H : ℕ → ℕ → ℕ → Test) :
    (∑ m ∈ Finset.Ioc N (2*N), ∑ j ∈ S, A m j *
      (∑ i ∈ Finset.range (j+1), marked P D m (j+1) i (H m j i))) =
      ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        if N < u*v then D u *
          (∑ j ∈ S, A (u*v) j *
            (∑ l ∈ rows v j, (l.map P).prod *
              (∑ i ∈ Finset.range (j+1), H (u*v) j i (TerminalSwap.swap 0 i (u::l)))))
        else 0 := by
  let L (m j i : ℕ) := A m j * marked P D m (j+1) i (H m j i)
  let B (u v j i : ℕ) :=
    ∑ l ∈ rows v j, (l.map P).prod * H (u*v) j i (TerminalSwap.swap 0 i (u::l))
  let W (u v j i : ℕ) := if N < u*v then A (u*v) j * D u * B u v j i else 0
  let I : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun j => Finset.range (j+1))
  let J : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 (2*N)).sigma (fun u => Finset.Icc 1 (2*N/u))
  calc
    _ = ∑ m ∈ Finset.Ioc N (2*N), ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), L m j i := by
      simp only [L, Finset.mul_sum]
    _ = ∑ j ∈ S, ∑ m ∈ Finset.Ioc N (2*N), ∑ i ∈ Finset.range (j+1), L m j i :=
      Finset.sum_comm
    _ = ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), ∑ m ∈ Finset.Ioc N (2*N), L m j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), ∑ u ∈ Finset.Icc 1 (2*N),
        ∑ v ∈ Finset.Icc 1 (2*N/u), W u v j i := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
      exact ShiftRows.sum N j (Finset.mem_range.mp hi) P D (fun m => A m j) (fun m => H m j i)
    _ = ∑ a ∈ I, ∑ b ∈ J, W b.1 b.2 a.1 a.2 := by simp only [I, J, Finset.sum_sigma]
    _ = ∑ b ∈ J, ∑ a ∈ I, W b.1 b.2 a.1 a.2 := Finset.sum_comm
    _ = ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), W u v j i := by
      simp only [I, J, Finset.sum_sigma]
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : N < u*v
      · rw [if_pos h, Finset.mul_sum S _ (D u)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [W, if_pos h]
        have hB : (∑ i ∈ Finset.range (j+1), B u v j i) =
            ∑ l ∈ rows v j, (l.map P).prod *
              (∑ i ∈ Finset.range (j+1), H (u*v) j i (TerminalSwap.swap 0 i (u::l))) := by
          unfold B
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
        rw [← Finset.mul_sum, hB]
        ring
      · simp [W, h]

end FiveCycle.ShiftFold
end

/- Upstream section ShiftTriangle. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution FiveCycle.SlotJoin FiveCycle.SlotTelescoping FiveCycle.SlotIndex

namespace FiveCycle.ShiftTriangle

open FiveCycle.SlotSum FiveCycle.MassBox FiveCycle.MassData FiveCycle.ShiftKernel

set_option maxHeartbeats 850000 in
noncomputable def delta (w : ℕ) (c : ℝ) : Weight := P w - (fun i => U w i c)

set_option maxHeartbeats 850000 in
noncomputable def Ktest (p R n : ℕ) (e : ℝ) (m j i : ℕ) : Test :=
  kernel n m j i (level e (SlotValue.tests p R m))

set_option maxHeartbeats 850000 in
noncomputable def row (p R n : ℕ) (e : ℝ) (u v j : ℕ) (l : List ℕ) :=
  ∑ i ∈ Finset.range (j+1), Ktest p R n e (u*v) j i (TerminalSwap.swap 0 i (u::l))

set_option maxHeartbeats 850000 in
noncomputable def B (N p R w n : ℕ) (e : ℝ) (u v : ℕ) :=
  Real.log (↑(2*N:ℕ):ℝ) * ∑ j ∈ Finset.Ico 1 n, SlotTelescoping.norm (u*v) (j+1) *
    ∑ l ∈ rows v j, (l.map (P w)).prod * row p R n e u v j l

set_option maxHeartbeats 850000 in
noncomputable def tri (N : ℕ) (G D : Weight) (b : ℕ → Weight) :=
  (1/(N:ℝ)) * ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
    if N < u*v then G (u*v) * D u * b u v else 0

variable {n : ℕ} (p R w : ℕ) (e c : ℝ)

set_option maxHeartbeats 850000 in
theorem pointwise (hn : 1 ≤ n) (m : ℕ) :
    shift p R w n e c m = ∑ j ∈ Finset.Ico 1 n, SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked (P w) (delta w c) m (j+1) i (Ktest p R n e m j i) := by
  rw [shift,ShiftLayer.levels _ _ _ _ _ hn]
  exact Finset.sum_congr rfl fun j hj => ShiftKernel.combine _ _ _ _ (Finset.mem_Ico.mp hj).1 _

set_option maxHeartbeats 850000 in
theorem identity (hn : 1 ≤ n) (s m : ℕ) :
    centerSum s m (shift p R w n e c) =
    tri (N s m) (fun i => F s m i - center s m) (delta w c) (B (N s m) p R w n e) := by
  let G (i : ℕ) := F s m i - center s m
  let A (i j : ℕ) := G i * SlotTelescoping.norm i (j+1)
  have he (i : ℕ) : shift p R w n e c i * G i =
      ∑ j ∈ Finset.Ico 1 n, A i j *
        ∑ k ∈ Finset.range (j+1), marked (P w) (delta w c) i (j+1) k (Ktest p R n e i j k) := by
    rw [pointwise p R w e c hn,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm _ (G i),← mul_assoc]
  change scale (N s m) * (∑ i ∈ Finset.Ioc (N s m) (2*N s m), shift p R w n e c i * G i) =
    tri (N s m) G (delta w c) (B (N s m) p R w n e)
  rw [Finset.sum_congr rfl (fun i _ => he i),ShiftFold.sum,tri,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : N s m < u*v
  · rw [if_pos h,if_pos h,B,scale]
    simp only [A,mul_assoc,← Finset.mul_sum,row]
    ring
  rw [if_neg h,if_neg h,mul_zero,mul_zero]

end FiveCycle.ShiftTriangle
end
