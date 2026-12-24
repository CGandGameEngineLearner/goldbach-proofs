import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part015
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

/- Adapted from BPSW.SlotRows in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassFilter

namespace BPSW.SlotRows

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

end BPSW.SlotRows
end

/- Adapted from BPSW.SlotIndex in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows

namespace BPSW.SlotIndex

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

end BPSW.SlotIndex
end

/- Adapted from BPSW.MassConvolution in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MassConvolution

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

end BPSW.MassConvolution
end

/- Adapted from BPSW.SlotAxis in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex

namespace BPSW.SlotAxis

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

end BPSW.SlotAxis
end

/- Adapted from BPSW.SlotReplace in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis

namespace BPSW.SlotReplace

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

end BPSW.SlotReplace
end

/- Adapted from BPSW.SlotJoin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex BPSW.SlotReplace

namespace BPSW.SlotJoin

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

end BPSW.SlotJoin
end

/- Adapted from BPSW.SlotTelescoping in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotReplace BPSW.SlotJoin

namespace BPSW.SlotTelescoping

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

end BPSW.SlotTelescoping
end

/- Adapted from BPSW.SlotWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SlotWeight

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

end BPSW.SlotWeight
end

/- Adapted from BPSW.SlotValue in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassFilter BPSW.MassRamp BPSW.MassConvolution
open BPSW.SlotReplace BPSW.SlotTelescoping

namespace BPSW.SlotValue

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

end BPSW.SlotValue
end

/- Adapted from BPSW.SlotSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassBox BPSW.MassTarget BPSW.MassFilter BPSW.MassRamp BPSW.MassData
open BPSW.SlotReplace BPSW.SlotTelescoping BPSW.SlotValue BPSW.MassConvolution

namespace BPSW.SlotSum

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

end BPSW.SlotSum
end

/- Adapted from BPSW.ShiftLayer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution BPSW.SlotJoin BPSW.SlotTelescoping BPSW.SlotIndex

namespace BPSW.ShiftLayer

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

end BPSW.ShiftLayer
end

/- Adapted from BPSW.ShiftKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution BPSW.SlotJoin BPSW.SlotTelescoping BPSW.SlotIndex

namespace BPSW.ShiftKernel

open BPSW.ShiftLayer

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

end BPSW.ShiftKernel
end

/- Adapted from BPSW.TerminalSwap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TerminalSwap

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

end BPSW.TerminalSwap
end

/- Adapted from BPSW.ShiftSwap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotAxis BPSW.SlotIndex

namespace BPSW.ShiftSwap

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

end BPSW.ShiftSwap
end

/- Adapted from BPSW.TerminalPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalPower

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

end BPSW.TerminalPower
end

/- Adapted from BPSW.TerminalProduct in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalProduct

open BPSW.TerminalPower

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

end BPSW.TerminalProduct
end

/- Adapted from BPSW.TerminalRows in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalRows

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

end BPSW.TerminalRows
end

/- Adapted from BPSW.ShiftRows in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotAxis BPSW.SlotIndex BPSW.SlotReplace

namespace BPSW.ShiftRows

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

end BPSW.ShiftRows
end

/- Adapted from BPSW.ShiftFold in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotReplace

namespace BPSW.ShiftFold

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

end BPSW.ShiftFold
end

/- Adapted from BPSW.ShiftTriangle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution BPSW.SlotJoin BPSW.SlotTelescoping BPSW.SlotIndex

namespace BPSW.ShiftTriangle

open BPSW.SlotSum BPSW.MassBox BPSW.MassData BPSW.ShiftKernel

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

end BPSW.ShiftTriangle
end

/- Adapted from BPSW.TerminalHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.TerminalHarmonic

set_option maxHeartbeats 650000 in
private theorem Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]

set_option maxHeartbeats 650000 in
private theorem sum_mangoldt (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, vonMangoldt d) ≤ 6*(N : ℝ) := by
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  calc
    _ = Chebyshev.psi (N : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast, Icc_eq_Ioc]
    _ ≤ (Real.log 4 + 4)*(N : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : Real.log 4 + 4 ≤ (6 : ℝ)) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
private theorem p_le_mangoldt (w p : ℕ) : MassConvolution.P w p ≤ vonMangoldt p := by
  by_cases h : p.Prime ∧ w < p
  · rw [MassConvolution.P, if_pos h, vonMangoldt_apply_prime h.1]
  · simpa only [MassConvolution.P, if_neg h] using (vonMangoldt_nonneg : 0 ≤ vonMangoldt p)

set_option maxHeartbeats 650000 in
theorem raw (w N : ℕ) :
    (∑ p ∈ Finset.Icc 1 N, MassConvolution.P w p) ≤ 6*(N : ℝ) :=
  (Finset.sum_le_sum fun p _ => p_le_mangoldt w p).trans (sum_mangoldt N)

set_option maxHeartbeats 650000 in
private theorem sum_logs (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, Real.log k) =
      ∑ d ∈ Finset.Icc 1 N, vonMangoldt d * (↑(N/d:ℕ):ℝ) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ k then vonMangoldt d else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      have hset : k.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ k) := by
        ext d
        rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hl, (Nat.le_of_dvd hl hd).trans hh⟩, hd⟩,
          fun ⟨_, hd⟩ => ⟨hd, Nat.ne_of_gt hl⟩⟩
      rw [← Finset.sum_filter, ← hset, vonMangoldt_sum]
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if d ∣ k then vonMangoldt d else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Icc_eq_Ioc,
        Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

set_option maxHeartbeats 650000 in
private theorem weighted_sum (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, vonMangoldt d * ((N:ℝ)/(d:ℝ))) ≤
      (∑ k ∈ Finset.Icc 1 N, Real.log k) + ∑ d ∈ Finset.Icc 1 N, vonMangoldt d := by
  rw [sum_logs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv := (Nat.div_lt_iff_lt_mul hdpos).mp (Nat.lt_succ_self (N/d))
  have h : (N:ℝ)/(d:ℝ) ≤ (↑(N/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hdpos)).mpr
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr hdiv.le : (N:ℝ) ≤ (↑((N/d+1)*d:ℕ):ℝ))
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left h vonMangoldt_nonneg

set_option maxHeartbeats 650000 in
theorem upper (w : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ Finset.Icc 1 N, MassConvolution.P w p / (p:ℝ)) ≤ Real.log N + 6 := by
  have hlogs : (∑ k ∈ Finset.Icc 1 N, Real.log k) ≤ (N:ℝ)*Real.log N := calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log N := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      exact Real.log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hh)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN)
  calc
    _ ≤ (N:ℝ) * (∑ p ∈ Finset.Icc 1 N, vonMangoldt p / (p:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right
          (p_le_mangoldt w p) (Nat.cast_nonneg p)) (Nat.cast_nonneg N)
    _ = ∑ p ∈ Finset.Icc 1 N, vonMangoldt p * ((N:ℝ)/(p:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ _ := (weighted_sum N).trans
      ((add_le_add hlogs (sum_mangoldt N)).trans_eq (by ring))

end BPSW.TerminalHarmonic
end

/- Adapted from BPSW.FreezeDelta in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassConvolution

namespace BPSW.FreezeDelta

set_option maxHeartbeats 650000 in
private theorem term (w u : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |ShiftTriangle.delta w c u| ≤ P w u + c := by
  have hp : 0 ≤ P w u := by
    unfold P
    split
    · next hu => exact Real.log_nonneg (by exact_mod_cast hu.1.one_le)
    · exact le_rfl
  have hU : 0 ≤ U w u c ∧ U w u c ≤ c := by
    unfold U
    split
    · exact ⟨hc, le_rfl⟩
    · exact ⟨le_rfl, hc⟩
  change |P w u - U w u c| ≤ _
  rw [sub_eq_add_neg]
  calc
    _ ≤ |P w u| + |-U w u c| := abs_add_le _ _
    _ = P w u + U w u c := by rw [abs_of_nonneg hp, abs_neg, abs_of_nonneg hU.1]
    _ ≤ _ := add_le_add le_rfl hU.2

set_option maxHeartbeats 650000 in
theorem bound (w Y : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ u ∈ Finset.Icc 1 Y, |ShiftTriangle.delta w c u|) ≤ (6+c)*(Y:ℝ) := by
  calc
    _ ≤ ∑ u ∈ Finset.Icc 1 Y, (P w u + c) := Finset.sum_le_sum fun u _ => term w u hc
    _ = (∑ u ∈ Finset.Icc 1 Y, P w u) + (Y:ℝ)*c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ 6*(Y:ℝ) + (Y:ℝ)*c := add_le_add (TerminalHarmonic.raw w Y) le_rfl
    _ = _ := by ring

end BPSW.FreezeDelta
end

/- Adapted from BPSW.SlotLevel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SlotLevel

set_option maxHeartbeats 650000 in
noncomputable def cap (R n : ℕ) (e : ℝ) :=
  |e| + ∑ j ∈ Finset.range (n+1), (R:ℝ)^j

set_option maxHeartbeats 650000 in
private theorem axis_bound {p R : ℕ} (hR : 0 < R) (x : ℝ) :
    0 ≤ SlotWeight.axis p R x ∧ SlotWeight.axis p R x ≤ R := by
  have hp : (1 : ℝ) ≤ (↑(4*p+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd : (↑(4*p+1:ℕ):ℝ)/R ≤ max ((↑(4*p+1:ℕ):ℝ)/R) x := le_max_left _ _
  have hpos := (div_pos (zero_lt_one.trans_le hp) hR').trans_le hd
  have hscale : (1 : ℝ) ≤ (R : ℝ) * max ((↑(4*p+1:ℕ):ℝ)/R) x := by
    simpa only [mul_comm] using hp.trans ((div_le_iff₀ hR').mp hd)
  have hcut : 0 ≤ MassRamp.cut p R x ∧ MassRamp.cut p R x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  exact ⟨div_nonneg hcut.1 hpos.le, (div_le_iff₀ hpos).mpr (hcut.2.trans hscale)⟩

set_option maxHeartbeats 650000 in
private theorem product_bound {p R m : ℕ} (hR : 0 < R) (l : List ℕ) :
    let a := fun (q : ℕ) => SlotWeight.axis p R (Real.log q / Real.log m)
    0 ≤ (l.map a).prod ∧ (l.map a).prod ≤ (R:ℝ)^l.length := by
  dsimp only
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    obtain ⟨h0, h1⟩ := axis_bound (p := p) hR (Real.log q / Real.log m)
    exact ⟨mul_nonneg h0 ih.1, mul_le_mul h1 ih.2 ih.1 (Nat.cast_nonneg _)⟩

set_option maxHeartbeats 650000 in
private theorem test_bound {p R m j : ℕ} (hR : 0 < R) {l : List ℕ} (hl : l.length = j) :
    |SlotValue.tests p R m j l| ≤ (R:ℝ)^j := by
  obtain ⟨h0, h1⟩ := product_bound (p := p) (m := m) hR l
  have hf (k : ℕ) : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast (Nat.factorial_pos k)
  have hd : (1 : ℝ) ≤ (j.factorial:ℝ)*(↑((j-1).factorial):ℝ) :=
    one_le_mul_of_one_le_of_one_le (hf j) (hf (j-1))
  rw [SlotValue.tests, SlotWeight.g, abs_of_nonneg (div_nonneg h0 (zero_le_one.trans hd))]
  exact (div_le_self h0 hd).trans (hl ▸ h1)

set_option maxHeartbeats 650000 in
private theorem merge_length {i : ℕ} {l : List ℕ} (h : i+1 < l.length) :
    (SlotIndex.merge i l).length + 1 = l.length := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ => simp [SlotIndex.merge]
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons q l =>
      have hi : i+1 < l.length := by simp only [List.length_cons] at h; omega
      have hh := ih hi
      simp only [SlotIndex.merge, List.length_cons]
      omega

set_option maxHeartbeats 650000 in
private theorem avg_bound {j : ℕ} {H : SlotReplace.Test} {l : List ℕ} {B : ℝ}
    (hj : 0 < j) (hl : l.length = j+1) (hH : ∀ l : List ℕ, l.length = j → |H l| ≤ B) :
    |SlotJoin.avg j H l| ≤ B := by
  rw [SlotJoin.avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hj)).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range j, |H (SlotIndex.merge i l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, B := by
      refine Finset.sum_le_sum fun i hi => hH _ ?_
      have hi' := Finset.mem_range.mp hi
      have hm := merge_length (l := l) (by omega : i+1 < l.length)
      omega
    _ = _ := by simp [mul_comm]

set_option maxHeartbeats 650000 in
private theorem at_length {p R m : ℕ} (e : ℝ) (hR : 0 < R)
    (j : ℕ) (l : List ℕ) (hl : l.length = j) :
    |SlotTelescoping.level e (SlotValue.tests p R m) j l| ≤ cap R j e := by
  induction j generalizing l with
  | zero =>
    rw [SlotTelescoping.level, abs_zero, cap]
    positivity
  | succ j ih =>
    cases j with
    | zero =>
      rw [SlotTelescoping.level, abs_neg, cap]
      exact le_add_of_nonneg_right (by positivity)
    | succ j =>
      have ha := avg_bound (j := j+1) (l := l) (by omega) hl ih
      have hg := test_bound (p := p) (m := m) hR hl
      rw [SlotTelescoping.level]
      calc
        _ ≤ cap R (j+1) e + (R:ℝ)^(j+2) := (abs_add_le _ _).trans (add_le_add ha hg)
        _ = cap R (j+2) e := by
          unfold cap
          rw [Finset.sum_range_succ (f := fun i : ℕ => (R:ℝ)^i) (j+2), add_assoc]

set_option maxHeartbeats 650000 in
theorem bound {p R m n j : ℕ} {l : List ℕ} (e : ℝ) (hR : 0 < R) (hj : j ≤ n)
    (hl : l.length = j) :
    |SlotTelescoping.level e (SlotValue.tests p R m) j l| ≤ cap R n e := by
  refine (at_length (p := p) (m := m) e hR j l hl).trans ?_
  unfold cap
  apply add_le_add (le_refl _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hj)) (fun _ _ _ => by positivity)

end BPSW.SlotLevel
end

/- Adapted from BPSW.SlotDivisors in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotDivisors

variable {m w i j : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem nonneg (w q : ℕ) : 0 ≤ P w q := by
  unfold P
  split
  · next h => exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  exact le_rfl

set_option maxHeartbeats 850000 in
theorem pos (w i : ℕ) (l : List ℕ) : 0 ≤ others (P w) i l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp [others]
    | cons x l =>
      rw [others]
      induction l with
      | nil => simp
      | cons a l ih => exact mul_nonneg (nonneg w a) ih
  | succ i ih =>
    cases l with
    | nil => simp [others]
    | cons x l => exact mul_nonneg (nonneg w x) (ih l)

set_option maxHeartbeats 850000 in
theorem member (hm : 0 < m) (hl : l ∈ rows m j) (hi : i < j) : entry i l ∈ m.divisors := by
  obtain ⟨hl,he⟩ := (mem hm).mp hl
  have hh : i < l.length := hi.trans_eq hl.symm
  have h : entry i l ∈ l := by
    rw [entry,List.getElem?_eq_getElem hh,Option.getD_some]
    exact List.getElem_mem hh
  exact Nat.mem_divisors.mpr ⟨he ▸ List.dvd_prod h,hm.ne'⟩

set_option maxHeartbeats 850000 in
theorem logs (w : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, P w d) ≤ Real.log m := by
  have hs : MassRough.small 0 = ∅ := by simp [MassRough.small]
  have he := (MassConvolution.bound (w := 0) hm (by norm_num : (0:ℝ) ≤ 1)).1
  simp only [U,hs,Finset.disjoint_empty_left,if_true,mul_one,one_mul] at he
  refine le_trans (Finset.sum_le_sum fun d _ => ?_) (sub_nonneg.mp he)
  by_cases h : d.Prime ∧ w < d
  · exact le_of_eq (by rw [P,P,if_pos h,if_pos ⟨h.1,h.1.pos⟩])
  rw [P,if_neg h]
  exact nonneg 0 d

set_option maxHeartbeats 850000 in
theorem step (w : ℕ) (hm : 0 < m) (hl : l ∈ rows m j) (hi : i < j)
    (k : ℕ) (hk : k = i+1 ∨ (k = 0 ∧ i = 0)) :
    (∑ d ∈ (entry i l).divisors, others (P w) k (splitAtFactor d i l)) ≤
      others (P w) i l * Real.log m := by
  have ha := member hm hl hi
  have hp := Nat.pos_of_mem_divisors ha
  have hh := (logs w hp).trans (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.mem_divisors.mp ha).1)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pos w i l))
  rcases hk with rfl|⟨rfl,rfl⟩
  · rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
    have he := factor (d := d) (P w) (fun _ => 1) (hi.trans_eq ((mem hm).mp hl).1.symm)
    simpa only [mul_one] using he
  · cases l with
    | nil => have := ((mem hm).mp hl).1; simp at this; omega
    | cons a l =>
      simp only [entry,List.getElem?_cons_zero,Option.getD_some,splitAtFactor,others,
        List.map_cons,List.prod_cons,← Finset.sum_mul,Nat.sum_div_divisors]
      exact le_of_eq (mul_comm _ _)

end BPSW.SlotDivisors
end

/- Adapted from BPSW.SlotProduct in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotProduct

open BPSW.SlotReplace BPSW.SlotDivisors

variable {m w i j : ℕ} {c B : ℝ}

set_option maxHeartbeats 850000 in
theorem sum_other (w : ℕ) (hm : 0 < m) (hj : 1 ≤ j) (hi : i < j) :
    (∑ l ∈ rows m j, others (P w) i l) ≤ Real.log m ^ (j-1) := by
  induction j, hj using Nat.le_induction generalizing i with
  | base =>
    have he : rows m 1 = {[m]} := by
      ext l
      rw [mem hm,Finset.mem_singleton]
      constructor
      · rintro ⟨hl,hh⟩
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
        simpa using hh
      · rintro rfl; simp
    simp [he,show i = 0 by omega,others]
  | succ j hj ih =>
    have he : i-1 < j := by omega
    rw [← sum_expand hm he]
    refine le_trans (Finset.sum_le_sum fun l hl => SlotDivisors.step w hm hl he i
      (by omega)) ?_
    rw [← Finset.sum_mul,show j+1-1 = j-1+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (ih he)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)))

set_option maxHeartbeats 850000 in
def HasSquare (w m : ℕ) := ∃ p : ℕ, p.Prime ∧ w < p ∧ p^2 ∣ m

set_option maxHeartbeats 850000 in
noncomputable def fee (w m : ℕ) (c : ℝ) :=
  if HasSquare w m then c else 0

set_option maxHeartbeats 850000 in
theorem residual {a : ℕ} (w : ℕ) (hc : 0 ≤ c) (ha : a ∈ m.divisors) :
    |SlotReplace.rem (P w) (fun d => U w d c) a| ≤ fee w m c * Real.log m := by
  have hp := Nat.pos_of_mem_divisors ha
  have hd := (Nat.mem_divisors.mp ha).1
  have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2
  obtain ⟨hl,hu⟩ := MassConvolution.bound (w := w) hp hc
  rw [SlotReplace.rem,abs_of_nonneg hl]
  refine hu.trans ?_
  split
  · next h =>
    obtain ⟨p,hp',hw,h⟩ := h
    rw [fee,if_pos (show HasSquare w m from ⟨p,hp',hw,h.trans hd⟩)]
    exact mul_le_mul (by unfold U; split <;> first | exact le_rfl | exact hc)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a from hp))) hc
  · exact mul_nonneg (by unfold fee; split <;> positivity)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)))

set_option maxHeartbeats 850000 in
theorem bound (w : ℕ) (hm : 1 < m) (hj : 1 ≤ j) (hi : i < j)
    (hc : 0 ≤ c) (hb : 0 ≤ B) (H : Test)
    (hh : ∀ l ∈ rows m j, |H l| ≤ B) :
    |marked (P w) (SlotReplace.rem (P w) (fun d => U w d c)) m j i H| ≤
      Real.log m ^ j * fee w m c * B := by
  have hm' : 0 < m := by omega
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have hf : 0 ≤ fee w m c := by unfold fee; split <;> positivity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ l ∈ rows m j, others (P w) i l * (fee w m c * Real.log m) * B := by
      refine Finset.sum_le_sum fun l h => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (pos w i l)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (residual w hc (member hm' h hi)) (pos w i l)) (hh l h) (abs_nonneg _)
        (mul_nonneg (pos w i l) (by positivity))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sum_other w hm' hj hi) (by positivity)) hb).trans_eq ?_
      rw [mul_comm (fee w m c),← mul_assoc,← pow_succ,Nat.sub_add_cancel hj]

end BPSW.SlotProduct
end

/- Adapted from BPSW.SlotSquare in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotSquare

open BPSW.SlotLevel BPSW.SlotProduct BPSW.SlotValue BPSW.SlotTelescoping

variable {m i j R n : ℕ} {c : ℝ} (p w : ℕ) (e : ℝ)

set_option maxHeartbeats 850000 in
theorem item (hm : 1 < m) (hj : 1 ≤ j) (hn : j ≤ n) (hR : 0 < R) (hc : 0 ≤ c) :
    |E (P w) (fun d => U w d c) e (tests p R m) m j| ≤
      (j.factorial:ℝ) * (fee w m c * cap R n e / Real.log m) := by
  have hb : 0 ≤ cap R n e := by unfold cap; positivity
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have he : |SlotJoin.squares (P w) (fun d => U w d c) m j
      (level e (tests p R m) j)| ≤ j * (Real.log m ^ j * fee w m c * cap R n e) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have ht := Finset.sum_le_sum (s := Finset.range j) (fun i hi =>
      SlotProduct.bound w hm hj (Finset.mem_range.mp hi) hc hb (level e (tests p R m) j)
        (fun l h => SlotLevel.bound e hR hn ((mem (by omega : 0 < m)).mp h).1))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using ht
  have hg : 0 ≤ SlotTelescoping.norm m j / Real.log m := by unfold SlotTelescoping.norm; positivity
  rw [E,abs_mul,abs_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_right he hg).trans_eq ?_
  have hf : j.factorial = j*(j-1).factorial := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact Nat.factorial_succ i
  rw [hf,Nat.cast_mul,SlotTelescoping.norm]
  field_simp

set_option maxHeartbeats 850000 in
noncomputable def cost (R n : ℕ) (e : ℝ) :=
  (∑ j ∈ Finset.Ico 1 n, (j.factorial:ℝ)) * cap R n e

set_option maxHeartbeats 850000 in
theorem pointwise (hm : 1 < m) (n : ℕ) (hR : 0 < R) (hc : 0 ≤ c) :
    |SlotSum.square p R w n e c m| ≤ cost R n e * fee w m c / Real.log m := by
  rw [SlotSum.square]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine (Finset.sum_le_sum fun j hj => item p w e hm (Finset.mem_Ico.mp hj).1
    (Finset.mem_Ico.mp hj).2.le hR hc).trans_eq ?_
  rw [← Finset.sum_mul,cost]; ring

end BPSW.SlotSquare
end

/- Adapted from BPSW.SlotCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotCount

open BPSW.SlotSquare BPSW.SlotProduct BPSW.MassBox

variable {N w R : ℕ} {c : ℝ}

set_option maxHeartbeats 850000 in
theorem count (N : ℕ) (hw : 2 ≤ w) :
    (((Finset.Ioc N (2*N)).filter (HasSquare w)).card:ℝ) ≤ 8*(N:ℝ)/w := by
  let T := Finset.Ioc 1 (2*N+1)
  have ht := SieveSquares.bound T w (2*N+1) hw (fun _ hi => Finset.mem_Ioc.mp hi)
  by_cases hn : N = 0
  · simp [hn]
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  refine le_trans ?_ (ht.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg w)))
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hl,p,hp,hu,h⟩ := Finset.mem_filter.mp hi
      obtain ⟨hx,hy⟩ := Finset.mem_Ioc.mp hl
      change i+1 ∈ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,p,hp,hu,?_⟩
      rw [show (i+1)^2 = i*(i+2)+1 by ring,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left h _
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  · push_cast
    linarith

set_option maxHeartbeats 850000 in
theorem log_ratio (hn : 2 ≤ N) : Real.log (↑(2*N:ℕ):ℝ) ≤ 2*Real.log N := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn : (2:ℝ) ≤ N)]

set_option maxHeartbeats 850000 in
theorem sum (p n : ℕ) (e : ℝ) (hn : 2 ≤ N) (hw : 2 ≤ w) (hR : 0 < R)
    (hc : 0 ≤ c) {B : ℝ} (hb : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.Ioc N (2*N), |f i| ≤ B) :
    scale N * (∑ i ∈ Finset.Ioc N (2*N), SlotSum.square p R w n e c i * f i) ≤
      16 * cost R n e * (c/w) * B := by
  let A := cost R n e
  have ha : 0 ≤ A := by unfold A cost SlotLevel.cap; positivity
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) (Nat.cast_nonneg _)
  have he : (∑ i ∈ Finset.Ioc N (2*N), SlotSum.square p R w n e c i * f i) ≤
      ∑ i ∈ Finset.Ioc N (2*N), if HasSquare w i then A*c/Real.log N * B else 0 := by
    refine Finset.sum_le_sum fun i hi => le_trans (le_abs_self _) ?_
    have h := (Finset.mem_Ioc.mp hi).1
    have hu := Real.log_le_log (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr h.le)
    have hv := pointwise p w e (by omega : 1 < i) n hR hc
    rw [abs_mul]
    by_cases hq : HasSquare w i
    · rw [fee,if_pos hq] at hv
      rw [if_pos hq]
      exact mul_le_mul (hv.trans (div_le_div_of_nonneg_left (mul_nonneg ha hc) hl hu))
        (hf i hi) (abs_nonneg _) (by positivity)
    · rw [fee,if_neg hq,mul_zero,zero_div] at hv
      rw [if_neg hq,le_antisymm hv (abs_nonneg _),zero_mul]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (count N hw) (by positivity))) hs).trans ?_
  rw [scale]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (log_ratio hn) (Nat.cast_nonneg N)) (by positivity)).trans_eq ?_
  change _ = 16 * A * (c/w) * B
  field_simp
  ring

end BPSW.SlotCount
end

/- Adapted from BPSW.SlotCenter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassBox BPSW.MassData

namespace BPSW.SlotCenter

set_option maxHeartbeats 850000 in
noncomputable def lower (s : ℕ) := BoxPrime.mu s / 23040
set_option maxHeartbeats 850000 in
noncomputable def ratio (s : ℕ) := capValue s / lower s + 1

variable {s : ℕ}

set_option maxHeartbeats 850000 in
theorem positive (hs : 100 ≤ s) : 0 < lower s ∧ 0 < ratio s := by
  have h : 0 < lower s := div_pos (BoxPrime.mu_pos hs) (by norm_num)
  exact ⟨h,by unfold ratio capValue; positivity⟩

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ N s m ∧ lower s ≤ center s m ∧
      ∀ i ∈ Finset.Ioc (N s m) (2*N s m), |F s m i - center s m| ≤ ratio s * center s m := by
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop (step 0 1*17)]
    with m hT' hh
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ step 0 1 * 17) hh
  have b := MassData.bounds hs (by decide : 1 ≤ 1) (le_refl 17) hh
  have hn := b.zmin.trans b.zmax
  have hc : lower s ≤ center s m := by
    have ht : T₀ ≤ 2^left s m := (hT'.trans b.slots).trans (Nat.lt_two_pow_self.le)
    have hx : 8^m * 2^left s m ≤ 2^right s m := by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) b.width
    exact div_le_div_of_nonneg_right (hT _ m (12*s-3) (2*s) ht hm (by omega) hx) (by norm_num)
  refine ⟨by omega,hc,fun i hi => ?_⟩
  have hpos := (positive hs).1
  have he : 1 < 2^left s m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.ne_of_gt (hm.trans b.slots))
  have hx : X s m < (2^left s m)^(4*s+1) := by
    rw [X,← pow_mul]; exact Nat.pow_lt_pow_right (by decide) b.count
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
  rw [← b.equal] at hu
  have hb : 0 ≤ F s m i ∧ F s m i ≤ capValue s := by
    rw [F]
    split
    · exact ⟨Nat.cast_nonneg _,BoxWeight.cap (fun _ hp => (Finset.mem_filter.mp hp).2)
        (fun _ hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) he hx
        (by omega) (by omega) _⟩
    · unfold capValue; exact ⟨le_rfl,by positivity⟩
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ capValue s / lower s by unfold capValue; positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at hh
  rw [ratio,add_mul,one_mul,abs_le]
  constructor <;> linarith only [hh,hb.1,hb.2,hpos,hc]

end BPSW.SlotCenter
end

/- Adapted from BPSW.SlotEuler in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SlotEuler

set_option maxHeartbeats 650000 in
private noncomputable def factor (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)^2

set_option maxHeartbeats 650000 in
private theorem telescoping (n : ℕ) :
    (∏ i ∈ Finset.range n, factor (i+2)) =
      ((n : ℝ)+2) / (2*((n : ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, factor]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 650000 in
private theorem lower_product (S : Finset ℕ) (w : ℕ)
    (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ w) :
    (1/2 : ℝ) ≤ ∏ p ∈ S, factor p := by
  let n := w+1-2
  let T := (Finset.range n).image (fun i => i+2)
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hl, hh⟩ := hs p hp
    exact Finset.mem_image.mpr ⟨p-2, Finset.mem_range.mpr (by unfold n; omega), by omega⟩
  have hprod : (∏ p ∈ T, factor p) = ((n:ℝ)+2) / (2*((n:ℝ)+1)) := by
    unfold T
    rw [Finset.prod_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
    exact telescoping n
  calc
    _ ≤ ∏ p ∈ T, factor p := by
      rw [hprod]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        have h : (1:ℝ) ≤ (↑(i+2:ℕ):ℝ)^2 :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ i+2 by omega))
        exact sub_nonneg.mpr (div_le_one_of_le₀ h (zero_le_one.trans h))
      · intro p _ _
        exact sub_le_self _ (by positivity)

set_option maxHeartbeats 650000 in
theorem upper {w : ℕ} (hw : 1 < w) :
    0 < MassClass.V w ∧ 1 / MassClass.V w ≤ 4 * (1 + 48 * Real.log w) := by
  let S := PrimeMask.mask 1 w
  have hprime : MasterCrt.Primes S := PrimeMask.prime 1 w
  have hle (p : ℕ) (hp : p ∈ S) : p ≤ w := (PrimeMask.mem.mp hp).2.1
  have hpos : 0 < MassClass.V w := by
    unfold MassClass.V ShortPair.model
    exact Finset.prod_pos fun p hp =>
      sub_pos.mpr ((PrimeMask.limits hp).2.1.trans_lt (by norm_num))
  have hprod : (∏ p ∈ S, factor p) = MassClass.V w * ShortLogMoment.mass S := by
    change (∏ p ∈ S, factor p) =
      (∏ p ∈ S, (1 - 1/(p:ℝ))) * ∏ p ∈ S, (1 + 1/(p:ℝ))
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    unfold factor
    rw [← one_div_pow]
    ring
  have hl := lower_product S w (fun p hp => ⟨(hprime p hp).two_le, hle p hp⟩)
  rw [hprod] at hl
  have hb := hl.trans (mul_le_mul_of_nonneg_left (ShortTruncate.mertens hw hprime hle) hpos.le)
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  linarith only [hb]

end BPSW.SlotEuler
end

/- Adapted from BPSW.SlotPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotSum BPSW.MassBox BPSW.MassData BPSW.SlotCenter

namespace BPSW.SlotPrice

set_option maxHeartbeats 850000 in
noncomputable def C (w : ℕ) := 1 / MassClass.V w

set_option maxHeartbeats 850000 in
theorem decay {A : ℝ} (ha : 0 ≤ A) : ∀ᶠ w : ℕ in atTop, A * (C w/w) ≤ 1/64 := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hs : Tendsto (fun w : ℝ => A * (4 * (1/w + 48 * (Real.log w/w)))) atTop (nhds 0) := by
    have hh := ((tendsto_inv_atTop_zero.add (ht.const_mul 48)).const_mul 4).const_mul A
    simpa only [one_div,mul_zero,add_zero,id_eq] using hh
  filter_upwards [eventually_ge_atTop 2,
    (hs.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with w hw hh
  have he : C w / w ≤ 4 * (1/(w:ℝ) + 48 * (Real.log w/w)) := by
    refine le_trans (div_le_div_of_nonneg_right (SlotEuler.upper hw).2 (Nat.cast_nonneg w)) ?_
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left he ha).trans (le_of_lt hh)

set_option maxHeartbeats 850000 in
theorem eventual {s R : ℕ} (p n : ℕ) (e : ℝ) (hs : 100 ≤ s) (hR : 0 < R) :
    ∃ W : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, W ≤ w →
      centerSum s m (square p R w n e (C w)) ≤ center s m/64 := by
  have hr := (SlotCenter.positive hs).2
  have ha : 0 ≤ 16 * SlotSquare.cost R n e * ratio s := by
    unfold SlotSquare.cost SlotLevel.cap
    positivity
  obtain ⟨W,hW⟩ := eventually_atTop.1 (decay ha)
  refine ⟨max W 2,?_⟩
  filter_upwards [SlotCenter.eventual hs] with m hh
  intro w hw
  obtain ⟨hw',hw⟩ := max_le_iff.mp hw
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  obtain ⟨hn,hl,hf⟩ := hh
  have hp := (SlotCenter.positive hs).1.trans_le hl
  have ht := SlotCount.sum p n e hn hw hR hc (mul_pos hr hp).le
    (fun i => F s m i - center s m) hf
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hW w hw') hp.le]

end BPSW.SlotPrice
end

/- Adapted from BPSW.MarkMissing in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkMissing

open BPSW.MarkSplit BPSW.MarkModel BPSW.MarkAvoid BPSW.PrimeMask BPSW.MassClass
open BPSW.SlotPrice BPSW.MassConvolution BPSW.ShiftTriangle

variable {S : Finset ℕ} {u v w z B : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem point (hw : 1 < w) (hz : z < u) (hh : Real.log u ≤ h) :
    (if miss S u v then |delta w (C w) u| else 0) ≤
      h * (if Disjoint (mask 1 z) (bad S v u) then 1 else 0) +
      C w * (if Disjoint (mask 1 w) (bad S v u) then 1 else 0) := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp : 0 ≤ h := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ u by omega))).trans hh
  by_cases hm : miss S u v
  · rw [if_pos hm,delta,Pi.sub_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (SlotDivisors.nonneg _ _),P]
      split
      · next hq => rw [if_pos (MarkAvoid.prime hm hq.1 hz),mul_one]; exact hh
      split <;> simp [hp]
    · rw [U]
      split
      · next hq => rw [if_pos (MarkAvoid.rough hm hq),mul_one,abs_of_nonneg hc]
      rw [abs_zero]
      split <;> simp [hc]
  rw [if_neg hm]
  split_ifs <;> positivity

set_option maxHeartbeats 850000 in
theorem bound (hw : 1 < w) (hz : w ≤ z) (hb : z ≤ B) (hh : Real.log B ≤ h)
    (hs : S ⊆ mask 1 w) (hp : ∀ p ∈ S, 5 ≤ p) (hv : ∀ p ∈ S, ¬p ∣ v) :
    (∑ u ∈ Finset.Ioc z B, if miss S u v then |delta w (C w) u| else 0) ≤
      2 * B * (h * V z + 1) * E S + h * (z:ℝ)^880 + C w * (w:ℝ)^880 := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hh' : 0 ≤ h := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))).trans hh
  have hs' : S ⊆ mask 1 z := by
    intro p h
    obtain ⟨h1,h2,h3⟩ := PrimeMask.mem.mp (hs h)
    exact PrimeMask.mem.mpr ⟨h1,h2.trans hz,h3⟩
  have hu (u : ℕ) (hu : u ∈ Finset.Ioc z B) :=
    point (S := S) (v := v) hw (Finset.mem_Ioc.mp hu).1
      ((Real.log_le_log (by exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1)
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2)).trans hh)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h1 := MarkSieve.bound hb (by omega : 1 ≤ z) hs' hp hv
  have h2 := MarkSieve.bound hb (by omega : 1 ≤ w) hs hp hv
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hh') (mul_le_mul_of_nonneg_left h2 hc)).trans ?_
  have h3 : C w * V w = 1 := div_mul_cancel₀ _ (SlotEuler.upper hw).1.ne'
  have h4 := (SlotEuler.upper (hw.trans_le hz)).1
  have h5 := MarkModel.E_nonneg hp
  have h6 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) z) hh') (mul_nonneg h4.le h5)
  have h7 := mul_nonneg (Nat.cast_nonneg (α := ℝ) z) h5
  linarith only [congrArg (fun x : ℝ => x * (((B:ℝ)-z) * E S)) h3,h6,h7]

end BPSW.MarkMissing
end

/- Adapted from BPSW.MarkCostOne in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkCostOne

open BPSW.SlotPrice BPSW.MassConvolution BPSW.ShiftTriangle BPSW.MarkAvoid

variable {u v w B z p : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem delta (hw : 1 < w) (hu : 1 ≤ u) (hh : Real.log u ≤ h) :
    |ShiftTriangle.delta w (C w) u| ≤ h + C w := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp := (Real.log_nonneg (by exact_mod_cast hu : (1:ℝ) ≤ u)).trans hh
  rw [ShiftTriangle.delta,Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (SlotDivisors.nonneg _ _),P]
    split <;> assumption
  · rw [U]
    split
    · exact (abs_of_nonneg hc).le
    · rw [abs_zero]; exact hc

set_option maxHeartbeats 850000 in
theorem square (hw : 1 < w) (hz : z ≤ B) (hh : Real.log B ≤ h)
    (hp : p.Prime) (hv : ¬p ∣ v) (hb : p^2 ≤ B) :
    (∑ u ∈ Finset.Ioc z B, if u*v ≡ 1 [MOD p^2] then |ShiftTriangle.delta w (C w) u| else 0) ≤
      (h+C w) * (2*(B:ℝ)/(p:ℝ)^2) := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ hp.pos) hb
  have hh' := (Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)).trans hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (MarkSquare.bound hp hv hz hb)
    (add_nonneg hh' hc))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have h' : 1 ≤ u := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1
  split
  · rw [mul_one]
    exact delta hw h' ((Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2)).trans hh)
  · rw [mul_zero]

end BPSW.MarkCostOne
end

/- Adapted from BPSW.MarkPoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MarkPoint

def marks (P : Finset ℕ) (z : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ z)

def ω (P : Finset ℕ) (z : ℕ) : ℕ :=
  (marks P z).card

noncomputable def localZ (P : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ p ∈ marks P z, 1 / (1 + (ω P (z / p) : ℝ))

private theorem erase_subset {P : Finset ℕ} {p z : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ marks P z) :
    (marks P z).erase p ⊆ marks P (z / p) := by
  obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
  intro q hq
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  rw [← Nat.div_mul_cancel hd] at hqd
  refine Finset.mem_filter.mpr ⟨hqP, ((hP q hqP).dvd_mul.mp hqd).resolve_right ?_⟩
  intro hqp
  exact hne ((Nat.dvd_prime (hP p hpP)).mp hqp |>.resolve_left (hP q hqP).ne_one)

private theorem div_eq_erase {P : Finset ℕ} {p z : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ marks P z) (hsq : ¬ p ^ 2 ∣ z) :
    marks P (z / p) = (marks P z).erase p := by
  refine Finset.Subset.antisymm ?_ (erase_subset hP hp)
  have hd := (Finset.mem_filter.mp hp).2
  intro q hq
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
    ⟨hqP, hqd.trans (Nat.div_dvd_of_dvd hd)⟩⟩
  intro he
  subst q
  apply hsq
  simpa only [pow_two, Nat.div_mul_cancel hd] using
    (mul_dvd_mul hqd (dvd_refl p) : p * p ∣ (z / p) * p)

theorem bound {P : Finset ℕ} {z : ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ localZ P z ∧ localZ P z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun p _ => by positivity
  by_cases hn : (marks P z).Nonempty
  · have hc : 0 < ((marks P z).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hn
    calc
      localZ P z ≤ ∑ _p ∈ marks P z, 1 / ((marks P z).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hcard := Finset.card_le_card (erase_subset hP hp)
        rw [Finset.card_erase_of_mem hp] at hcard
        apply one_div_le_one_div_of_le hc
        have hNat : (marks P z).card ≤ 1 + ω P (z / p) := by
          change (marks P z).card ≤ 1 + (marks P (z / p)).card
          omega
        exact_mod_cast hNat
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    unfold localZ
    rw [he, Finset.sum_empty]
    exact zero_le_one

theorem eq_one {P : Finset ℕ} {z : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hn : (marks P z).Nonempty) (hsq : ∀ p ∈ P, ¬ p ^ 2 ∣ z) :
    localZ P z = 1 := by
  have hc : 0 < ((marks P z).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hn
  calc
    localZ P z = ∑ _p ∈ marks P z, 1 / ((marks P z).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hNat : 1 + ω P (z / p) = (marks P z).card := by
        unfold ω
        rw [div_eq_erase hP hp (hsq p (Finset.mem_filter.mp hp).1), Finset.card_erase_of_mem hp]
        have := Finset.card_pos.mpr hn
        omega
      have he : 1 + (ω P (z / p) : ℝ) = ((marks P z).card : ℝ) := by
        exact_mod_cast hNat
      rw [he]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']

end BPSW.MarkPoint
end

/- Adapted from BPSW.MarkLoss in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkLoss

open BPSW.MarkPoint BPSW.MarkAvoid

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {u v z : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def Z (I : Finset ℕ) (P : ℕ → Finset ℕ) (z : ℕ) :=
  ∏ i ∈ I, localZ (P i) z

set_option maxHeartbeats 850000 in
theorem factor (hp : ∀ i ∈ I, Primes (P i)) : 0 ≤ Z I P z ∧ Z I P z ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i hi => (MarkPoint.bound (hp i hi)).1),
    Finset.prod_le_one₀ (fun i hi => (MarkPoint.bound (hp i hi)).1)
      (fun i hi => (MarkPoint.bound (hp i hi)).2)⟩

set_option maxHeartbeats 850000 in
theorem loss (hp : ∀ i ∈ I, Primes (P i)) (hs : ∀ i ∈ I, P i ⊆ S)
    (huv : 1 ≤ u*v) :
    1 - Z I P (u*v-1) ≤ (∑ i ∈ I, if miss (P i) u v then (1:ℝ) else 0) +
      (∑ p ∈ S, if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0) := by
  let L (i : ℕ) := if miss (P i) u v then (1:ℝ) else 0
  let R (p : ℕ) := if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0
  have hl (i : ℕ) : 0 ≤ L i := by unfold L; split <;> norm_num
  have hr (p : ℕ) : 0 ≤ R p := by unfold R; split <;> norm_num
  have h0 := Finset.sum_nonneg (s := I) fun i _ => hl i
  have h1 := Finset.sum_nonneg (s := S) fun p _ => hr p
  have h2 := sub_le_self (1:ℝ) (factor (z := u*v-1) hp).1
  by_cases hm : ∃ i ∈ I, miss (P i) u v
  · obtain ⟨i,hi,he⟩ := hm
    have hh := Finset.single_le_sum (f := L) (fun i _ => hl i) hi
    rw [show L i = 1 from if_pos he] at hh
    exact h2.trans (hh.trans (le_add_of_nonneg_right h1))

  by_cases hd : ∃ p ∈ S, u*v ≡ 1 [MOD p^2]
  · obtain ⟨p,hp',he⟩ := hd
    have hh := Finset.single_le_sum (f := R) (fun i _ => hr i) hp'
    rw [show R p = 1 from if_pos he] at hh
    exact h2.trans (hh.trans (le_add_of_nonneg_left h0))
  have hz : Z I P (u*v-1) = 1 := by
    refine Finset.prod_eq_one fun i hi => MarkPoint.eq_one (hp i hi) ?_ ?_
    · by_contra hn
      refine hm ⟨i,hi,fun p h he => hn ⟨p,?_⟩⟩
      exact Finset.mem_filter.mpr ⟨h,(Nat.modEq_iff_dvd' huv).mp he.symm⟩
    · exact fun p h he => hd ⟨p,hs i hi h,((Nat.modEq_iff_dvd' huv).mpr he).symm⟩
  rw [hz,sub_self]
  exact add_nonneg h0 h1

end BPSW.MarkLoss
end

/- Adapted from BPSW.TagChoice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagChoice

set_option maxHeartbeats 850000 in
abbrev Tags (I : Finset ℕ) (P : ℕ → Finset ℕ) := (i : ↥I) → ↥(P i.val)
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {z : ℕ}

set_option maxHeartbeats 850000 in
def product (f : Tags I P) := ∏ i : ↥I, (f i).val

set_option maxHeartbeats 850000 in
def extend (f : Tags I P) (i : ℕ) := if h : i ∈ I then (f ⟨i,h⟩).val else 1

set_option maxHeartbeats 850000 in
theorem extend_mem (f : Tags I P) (i : ℕ) (hi : i ∈ I) : extend f i ∈ P i := by
  rw [extend,dif_pos hi]
  exact (f ⟨i,hi⟩).property

set_option maxHeartbeats 850000 in
theorem extend_prod (f : Tags I P) : (∏ i ∈ I, extend f i) = product f := by
  rw [← Finset.prod_attach,product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [extend,dif_pos i.property]

set_option maxHeartbeats 850000 in
theorem positive (hp : ∀ i ∈ I, Primes (P i)) (f : Tags I P) : 0 < product f :=
  Finset.prod_pos fun i _ => (hp i i.property _ (f i).property).pos

set_option maxHeartbeats 850000 in
private theorem eq_idx (hd : Set.PairwiseDisjoint (I : Set ℕ) P) (f g : Tags I P)
    {i j : ↥I} (he : (f i).val = (g j).val) : i = j := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (hd i.property j.property hn)
    (f i).property (he.symm ▸ (g j).property)

set_option maxHeartbeats 850000 in
theorem dvd_iff (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) : product f ∣ z ↔ ∀ i, (f i).val ∣ z := by
  constructor
  · intro h i
    exact (Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ i)).trans h
  intro h
  apply Int.natCast_dvd_natCast.mp
  rw [product,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hn
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp _ i.property _ (f i).property)
      (hp _ j.property _ (f j).property)).mpr fun he => hn (eq_idx hd f f he))
  · exact fun i _ => Int.natCast_dvd_natCast.mpr (h i)

set_option maxHeartbeats 850000 in
theorem injective (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P) :
    Function.Injective (product (I := I) (P := P)) := by
  intro f g h
  funext i
  have ht := hp _ i.property _ (f i).property
  have hdiv := (dvd_iff hp hd f).mp (dvd_of_eq h) i
  obtain ⟨j,_,hj⟩ := (ht.prime.dvd_finsetProd_iff (fun j => (g j).val)).mp hdiv
  have he := ((Nat.dvd_prime (hp _ j.property _ (g j).property)).mp hj).resolve_left ht.ne_one
  obtain rfl := eq_idx hd f g he
  exact Subtype.ext he

end BPSW.TagChoice
end

/- Adapted from BPSW.MinorArray in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TagChoice

namespace BPSW.MinorArray

set_option maxHeartbeats 850000 in
abbrev Arr (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Fin m → Tags I P

set_option maxHeartbeats 850000 in
abbrev Pick (I : Finset ℕ) (m : ℕ) := ↥I → Fin m

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
def total (A : Arr I P m) := ∏ j, product (A j)

set_option maxHeartbeats 850000 in
def Unique (A : Arr I P m) := ∀ i : ↥I, Function.Injective (fun j => A j i)

set_option maxHeartbeats 850000 in
def fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) : Arr I P (m+1) :=
  fun j i => Fin.insertNth (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i) j

set_option maxHeartbeats 850000 in
@[simp] theorem fill_apply_same (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P)
    (i : ↥I) : fill q X f (q i) i = f i :=
  Fin.insertNth_apply_same (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i)

set_option maxHeartbeats 850000 in
@[simp] theorem fill_apply_succAbove (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P)
    (i : ↥I) (j : Fin m) : fill q X f ((q i).succAbove j) i = X j i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i) j

set_option maxHeartbeats 850000 in
theorem total_fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    total (fill q X f) = total X * product f := by
  unfold total TagChoice.product
  calc
    _ = ∏ i : ↥I, ∏ j : Fin (m+1), (fill q X f j i).val := Finset.prod_comm
    _ = ∏ i : ↥I, (f i).val * ∏ j : Fin m, (X j i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_succAbove _ (q i)]
      simp only [fill_apply_same, fill_apply_succAbove]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_comm]
      exact mul_comm _ _

set_option maxHeartbeats 850000 in
theorem unique_fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    Unique (fill q X f) ↔ Unique X ∧ ∀ i j, X j i ≠ f i := by
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · intro i j k he
      apply Fin.succAbove_right_injective (p := q i)
      apply hn i
      simpa only [fill_apply_succAbove] using he
    · intro i j he
      apply Fin.succAbove_ne (q i) j
      apply hn i
      simpa only [fill_apply_succAbove, fill_apply_same] using he
  · rintro ⟨hx, hf⟩ i j k he
    rcases (q i).eq_self_or_eq_succAbove j with rfl | ⟨r, rfl⟩ <;>
      rcases (q i).eq_self_or_eq_succAbove k with rfl | ⟨s, rfl⟩
    · rfl
    · exact (hf i s (by simpa only [fill_apply_same, fill_apply_succAbove] using he.symm)).elim
    · exact (hf i r (by simpa only [fill_apply_succAbove, fill_apply_same] using he)).elim
    · exact congrArg (q i).succAbove (hx i (by simpa only [fill_apply_succAbove] using he))

set_option maxHeartbeats 850000 in
theorem fill_bijective (q : Pick I (m+1)) :
    Function.Bijective (fun z : Arr I P m × Tags I P => fill q z.1 z.2) := by
  constructor
  · intro a b he
    refine Prod.ext ?_ ?_
    · funext j i
      have hh := congrFun (congrFun he ((q i).succAbove j)) i
      simpa only [fill_apply_succAbove] using hh
    · funext i
      have hh := congrFun (congrFun he (q i)) i
      simpa only [fill_apply_same] using hh
  · intro A
    refine ⟨(fun j i => A ((q i).succAbove j) i, fun i => A (q i) i), ?_⟩
    funext j i
    rcases (q i).eq_self_or_eq_succAbove j with rfl | ⟨r, rfl⟩
    · exact fill_apply_same _ _ _ _
    · exact fill_apply_succAbove _ _ _ _ _

end BPSW.MinorArray
end

/- Adapted from BPSW.StairScale in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.StairScale

set_option maxHeartbeats 650000 in
private theorem square_le (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlin : 2*n+1 ≤ 4*n := by omega
    have hmul : 4*n ≤ n*n := Nat.mul_le_mul_right _ hn
    calc
      _ ≤ n^2*2 := by nlinarith only [hlin.trans hmul]
      _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ 2 n).symm

set_option maxHeartbeats 650000 in
theorem bounds {b k d : ℕ} (hd : 8 ≤ d) (_hk : 1 ≤ k) (hbk : b ≤ 2*d*k)
    (hb : 2^(16*d) ≤ b) :
    let q := 2*Nat.log 2 b+2
    let Q := 2^q
    q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k := by
  let l := Nat.log 2 b
  let q := 2*l+2
  let Q : ℕ := 2^q
  change q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k
  have hb0 : 0 < b := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hb
  have hL : 16*d ≤ l := Nat.le_log_of_pow_le (by decide) hb
  have hpow : (2:ℕ)^l ≤ b := Nat.pow_log_le_self 2 hb0.ne'
  have hb' : b < (2:ℕ)^(l+1) := Nat.lt_pow_succ_log_self (by decide) b
  have hlin : 2*d*(4*l+4) ≤ (2:ℕ)^l := calc
    _ = (8*d)*(l+1) := by ring
    _ ≤ (8*d)*(2*l) := Nat.mul_le_mul_left _ (by omega)
    _ = (16*d)*l := by ring
    _ ≤ l*l := Nat.mul_le_mul_right _ hL
    _ = l^2 := by rw [pow_two]
    _ ≤ _ := square_le l (by omega)
  have hkBig : 4*l+4 ≤ k :=
    Nat.le_of_mul_le_mul_left (hlin.trans (hpow.trans hbk)) (by omega)
  have hq2 : q*2 ≤ k := by unfold q; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · calc
      _ ≤ ((2:ℕ)^(l+1))^2 := Nat.pow_le_pow_left hb'.le _
      _ = Q := by
        change ((2:ℕ)^(l+1))^2 = (2:ℕ)^(2*l+2)
        rw [← pow_mul, show (l+1)*2 = 2*l+2 by omega]
  · calc
      _ = 4*((2:ℕ)^l)^2 := by
        change (2:ℕ)^(2*l+2) = 4*((2:ℕ)^l)^2
        rw [← pow_mul, show 2*l+2 = 2+l*2 by omega, pow_add, show (2:ℕ)^2 = 4 by decide]
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hpow _)
  · change ((2:ℕ)^q)^2 ≤ 2^k
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hq2

set_option maxHeartbeats 650000 in
theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop, ∀ {k : ℕ}, 1 ≤ k → b ≤ 2*d*k →
      let q := 2*Nat.log 2 b+2
      let Q := 2^q
      q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(16*d))] with b hb
  intro k hk hbk
  exact bounds hd hk hbk hb

end BPSW.StairScale
end

/- Adapted from BPSW.BandGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.BandGrid

set_option maxHeartbeats 850000 in
def g (K b : ℕ) := Nat.log 2 b / (100*(K+3))
set_option maxHeartbeats 850000 in
def a (K b i : ℕ) := Nat.log 2 b / 10 + (2*i+1)*g K b
set_option maxHeartbeats 850000 in
def lo (K b i : ℕ) := 2 ^ a K b i
set_option maxHeartbeats 850000 in
def hi (K b i : ℕ) := 2 ^ (a K b i + g K b)

variable {K b i j : ℕ}

set_option maxHeartbeats 850000 in
theorem limits (hb : 0 < b) (hg : 1 ≤ g K b) (hi' : i ≤ K+2) :
    b < (lo K b i)^10 ∧ (hi K b i)^8 ≤ b ∧ lo K b i < hi K b i := by
  let l := Nat.log 2 b
  have hh : 50*((2*i+2)*g K b) ≤ l := by
    calc
      _ = g K b * (100*(i+1)) := by ring
      _ ≤ g K b * (100*(K+3)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ l := Nat.div_mul_le_self _ _
  have h0 : 1 ≤ (2*i+1)*g K b := Nat.mul_pos (by omega) hg
  have h1 : l+1 ≤ a K b i*10 := by unfold a; omega
  have h2 : (a K b i + g K b)*8 ≤ l := by
    rw [show 2*i+2 = 2*i+1+1 by omega,add_mul,one_mul] at hh
    unfold a
    omega
  unfold lo hi
  rw [← pow_mul,← pow_mul]
  exact ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).trans_le
    (Nat.pow_le_pow_right (by decide) h1),
    (Nat.pow_le_pow_right (by decide : 0 < 2) h2).trans (Nat.pow_log_le_self _ hb.ne'),
    Nat.pow_lt_pow_right (by decide) (by omega)⟩

set_option maxHeartbeats 850000 in
theorem step (K b i : ℕ) : hi K b i = 2^g K b * lo K b i := by
  rw [hi,lo,add_comm,pow_add]

set_option maxHeartbeats 850000 in
theorem gap (hij : i < j) : 2^g K b * hi K b i ≤ lo K b j := by
  have he := Nat.mul_le_mul_right (g K b) (show 2*i+1+2 ≤ 2*j+1 by omega)
  rw [add_mul,two_mul (g K b)] at he
  rw [hi,lo,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

set_option maxHeartbeats 850000 in
theorem grows (K t : ℕ) : ∀ᶠ b : ℕ in atTop, t ≤ g K b := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(t*(100*(K+3))))] with b hb
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 100*(K+3))).mpr (Nat.le_log_of_pow_le (by decide) hb)

end BPSW.BandGrid
end

/- Adapted from BPSW.BandSize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.BandSize

open BPSW.BandGrid
variable {K b i j C : ℕ}

set_option maxHeartbeats 850000 in
private theorem square (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.mul_le_mul_right n hn
    rw [pow_succ 2 n]
    nlinarith only [ih,h,hn]

set_option maxHeartbeats 850000 in
theorem lower (hg : 10*C+4 ≤ g K b) (i : ℕ) :
    C * (Nat.log 2 b+1) ≤ lo K b i ∧ b^C ≤ 2^lo K b i := by
  have hh : g K b ≤ (2*i+1)*g K b := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 10*C ≤ a K b i := by unfold a; omega
  have hl : Nat.log 2 b+1 ≤ 10*a K b i := by unfold a; omega
  have he : C * (Nat.log 2 b+1) ≤ lo K b i := calc
    _ ≤ C * (10*a K b i) := Nat.mul_le_mul_left _ hl
    _ = (10*C)*a K b i := by ring
    _ ≤ (a K b i)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hc
    _ ≤ _ := square _ (by unfold a; omega)
  refine ⟨he, (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le C).trans ?_⟩
  rw [← pow_mul,mul_comm (Nat.log 2 b+1)]
  exact Nat.pow_le_pow_right (by decide) he

set_option maxHeartbeats 850000 in
theorem upper (hb : 0 < b) (hg : K+3 ≤ g K b) (hi' : i ≤ K+2) :
    (3+K*hi K b i)^4 ≤ b := by
  have hh := (limits hb (by omega : 1 ≤ g K b) hi').2.1
  have h0 : K+3 ≤ hi K b i := hg.trans ((Nat.le_add_left _ (a K b i)).trans Nat.lt_two_pow_self.le)
  have he : 3 + K*hi K b i ≤ (hi K b i)^2 := by
    have hu := Nat.mul_le_mul_right (hi K b i) h0
    rw [pow_two]
    rw [add_mul] at hu
    omega
  refine (Nat.pow_le_pow_left he 4).trans ?_
  rw [← pow_mul]
  exact hh

set_option maxHeartbeats 850000 in
theorem separated (hg : 1 ≤ g K b) (hij : i < j) : hi K b i < lo K b j := by
  have h : 0 < hi K b i := Nat.pow_pos (by decide)
  have he : 1 < (2:ℕ)^g K b := Nat.one_lt_two_pow (by omega)
  exact lt_of_lt_of_le (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right he h)
    (gap hij)

end BPSW.BandSize
end

/- Adapted from BPSW.MarkEuler in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators
open BPSW.PrimeMask BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkEuler

set_option maxHeartbeats 650000 in
def band (x y : ℕ) : Finset ℕ :=
  (Finset.Ioc x y).filter Nat.Prime

set_option maxHeartbeats 650000 in
theorem E_le {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    MarkModel.E S ≤ model S inv := by
  unfold MarkModel.E model inv
  apply Finset.prod_le_prod₀
  · intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  · intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

set_option maxHeartbeats 650000 in
theorem factor {x y : ℕ} (hxy : x ≤ y) :
    MassClass.V y = MassClass.V x * model (band x y) inv := by
  have hsub : mask 1 x ⊆ mask 1 y := by
    intro p hp
    obtain ⟨hpp, hpx, hp1⟩ := PrimeMask.mem.mp hp
    exact PrimeMask.mem.mpr ⟨hpp, hpx.trans hxy, hp1⟩
  have hband : (mask 1 y) \ (mask 1 x) = band x y := by
    ext p
    rw [Finset.mem_sdiff, band, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hy, hx⟩
      obtain ⟨hp, hpy, hp1⟩ := PrimeMask.mem.mp hy
      exact ⟨⟨lt_of_not_ge (fun h => hx (PrimeMask.mem.mpr ⟨hp, h, hp1⟩)), hpy⟩, hp⟩
    · rintro ⟨⟨hpx, hpy⟩, hp⟩
      exact ⟨PrimeMask.mem.mpr ⟨hp, hpy, hp.not_dvd_one⟩,
        fun hh => (not_le_of_gt hpx) (PrimeMask.mem.mp hh).2.1⟩
  have hsplit : mask 1 x ∪ band x y = mask 1 y := by
    rw [← hband, Finset.union_comm, Finset.sdiff_union_of_subset hsub]
  have hdis : Disjoint (mask 1 x) (band x y) := by
    rw [← hband]
    exact Finset.disjoint_sdiff
  unfold MassClass.V model
  rw [← Finset.prod_union hdis, hsplit]

set_option maxHeartbeats 650000 in
theorem ratio {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    model (band x y) inv = MassClass.V y / MassClass.V x := by
  have hVx := (SlotEuler.upper (show 1 < x by omega)).1
  apply (eq_div_iff hVx.ne').mpr
  rw [mul_comm, ← factor hxy]

set_option maxHeartbeats 650000 in
private theorem V_log {x : ℕ} (hx : 2 ≤ x) :
    MassClass.V x * Real.log (x : ℝ) ≤ 1 := by
  have hVx := (SlotEuler.upper (show 1 < x by omega)).1
  have hlog : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by linarith)
  have hmask : MassClass.V x * Real.log ((x : ℝ) + 1) ≤ 1 := by
    simpa only [Nat.totient_one, Nat.cast_one, mul_one, MassClass.V] using
      (PrimeMask.bound (m := 1) (show 1 ≤ x by omega) (by decide : 0 < (1:ℕ)))
  exact (mul_le_mul_of_nonneg_left hlog hVx.le).trans hmask

set_option maxHeartbeats 650000 in
theorem ratio_bounds {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log (x : ℝ) / (4 * (1 + 48 * Real.log (y : ℝ))) ≤ MassClass.V y / MassClass.V x ∧
      MassClass.V y / MassClass.V x ≤ 4 * (1 + 48 * Real.log (x : ℝ)) / Real.log (y : ℝ) := by
  have hy : 2 ≤ y := hx.trans hxy
  obtain ⟨hVx, hCx⟩ := SlotEuler.upper (show 1 < x by omega)
  obtain ⟨hVy, hCy⟩ := SlotEuler.upper (show 1 < y by omega)
  have hlx : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hly : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hCy_pos : 0 < 4 * (1 + 48 * Real.log (y : ℝ)) := by positivity
  have hleft : 1 / (4 * (1 + 48 * Real.log (y : ℝ))) ≤ MassClass.V y := by
    apply (div_le_iff₀ hCy_pos).mpr
    simpa only [mul_comm] using (div_le_iff₀ hVy).mp hCy
  have hright : Real.log (x : ℝ) ≤ 1 / MassClass.V x := by
    apply (le_div_iff₀ hVx).mpr
    simpa only [mul_comm] using V_log hx
  have hVy' : MassClass.V y ≤ 1 / Real.log (y : ℝ) := (le_div_iff₀ hly).mpr (V_log hy)
  constructor
  · calc
      _ = (1 / (4 * (1 + 48 * Real.log (y : ℝ)))) * Real.log (x : ℝ) := by ring
      _ ≤ MassClass.V y * (1 / MassClass.V x) := mul_le_mul hleft hright hlx.le hVy.le
      _ = _ := by ring
  · calc
      _ = MassClass.V y * (1 / MassClass.V x) := by ring
      _ ≤ (1 / Real.log (y : ℝ)) * (4 * (1 + 48 * Real.log (x : ℝ))) :=
        mul_le_mul hVy' hCx (by positivity) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem bound {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    MarkModel.E (band x y) ≤ MassClass.V y / MassClass.V x ∧
      MarkModel.E (band x y) ≤ 4 * (1 + 48 * Real.log (x : ℝ)) / Real.log (y : ℝ) := by
  have he := E_le (S := band x y) (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
  rw [ratio hx hxy] at he
  exact ⟨he, he.trans (ratio_bounds hx hxy).2⟩

end BPSW.MarkEuler
end

