import Conjectures.TriangleLogSaving.Ks01.Check
import Conjectures.TriangleLogSaving.Ks01.Expand
import Conjectures.TriangleLogSaving.Ks01.Incidence
import Conjectures.TriangleLogSaving.Ks01.Totals
import Conjectures.TriangleLogSaving.Ks01.Rank

namespace KSD
open Finset KAO

noncomputable def Y (s : ℕ → ℝ) (i : ℕ) := if i < 175 then sc s (r i) else 0

lemma mat (j : ℕ) (hj : j ∈ I) (x : ℕ) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0 := by
  rw [totalOK j hj]
  exact colOK j hj ⟨x,mem_range.mp hx⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma lastOK : ∀ j ∈ I, adj j 175 = if j = 175 then -denominator else 0 := by decide +kernel

lemma cut (s : ℕ → ℝ) (j : ℕ) (hj : j ∈ I) :
    ∑ i ∈ I, (adj j i : ℝ)*Y s i =
    (if j ∈ D then (denominator : ℝ)*s j else 0) -
      (adj j 175 : ℝ)*sc s (r 175) := by
  rw [← expand_sum adj ptsOK mat s j hj]
  unfold I
  rw [sum_range_succ (n := 175),sum_range_succ (n := 175),add_sub_cancel_right]
  have e : Y s 175 = 0 := by simp [Y]
  rw [e,mul_zero,add_zero]
  exact sum_congr rfl fun i hi => by rw [Y,ite_eq_left (mem_range.mp hi)]

lemma onBase (s : ℕ → ℝ) (j : ℕ) (hj : j < 175) :
    ∑ i ∈ I, (adj j i : ℝ)*Y s i = if j ∈ D then (denominator : ℝ)*s j else 0 := by
  have h : j ∈ I := mem_range.mpr (by omega)
  rw [cut s j h,lastOK j h,ite_eq_right (ne_of_lt hj),Int.cast_zero,zero_mul,sub_zero]

lemma baseD (s : ℕ → ℝ) (j : ℕ) (hj : j ∈ D) :
    ∑ i ∈ I, (adj j i : ℝ)*Y s i = (denominator : ℝ)*s j := by
  have h : j < 171 := mem_range.mp hj
  rw [onBase s j (by omega),ite_eq_left hj]

lemma onCol (s : ℕ → ℝ) (f : Quad → ℤ) (j : ℕ) (hj : 171 ≤ j) (hu : j < 175)
    (hf : ∀ a b c d : ℤ, f (a,b,c,d) =
      if j = 171 then a else if j = 172 then b else if j = 173 then c else d) :
    ∑ i ∈ I, (f (col i) : ℝ)*Y s i = 0 := by
  have en : j ∉ D := fun h => (Nat.not_lt_of_ge hj) (mem_range.mp h)
  have H := onBase s j hu
  rw [ite_eq_right en] at H
  refine Eq.trans (sum_congr rfl ?_) H
  intro i hi
  by_cases lt : i < 175
  · rw [col,ite_eq_left lt,vecOK i hi,hf]
    have : j = 171 ∨ j = 172 ∨ j = 173 ∨ j = 174 := by omega
    rcases this with e|e|e|e <;> subst j <;> rfl
  · rw [Y,ite_eq_right lt,mul_zero,mul_zero]

lemma singletonRead (s : ℕ → ℝ) (x : ℕ) (hx : x ∈ D) :
    sc s {x} = (∑ i ∈ D, s i) - 2*s x := by
  have e : ∀ i : ℕ, (if i ∈ ({x} : Finset ℕ) then -s i else s i) =
      s i - (if i = x then 2*s i else 0) := by
    intro i
    by_cases h : i = x <;> simp [h] <;> ring
  unfold sc
  simp_rw [e]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left hx]

lemma readOut (s : ℕ → ℝ) (x : ℕ) (hx : x ∈ D) :
    ∑ i ∈ I, (read x i : ℝ)*Y s i = (denominator : ℝ)*sc s {x} := by
  have e : ∀ i ∈ I, (read x i : ℝ)*Y s i =
      (adj 175 i : ℝ)*Y s i + 2*((adj 154 i : ℝ)*Y s i) - 2*((adj x i : ℝ)*Y s i) := by
    intro i hi
    by_cases lt : i < 175
    · rw [read,ite_eq_left lt,vecOK i hi]
      push_cast
      ring
    · simp only [Y,ite_eq_right lt,mul_zero,add_zero,sub_zero]
  have h : 175 ∈ I := by decide
  have m : 154 ∈ D := by decide
  rw [sum_congr rfl e,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,baseD s x hx,
    baseD s 154 m,cut s 175 h,lastOK 175 h,ite_eq_left rfl,ite_eq_right (show 175 ∉ D by decide),
    show r 175 = {154} by decide,singletonRead s _ m,singletonRead s _ hx,Int.cast_neg]
  ring
end KSD
