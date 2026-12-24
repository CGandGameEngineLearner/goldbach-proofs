import Conjectures.TriangleLogSaving.Ks02.Linear
import Conjectures.TriangleLogSaving.Ks02.Cramer
import Conjectures.TriangleLogSaving.Ks02.Mid

namespace KSD
open Finset KAO

lemma mass (s : ℕ → ℝ) (A : Finset ℕ) (off : active s ⊆ A)
    (key : 85 ∈ A) (f : ℕ → ℤ) :
    ∑ i ∈ I, (f i : ℝ) * Y s i = ∑ i ∈ A, (f i : ℝ) * Y s i := by
  rw [sum_subset (show I ⊆ I ∪ A from subset_union_left)]
  · refine (sum_subset (show A ⊆ I ∪ A from subset_union_right) ?_).symm
    intro i _ hi
    have ne : i ≠ 85 := fun e => hi (e.symm ▸ key)
    by_cases h : i < 175
    · have hz : sc s (r i) = 0 := by
        by_contra he
        exact hi (off (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_range.mpr h⟩,he⟩))
      rw [Y,ite_eq_left h,hz,mul_zero]
    · rw [Y,ite_eq_right h,mul_zero]
  · intro i _ hi
    have hn : ¬ i < 175 := fun h => hi (mem_range.mpr (by omega))
    rw [Y,ite_eq_right hn,mul_zero]

lemma singleMass (s : ℕ → ℝ) (he : Y s 85 ≠ 0) :
    (active s).Nonempty := by
  by_contra hn
  have H := onBase s 171 (by decide)
  have ha : active s ⊆ {85} := by rw [not_nonempty_iff_eq_empty.mp hn]; exact empty_subset _
  rw [mass s {85} ha (mem_singleton_self _) (adj 171),sum_singleton,
    ite_eq_right (show 171 ∉ D by decide)] at H
  exact (mul_ne_zero (Int.cast_ne_zero.mpr (show adj 171 85 ≠ 0 by decide)) he) H

lemma noPad {t : ℝ} {p q : ℤ} {s : ℕ → ℝ} {x : ℕ}
    (ht : t ≠ 0) (e : (p : ℝ)*Y s x = -(q : ℝ)*t) (h : 175 ≤ x ∧ q ≠ 0) : False := by
  rw [Y,ite_eq_right (Nat.not_lt_of_ge h.1),mul_zero] at e
  exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.2)) ht e.symm

set_option maxHeartbeats 5000000 in
lemma solve (s : ℕ → ℝ) (hd : ¬ ∀ i ∈ D, s i = 0) (l : List ℕ)
    (el : active s = l.toFinset) (ok : valid l = true) :
    (active s).Nonempty ∧ ((∀ x ∈ Z0, sc s {x} ≠ 0) ∨
    (∀ x ∈ Z0, sc s {x} ≠ 0 ↔ x ∈ Z6) ∨ (∀ x ∈ Z0, sc s {x} ≠ 0 ↔ x ∈ Z9)) := by
  let a := l.getD 0 175
  let b := l.getD 1 176
  let c := l.getD 2 177
  let d := l.getD 3 178
  have H : a ∉ ({b,c,d,85} : Finset ℕ) ∧ b ∉ ({c,d,85} : Finset ℕ) ∧
    c ∉ ({d,85} : Finset ℕ) ∧ d ≠ 85 ∧ l.toFinset ⊆ {a,b,c,d} ∧ screen a b c d :=
    of_decide_eq_true ok
  obtain ⟨an,bn,cn,dn,sub,detn,tests⟩ := H
  have off : active s ⊆ {a,b,c,d,85} := by
    rw [el]
    exact sub.trans (insert_subset_insert a (insert_subset_insert b (insert_subset_insert c
      (singleton_subset_iff.mpr (mem_insert_self _ _)))))
  have sum (f : ℕ → ℤ) :
      ∑ i ∈ I, (f i : ℝ) * Y s i =
        (f a : ℝ)*Y s a + (f b : ℝ)*Y s b + (f c : ℝ)*Y s c + (f d : ℝ)*Y s d +
        (f 85 : ℝ)*Y s 85 := by
    rw [mass s _ off (by simp) f,sum_insert an,sum_insert bn,sum_insert cn,
      sum_insert (show d ∉ ({85} : Finset ℕ) from mt mem_singleton.mp dn),sum_singleton]
    simp only [add_assoc]
  have h1 := onCol s (fun z => z.1) 171 (by decide) (by decide) (by intros; rfl)
  have h2 := onCol s (fun z => z.2.1) 172 (by decide) (by decide) (by intros; rfl)
  have h3 := onCol s (fun z => z.2.2.1) 173 (by decide) (by decide) (by intros; rfl)
  have h4 := onCol s (fun z => z.2.2.2) 174 (by decide) (by decide) (by intros; rfl)
  rw [sum (fun i => (col i).1)] at h1
  rw [sum (fun i => (col i).2.1)] at h2
  rw [sum (fun i => (col i).2.2.1)] at h3
  rw [sum (fun i => (col i).2.2.2)] at h4
  obtain ⟨ha,hb,hc,hdd⟩ := cramer a b c d _ _ _ _ _ h1 h2 h3 h4
  have non : (minor a b c d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr detn
  have den : (denominator : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have ht : Y s 85 ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha hb hc hdd
    apply hd
    intro i hi
    have q := baseD s i hi
    rw [sum (adj i), (mul_eq_zero.mp ha).resolve_left non, (mul_eq_zero.mp hb).resolve_left non,
      (mul_eq_zero.mp hc).resolve_left non, (mul_eq_zero.mp hdd).resolve_left non,e] at q
    simp only [mul_zero,add_zero] at q
    exact (mul_eq_zero.mp q.symm).resolve_left den
  have eqv (x : ℕ) (hx : x ∈ Z0) : sc s {x} ≠ 0 ↔ delta a b c d x ≠ 0 := by
    have lo : Z0 ⊆ D := by decide
    have h := readOut s x (lo hx)
    rw [sum (read x)] at h
    have e : (minor a b c d : ℝ) * ((denominator : ℝ) * sc s {x}) =
        (delta a b c d x : ℝ) * Y s 85 := by
      rw [← h]
      unfold delta
      push_cast
      linear_combination (read x a : ℝ)*ha + (read x b : ℝ)*hb +
        (read x c : ℝ)*hc + (read x d : ℝ)*hdd
    simp only [ne_eq, ← Int.cast_eq_zero (α := ℝ) (n := delta a b c d x)]
    have he := congrArg (fun z : ℝ => z = 0) e
    simp only [mul_eq_zero,non,den,ht,false_or,or_false] at he
    rw [he]
  refine ⟨singleMass s ht,?_⟩
  rcases tests with u|u|u|u|u|u|u
  · exact (noPad ht hdd u).elim
  · exact (noPad ht hc u).elim
  · exact (noPad ht hb u).elim
  · exact (noPad ht ha u).elim
  · exact Or.inl fun x hx => (eqv x hx).mpr (u x hx)
  · exact Or.inr (Or.inl fun x hx => (eqv x hx).trans (u x hx))
  · exact Or.inr (Or.inr fun x hx => (eqv x hx).trans (u x hx))
end KSD
