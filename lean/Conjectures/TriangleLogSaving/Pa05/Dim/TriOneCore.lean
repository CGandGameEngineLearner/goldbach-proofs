import Conjectures.TriangleLogSaving.Pa05.Dim.Tri
import Conjectures.TriangleLogSaving.Pa05.Dim.Response
import Conjectures.TriangleLogSaving.Pa05.Dim.BasisIds

/- SPDX-License-Identifier: Apache-2.0
   Each list has a fresh pivot at every step. In seven cases
   a preliminary elimination replaces one vector on a triple
   by a vector on a pair. -/
namespace CollisionSpan
open XFour Finset
namespace Single

def entry (k n i : ℕ) : ℤ := if i ∈ S n then valAt k n i else 0
def remVal (k n i : ℕ) : ℤ :=
  let a := optionA k
  let z := coord a 0
  entry k a z * entry k n i - entry k n z * entry k a i

def trimmed (k t n : ℕ) : Finset ℕ :=
  if n = t then (S n).erase (coord (optionA k) 0) else S n

def valid (k t n : ℕ) : Prop :=
  n ∈ lit k ∧ (n = t → optionA k ∈ lit k ∧ S (optionA k) ⊆ S n ∧
    ∀ i ∈ (S n).erase (coord (optionA k) 0), remVal k n i ≠ 0)

instance (k t n : ℕ) : Decidable (valid k t n) := by unfold valid; infer_instance

lemma direct {k n : ℕ} (c : criterion k) (hn : n ∈ lit k) :
    realizes (one k) (S n) := by
  refine ⟨vector k n,in_space c hn,?_⟩
  intro i
  by_cases hi : i.val ∈ S n
  · have nz := (c.2.2.2.1 n hn).2.1.2.1 i.val hi
    simp only [vector,seed,hi,ite_true,ne_eq,Int.cast_eq_zero,nz,not_false_eq_true]
  · simp [vector,seed,hi]

lemma cast_entry (k n : ℕ) (i : Fin 181) : vector k n i = (entry k n i.val : ℝ) := by
  by_cases hi : i.val ∈ S n <;> simp [vector,seed,entry,hi]

lemma eliminate {k t n : ℕ} (c : criterion k) (check : valid k t n) :
    realizes (one k) (trimmed k t n) := by
  unfold trimmed
  split
  · rename_i key
    obtain ⟨ha,sub,nz⟩ := check.2 key
    let a := optionA k
    let z := coord a 0
    let w : V := (entry k a z : ℝ) • vector k n - (entry k n z : ℝ) • vector k a
    have hw : w ∈ one k :=
      (one k).sub_mem ((one k).smul_mem _ (in_space c check.1))
        ((one k).smul_mem _ (in_space c ha))
    refine ⟨w,hw,?_⟩
    intro i
    have eq : w i = (remVal k n i.val : ℝ) := by
      simp only [w,a,z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cast_entry,remVal,
        Int.cast_sub,Int.cast_mul]
    rw [eq,ne_eq,Int.cast_eq_zero]
    refine ⟨?_,nz i.val⟩
    intro h
    apply mem_erase.mpr
    constructor
    · intro hz
      apply h
      unfold remVal
      dsimp only
      rw [hz, mul_comm, sub_self]
    · by_contra hn
      have ho : i.val ∉ S (optionA k) := fun hx => hn (sub hx)
      exact h (by simp [remVal,entry,hn,ho])
  · exact direct c check.1

def passes (k t : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  (basisIds k).card = l.length ∧ triangular (trimmed k t) l ∧
    ∀ a ∈ l, valid k t a.1

instance (k t : ℕ) (l : List (ℕ × ℕ)) : Decidable (passes k t l) := by
  unfold passes
  infer_instance

def covered (k : ℕ) : Prop := ∃ t l, passes k t l

lemma sound (k : ℕ) (c : criterion k) (h : covered k) :
    (basisIds k).card ≤ Module.finrank ℝ (one k) := by
  obtain ⟨t,l,eq,pivot,ok⟩ := h
  rw [eq]
  exact tri_lower _ _ _ pivot (fun a ha => eliminate c (ok a ha))

end Single
end CollisionSpan
