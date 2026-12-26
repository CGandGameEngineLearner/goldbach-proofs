import Conjectures.TriangleLogSaving.Pa05.Meet.TreeCore

/- SPDX-License-Identifier: Apache-2.0
   A pair-specific certificate combines intact triangle or edge supports
   with internal edges obtained by eliminating a common coordinate. -/
namespace CollisionSpan
open Finset XFour
namespace PairForest

def tag (a : ℕ) := a % 1024
def fst (a : ℕ) := (a >>> 10) % 256
def snd (a : ℕ) := (a >>> 18) % 256
def gone (a : ℕ) := (a >>> 26) % 256
def face (a : ℕ) : Finset ℕ := if a < 1024 then S a else {fst a,snd a}

def valid (k l a : ℕ) : Prop :=
  if a < 1024 then a ∈ lit k ∨ a ∈ lit l
  else tag a ∈ core ∧ independentAt k l (tag a) ∧
    S (tag a) = {gone a,fst a,snd a} ∧
    gone a ≠ fst a ∧ gone a ≠ snd a ∧ fst a ≠ snd a

instance (k l a : ℕ) : Decidable (valid k l a) := by unfold valid; infer_instance

lemma original {k n : ℕ} {G : Submodule ℝ V} (c : criterion k)
    (sub : one k ≤ G) (hn : n ∈ lit k) : realizes G (S n) := by
  refine ⟨vector k n,sub (in_space c hn),?_⟩
  intro i
  by_cases hi : i.val ∈ S n
  · have nz := (c.2.2.2.1 n hn).2.1.2.1 _ hi
    simp only [vector,seed,hi,ite_true,ne_eq,Int.cast_eq_zero,nz,not_false_eq_true]
  · simp [vector,seed,hi]

lemma take_face {k l a : ℕ} (ck : criterion k) (cl : criterion l) (h : valid k l a) :
    realizes (one k ⊔ one l) (face a) := by
  unfold valid at h
  unfold face
  split at h
  · rename_i ha
    rw [ite_eq_left ha]
    rcases h with h|h
    · exact original ck le_sup_left h
    · exact original cl le_sup_right h
  · rename_i ha
    rw [ite_eq_right ha]
    obtain ⟨hn,ind,sh,zi,zj,ij⟩ := h
    exact Forest.edge_real ck cl hn ind sh zi zj ij

def passes (k l m : ℕ) (p : List (ℕ × ℕ)) : Prop :=
  k < 42 ∧ l < 42 ∧ p.length = m ∧ triangular face p ∧ ∀ a ∈ p, valid k l a.1

instance (k l m : ℕ) (p : List (ℕ × ℕ)) : Decidable (passes k l m p) := by
  unfold passes
  infer_instance

def covered (q : ℕ × ℕ × ℕ) := ∃ p, passes q.1 q.2.1 q.2.2 p

lemma sound (checks : ∀ k ∈ range 42, criterion k) (k l m : ℕ) (h : covered (k,l,m)) :
    m ≤ Module.finrank ℝ (one k ⊔ one l : Submodule ℝ V) := by
  obtain ⟨p,hk,hl,eq,piv,good⟩ := h
  have ck := checks k (mem_range.mpr hk)
  have cl := checks l (mem_range.mpr hl)
  have hh := tri_lower (one k ⊔ one l) face p piv
    (fun a ha => take_face ck cl (good a ha))
  change p.length = m at eq
  rwa [eq] at hh

end PairForest
end CollisionSpan
