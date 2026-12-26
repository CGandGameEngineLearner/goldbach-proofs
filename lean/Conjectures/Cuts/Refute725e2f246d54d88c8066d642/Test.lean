import Conjectures.TriangleLogSaving.Oi02.Ledger

/- SPDX-License-Identifier: Apache-2.0
The three-point collision argument is adapted from EchoRank in the OE04
refutation. Here the erasure is a known index, and each of eight triples
requires a separate new index. -/
namespace EightTests
open Finset

def lin (D U : Finset ℕ) (w : ℕ → ℝ) := ∑ i ∈ D, if i ∈ U then -w i else w i

def good (D : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def splitAt (U : Finset ℕ) (x y z : ℕ) := (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)

private def triple (x y z : ℕ) (p q : ℝ) (i : ℕ) : ℝ :=
  if i = x then p else if i = y then q else if i = z then 1 else 0

section

variable {D : Finset ℕ} {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
  (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)

include hx hy hz hxy hxz hyz

private theorem good_triple {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    good D (triple x y z p q) := by
  constructor
  · intro i _
    unfold triple
    split_ifs <;> linarith
  have hsub : ({x, y, z} : Finset ℕ) ⊆ D.filter (fun i => 0 < triple x y z p q i) := by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    refine ⟨mem_filter.mpr ⟨hx, ?_⟩, mem_filter.mpr ⟨hy, ?_⟩, mem_filter.mpr ⟨hz, ?_⟩⟩
    · simpa [triple] using hp
    · simpa [triple, hxy.symm] using hq
    · simp [triple, hxz.symm, hyz.symm]
  simpa [hxy, hxz, hyz] using card_le_card hsub

private theorem lin_triple (U : Finset ℕ) (p q : ℝ) :
    lin D U (triple x y z p q) =
      (if x ∈ U then -p else p) + (if y ∈ U then -q else q) + (if z ∈ U then -1 else 1) := by
  unfold lin
  have hsub : ({x, y, z} : Finset ℕ) ⊆ D := by simp [insert_subset_iff, hx, hy, hz]
  rw [← sum_subset hsub (by
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [triple, hi.1, hi.2.1, hi.2.2])]
  simp [triple, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, add_assoc]

end


open Orchard (D I r keep lost B rowCode cells actual mem_cells pool allowed E)

def N := range 176
def G := insert 175 lost
def robust (h : ℕ → Finset ℕ) :=
  ∀ e ∈ N, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ i ∈ N.erase e, (lin D (h i) w)^2 = (lin D (h i) v)^2) → ∀ x ∈ D, w x = v x

def test (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ([(164,99,121,13), (17,6,130,152), (126,0,71,124), (158,112,139,18),
    (169,81,124,5), (46,1,92,127), (86,31,62,71), (91,26,107,131)] :
    List (ℕ × ℕ × ℕ × ℕ)).getD k (0,0,0,0)
def x (k : ℕ) := (test k).1
def y (k : ℕ) := (test k).2.1
def z (k : ℕ) := (test k).2.2.1
def drop (k : ℕ) := (test k).2.2.2
def hit (U : Finset ℕ) (k : ℕ) := splitAt U (x k) (y k) (z k)
def sees (v k : ℕ) := (v.testBit (x k) != v.testBit (y k)) &&
                       (v.testBit (x k) != v.testBit (z k))

theorem valid : ∀ k ∈ range 8, x k ∈ D ∧ y k ∈ D ∧ z k ∈ D ∧
    x k ≠ y k ∧ x k ≠ z k ∧ y k ≠ z k ∧ drop k ∈ N ∧
    ∀ i ∈ keep, sees (rowCode i) k = true → i = drop k := by decide +kernel

theorem decode (v : ℕ) {k : ℕ} (hk : k ∈ range 8) :
    hit (cells v) k ↔ sees v k = true := by
  obtain ⟨a,b,c,_⟩ := valid k hk
  simp only [hit, splitAt, mem_cells, a,b,c,true_and,sees]
  cases v.testBit (x k) <;> cases v.testBit (y k) <;> cases v.testBit (z k) <;> decide

theorem need {h : ℕ → Finset ℕ} (hs : robust h)
    (hk : ∀ i ∈ keep, h i = r i) {k : ℕ} (ht : k ∈ range 8) :
    ∃ i ∈ G, hit (h i) k := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,he,uniq⟩ := valid k ht
  by_contra! bad
  have heq := hs (drop k) he (triple (x k) (y k) (z k) 1 3) (triple (x k) (y k) (z k) 2 2)
    (good_triple hx hy hz hxy hxz hyz (by norm_num) (by norm_num))
    (good_triple hx hy hz hxy hxz hyz (by norm_num) (by norm_num)) (by
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      have hn : ¬ hit (h i) k := by
        by_cases hG : i ∈ G
        · exact bad i hG
        have ki : i ∈ keep := by
          simp only [G,mem_insert,not_or] at hG
          have ii : i < 176 := mem_range.mp hmem
          exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),hG.2⟩
        rw [hk i ki, actual i (mem_sdiff.mp ki).1, decode _ ht]
        exact fun hv => hne (uniq i ki hv)
      rw [lin_triple hx hy hz hxy hxz hyz, lin_triple hx hy hz hxy hxz hyz]
      by_cases h₁ : x k ∈ h i <;> by_cases h₂ : y k ∈ h i <;> by_cases h₃ : z k ∈ h i <;>
        norm_num [hit,splitAt,h₁,h₂,h₃] at hn <;> norm_num [h₁,h₂,h₃]) (x k) hx
  norm_num [triple] at heq

end EightTests
