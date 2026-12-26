import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Core
import Conjectures.Erdos.DissociatedSevenOdds.CoreBF

/-! Elementary choices among small parity classes. -/

namespace SevenOdd
open Finset

namespace Choose

variable {S U E : ZS} {a b c d x y t h p : ℤ}

lemma three (hn : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq hn
  let f := Q.orderEmbOfFin hc
  exact ⟨f 0, hQ (Q.orderEmbOfFin_mem hc 0), f 1, hQ (Q.orderEmbOfFin_mem hc 1),
    f 2, hQ (Q.orderEmbOfFin_mem hc 2), f.strictMono (by decide : (0 : Fin 3) < 1),
    f.strictMono (by decide : (1 : Fin 3) < 2)⟩

lemma four (hn : 4 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a < b ∧ b < c ∧ c < d := by
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq hn
  let f := Q.orderEmbOfFin hc
  exact ⟨f 0, hQ (Q.orderEmbOfFin_mem hc 0), f 1, hQ (Q.orderEmbOfFin_mem hc 1),
    f 2, hQ (Q.orderEmbOfFin_mem hc 2), f 3, hQ (Q.orderEmbOfFin_mem hc 3),
    f.strictMono (by decide : (0 : Fin 4) < 1), f.strictMono (by decide : (1 : Fin 4) < 2),
    f.strictMono (by decide : (2 : Fin 4) < 3)⟩

lemma five (hn : 5 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, a < b ∧ b < c ∧ c < d ∧ d < e := by
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq hn
  let f := Q.orderEmbOfFin hc
  exact ⟨f 0, hQ (Q.orderEmbOfFin_mem hc 0), f 1, hQ (Q.orderEmbOfFin_mem hc 1),
    f 2, hQ (Q.orderEmbOfFin_mem hc 2), f 3, hQ (Q.orderEmbOfFin_mem hc 3),
    f 4, hQ (Q.orderEmbOfFin_mem hc 4),
    f.strictMono (by decide : (0 : Fin 5) < 1), f.strictMono (by decide : (1 : Fin 5) < 2),
    f.strictMono (by decide : (2 : Fin 5) < 3), f.strictMono (by decide : (3 : Fin 5) < 4)⟩

lemma four_card (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a,b,c,d} : ZS).card = 4 :=
  card_eq_four.mpr ⟨a, b, c, d, hab.ne, (hab.trans hbc).ne,
    ((hab.trans hbc).trans hcd).ne, hbc.ne, (hbc.trans hcd).ne, hcd.ne, rfl⟩

lemma four_sum (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a,b,c,d} : ZS).sum id = a+b+c+d := by
  rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
    sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair hcd.ne]
  simp only [id_eq]
  omega

lemma four_bf (hab : a < b) (hbc : b < c) (hcd : c < d) (h : a+d ≠ b+c) :
    BF ({a,b,c,d} : ZS) := by
  apply (bf_iff_pairs ((four_card hab hbc hcd).le.trans (by decide))).mpr
  intro i hi j hj hij k hk l hl hkl he
  simp only [mem_insert, mem_singleton] at hi hj hk hl
  omega

lemma four_subset (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    ({a,b,c,d} : ZS) ⊆ S :=
  insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))

end Choose

open SevenOdd.Choose

/-- Two different totals occur among balanced-free fours of any five points. -/
theorem selectFour (S : ZS) (hn : 5 ≤ S.card) (h : ℤ) :
    ∃ Q ⊆ S, Q.card = 4 ∧ BF Q ∧ Q.sum id ≠ h := by
  by_contra! bad
  have step {a b c d : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (hab : a < b) (hbc : b < c) (hcd : c < d) : a+d = b+c ∨ a+b+c+d = h := by
    by_cases he : a+d = b+c
    · exact Or.inl he
    · exact Or.inr ((four_sum hab hbc hcd).symm.trans
        (bad _ (four_subset ha hb hc hd) (four_card hab hbc hcd) (four_bf hab hbc hcd he)))
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, ab, bc, cd, de⟩ := five hn
  have h₁ := step ha hb hc hd ab bc cd
  have h₂ := step ha hb hc he ab bc (cd.trans de)
  have h₃ := step ha hc hd he (ab.trans bc) cd de
  have h₄ := step hb hc hd he bc cd de
  omega


namespace Choose

variable {S U E : ZS} {a b c d x y t h p : ℤ}

/-- A pair in a second parity class can be adjoined if neither its
sum nor its positive difference is repeated on the first side. -/
lemma mixed (hc : S.card ≤ 3) (hp : residue S p 2)
    (hx : 2 ∣ x-(p+1)) (hy : 2 ∣ y-(p+1)) (hxy : x < y)
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → a+b ≠ x+y ∧ b-a ≠ y-x) :
    BF (S ∪ {x,y}) := by
  have hcard : (S ∪ {x,y}).card ≤ 5 := by
    have ht := card_union_le S ({x,y} : ZS)
    rw [card_pair hxy.ne] at ht
    omega
  have pairs {i j : ℤ} (hi : i ∈ S ∪ {x,y}) (hj : j ∈ S ∪ {x,y}) (hij : i < j) :
      (2 ∣ i+j ∧ ((i ∈ S ∧ j ∈ S) ∨ (i=x ∧ j=y))) ∨
      (¬2 ∣ i+j ∧ ∃ u ∈ S, ∃ v ∈ ({x,y} : ZS), (i=u ∧ j=v) ∨ (i=v ∧ j=u)) := by
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · have := hp _ hi
      have := hp _ hj
      exact Or.inl ⟨by omega, Or.inl ⟨hi,hj⟩⟩
    · have := hp _ hi
      refine Or.inr ⟨?_, i, hi, j, hj, Or.inl ⟨rfl,rfl⟩⟩
      simp only [mem_insert, mem_singleton] at hj
      omega
    · have := hp _ hj
      refine Or.inr ⟨?_, j, hj, i, hi, Or.inr ⟨rfl,rfl⟩⟩
      simp only [mem_insert, mem_singleton] at hi
      omega
    · simp only [mem_insert, mem_singleton] at hi hj
      exact Or.inl ⟨by omega, Or.inr (by omega)⟩
  apply (bf_iff_pairs hcard).mpr
  intro i hi j hj ij k hk l hl kl he
  rcases pairs hi hj ij with ⟨pi,hh⟩ | ⟨pi,u,hu,v,hv,h1⟩ <;>
    rcases pairs hk hl kl with ⟨pk,kk⟩ | ⟨pk,r,hr,s,hs,h2⟩
  · rcases hh with ⟨hi',hj'⟩ | ⟨hi',hj'⟩ <;> rcases kk with ⟨hk',hl'⟩ | ⟨hk',hl'⟩
    · exact (bf_of_card_le_three hc).ordered_pair i hi' j hj' ij k hk' l hl' kl he
    · have := (hf i hi' j hj' ij).1
      omega
    · have := (hf k hk' l hl' kl).1
      omega
    · omega
  · omega
  · omega
  · have huv : u+v = r+s := by omega
    simp only [mem_insert, mem_singleton] at hv hs
    have h : u = r := by
      rcases lt_trichotomy u r with h | h | h
      · have := (hf u hu r hr h).2
        omega
      · exact h
      · have := (hf r hr u hu h).2
        omega
    omega

lemma miss_triple {Q : ZS} (hn : Q.card = 4) (ht : t ∈ sums 3 Q) :
    Q.sum id - t ∈ Q := by
  obtain ⟨R,hR,hc,rfl⟩ := mem_sums.mp ht
  have hd : (Q \ R).card = 1 := by rw [card_sdiff_of_subset hR, hn, hc]
  obtain ⟨z,hz⟩ := card_eq_one.mp hd
  have hm : z ∈ Q \ R := by simp [hz]
  have he := sum_sdiff (f := id) hR
  rw [hz, sum_singleton, id_eq] at he
  rw [show Q.sum id - R.sum id = z from sub_eq_iff_eq_add.mpr he.symm]
  exact (mem_sdiff.mp hm).1

end Choose

end SevenOdd
