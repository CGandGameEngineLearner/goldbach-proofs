import Conjectures.TriangleLogSaving.Lp01.Affine
import Conjectures.TriangleLogSaving.Lp01.PCoreEdge
import Conjectures.TriangleLogSaving.Lp01.PProbe
import Mathlib.Tactic.FinCases

namespace LP01
open Finset

def PairRead (h a c : ℕ) : Prop :=
  ∀ S ⊆ A, b S h = (1 + (χ S a + χ S c)) % 2

lemma PairRead.flip {h a c : ℕ} (hr : PairRead h a c) : PairRead h c a := by
  intro S hs
  rw [hr S hs, Nat.add_comm (χ S a)]

lemma pair_read {h a c : ℕ} (ha : a ∈ A) (hc : c ∈ A) (hm : (a+h) % k = c)
    (he : Sole h a c) : PairRead h a c := by
  have e : edges h = {a} := by
    ext j
    rw [edges,mem_filter,mem_singleton]
    exact ⟨fun hj => (he j hj.1 hj.2).1, by
      rintro rfl
      exact ⟨ha,hm.symm ▸ hc⟩⟩
  intro S hs
  rw [b_sum hs h, e, card_singleton, sum_singleton, hm]

def Fixed (c : ℕ) : Prop :=
  ∀ S T, S ⊆ A → T ⊆ A → same S T → χ S c = χ T c

lemma only_fixed {c d : ℕ} (h : Only d c) (hd : d ∈ Icc 1 D)
    (r : ℕ) (hr : r < 3) (hz : d ∣ entry c r) : Fixed c := by
  have seen (S : Finset ℕ) (hs : S ⊆ A) :
      c ∈ S ↔ 0 < ((rows S).filter fun y => d ∣ y).card := by
    rw [card_pos]
    constructor
    · intro hc
      exact ⟨entry c r, mem_filter.mpr ⟨mem_biUnion.mpr
        ⟨c,hc,mem_image.mpr ⟨r,mem_range.mpr hr,rfl⟩⟩,hz⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨hm,he⟩ := mem_filter.mp hy
      obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hm
      exact (h j (hs hj) y hc he) ▸ hj
  intro S T hs ht he
  simp only [χ,seen S hs,seen T ht,he d hd]

lemma chi_single (S : Finset ℕ) (a : ℕ) : p S {a} = χ S a % 2 := by
  rw [p,inter_comm,← filter_mem_eq_inter,card_filter,sum_singleton]
  rfl

lemma chi_double (S : Finset ℕ) {a c : ℕ} (hn : a ≠ c) :
    p S {a,c} = (χ S a + χ S c) % 2 := by
  rw [p,inter_comm,← filter_mem_eq_inter,card_filter,
    sum_insert (mt mem_singleton.mp hn),sum_singleton]
  rfl

def Reading (i : Fin 12) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
    (b S (w i) = b T (w i) ↔ p S (probe i) = p T (probe i))

lemma readingPair (hr : PairRead (w 0) (x 0) z) : Reading 0 := by
  intro S T hs ht _
  have e : probe 0 = {x 0,z} := rfl
  have hn : x 0 ≠ z := by decide
  rw [e,chi_double _ hn,chi_double _ hn,hr S hs,hr T ht]
  omega

lemma readingOne {i : Fin 12} {c : ℕ} (hi : i ≠ 0)
    (hr : PairRead (w i) (x i) c) (hf : Fixed c) : Reading i := by
  intro S T hs ht he
  have e : probe i = {x i} := ite_eq_right hi
  rw [e,chi_single,chi_single,hr S hs,hr T ht,hf S T hs ht he]
  omega

lemma w_inj : Function.Injective w := by
  unfold Function.Injective
  decide +kernel

lemma w_allowed : ∀ i, w i ∈ I := by
  intro i
  exact mem_Icc.mpr ((by decide +kernel : ∀ t, 1 ≤ w t ∧ w t ≤ k/2) i)

lemma readAt_eq (i : Fin 12) : readAt (w i) = probe i := by
  have h : (univ.filter (fun j => w j = w i)) = {i} := by
    ext j
    simp [w_inj.eq_iff]
  rw [readAt,h,singleton_biUnion]

lemma union_read : (probes.biUnion readAt).card = 13 := by
  have h : probes.biUnion readAt = univ.biUnion probe := by
    ext j
    simp only [probes, mem_biUnion, mem_image, mem_univ,true_and]
    constructor
    · rintro ⟨y,⟨i,rfl⟩,hi⟩
      exact ⟨i,by rwa [readAt_eq] at hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨w i,⟨i,rfl⟩,by rwa [readAt_eq]⟩
  rw [h]
  decide +kernel

lemma probes_size : probes.card = 12 := by
  rw [probes,card_image_of_injective _ w_inj,card_univ,Fintype.card_fin]

lemma probes_sub : probes ⊆ I := by
  intro h he
  obtain ⟨i,-,rfl⟩ := mem_image.mp he
  exact w_allowed i

end LP01
