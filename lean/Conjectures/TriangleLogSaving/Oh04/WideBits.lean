import Conjectures.TriangleLogSaving.Oh04.WideStep
import Conjectures.TriangleLogSaving.Oh04.Cases

namespace OI.Search
open Finset OE

lemma bits_inside (a : ℕ) : bits a ⊆ D := filter_subset _ _

lemma bits_union (a b : ℕ) : bits (a ||| b) = bits a ∪ bits b := by
  ext x
  simp only [mem_bits,Nat.testBit_or,Bool.or_eq_true,mem_union]
  tauto

lemma bits_inter (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext x
  simp only [mem_bits,Nat.testBit_and,Bool.and_eq_true,mem_inter]
  tauto

lemma bits_world : bits world = D := by
  ext x
  rw [mem_bits,world,Nat.testBit_two_pow_sub_one,D,mem_range]
  simp

lemma bits_compl (a : ℕ) : bits (world ^^^ a) = D \ bits a := by
  ext x
  by_cases hx : x < 171
  · rw [mem_bits,Nat.testBit_xor,world,Nat.testBit_two_pow_sub_one]
    simp [mem_bits,D,hx]
  · simp [mem_bits,D,hx]

lemma bits_minus (a b : ℕ) : bits (minus a b) = bits a \ bits b := by
  rw [minus,bits_inter,bits_compl]
  ext x
  simp only [mem_sdiff,mem_inter]
  have hs := @bits_inside a x
  tauto

lemma bits_unit {i : ℕ} (hi : i < 171) : bits (2^i) = {i} := by
  ext x
  simp only [mem_bits,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  omega

lemma bits_zero : bits 0 = ∅ := by ext i; simp [mem_bits]

lemma hit_iff (a : ℕ) : hit a = true ↔ (bits a).Nonempty := by
  rw [hit,bne_iff_ne]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro x
    have hx : ¬(x < 171 ∧ a.testBit x = true) := fun hp => hn ⟨x,mem_bits.mpr hp⟩
    rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
    cases hq : a.testBit x <;> simp_all
  · rintro ⟨i,hi⟩ he
    obtain ⟨hl,hb⟩ := mem_bits.mp hi
    have ht := congrArg (fun t : ℕ => t.testBit i) he
    rw [Nat.testBit_mod_two_pow,Nat.zero_testBit,hb] at ht
    simp [hl] at ht

lemma card_bits (a : ℕ) : (bits a).card = pop a := (pop_eq a).symm

lemma miss_iff (a b : ℕ) : hit (minus a b) = true ↔ ¬bits a ⊆ bits b := by
  rw [hit_iff,bits_minus]
  exact sdiff_nonempty

lemma fork_choice {A B C : ℕ} {U : Finset ℕ} (hf : fork (bits A) (bits B) (bits C) U) :
    ∃ t ∈ arms A B C, bits t ⊆ U := by
  have hn : hit (minus (A &&& B) C) ≠ true := by
    rw [ne_eq,miss_iff,bits_inter]
    exact not_not.mpr hf.1
  rw [arms,ite_eq_right hn]
  refine ⟨_,List.mem_singleton_self _,?_⟩
  rw [bits_union,bits_minus,bits_union,bits_inter,union_sdiff_distrib]
  exact hf.2

lemma choose_case {t : Triple} {U : Finset ℕ} (h : Cases (bits (B t.1)) (bits (B t.2.1))
    (bits (B t.2.2)) U)
    (ha : ¬ U ⊆ bits (B t.1)) (hb : ¬ U ⊆ bits (B t.2.1))
    (hc : ¬ U ⊆ bits (B t.2.2)) : ∃ n ∈ choices t, bits n ⊆ U := by
  rcases h with h|h|h|h|h|h|h|h|h
  · exact (ha h).elim
  · exact (hb h).elim
  · exact (hc h).elim
  · exact ⟨_,by simp [choices],h⟩
  · exact ⟨_,by simp [choices],h⟩
  · exact ⟨_,by simp [choices],h⟩
  · obtain ⟨n,hn,hs⟩ := fork_choice h
    exact ⟨n,by simp [choices,hn],hs⟩
  · obtain ⟨n,hn,hs⟩ := fork_choice h
    exact ⟨n,by simp [choices,hn],hs⟩
  · obtain ⟨n,hn,hs⟩ := fork_choice h
    exact ⟨n,by simp [choices,hn],hs⟩

end OI.Search
