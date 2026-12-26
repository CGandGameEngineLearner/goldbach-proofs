import Conjectures.TriangleLogSaving.Ok02.Hit0
import Conjectures.TriangleLogSaving.Ok02.Hit1
import Conjectures.TriangleLogSaving.Ok02.Hit2
import Conjectures.TriangleLogSaving.Ok02.Hit3
import Conjectures.TriangleLogSaving.Ok02.Hit4
import Conjectures.TriangleLogSaving.Ok02.Geom

noncomputable section
namespace OK2
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private lemma watches {E : Finset ℕ} (h : E ∈ wins) : ∃ w, watch E w := by
  simp only [wins,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,hit0⟩
  · exact ⟨_,hit1⟩
  · exact ⟨_,hit2⟩
  · exact ⟨_,hit3⟩
  · exact ⟨_,hit4⟩

set_option maxHeartbeats 5000000 in
private lemma get3 {s : Finset ℕ} (hs : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  have ht : 1 < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp ht
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  exact ⟨i,hi,j,hj,k,hk,Ne.symm hji,Ne.symm hki,hjk⟩

set_option maxHeartbeats 5000000 in
private lemma get4 {q : Finset ℕ} (hq : q.card = 4) (i j k : ℕ) :
    ∃ d ∈ q, i ≠ d ∧ j ≠ d ∧ k ≠ d := by
  by_contra h
  have hs : q ⊆ ({i,j,k} : Finset ℕ) := by
    intro d hd
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact h ⟨d,hd,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2⟩
  have hh := card_le_card hs
  have h1 := card_insert_le i ({j,k} : Finset ℕ)
  have h2 := card_insert_le j ({k} : Finset ℕ)
  rw [card_singleton] at h2
  omega

open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 7000000 in
lemma cover {q : Finset ℕ} (h : q ∈ quads R) : ∀ E ∈ wins, (q ∩ E).Nonempty := by
  intro E he
  obtain ⟨w,hw,chk⟩ := watches he
  obtain ⟨⟨x,hx,h3⟩,cr⟩ := necessary h
  have sub : q ⊆ N ∧ q.card = 4 := by
    unfold quads at h
    rw [@Finset.mem_filter,mem_powersetCard] at h
    exact h.1
  have lk : ∀ i ∈ q, ∀ j ∈ q, i ≠ j → (adj i).testBit j = true :=
    fun i hi j hj hn => hasLink (sub.1 hi) (sub.1 hj) (cr i hi j hj hn)
  have ar : ∀ i ∈ q, x ∈ R i → i ∈ around x := by
    intro i hi hi'
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (sub.1 hi)),
      (bits_spec (sub.1 hi) hx).mpr hi'⟩
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := get3 h3
  obtain ⟨hi,xi⟩ := mem_filter.mp hi
  obtain ⟨hj,xj⟩ := mem_filter.mp hj
  obtain ⟨hk,xk⟩ := mem_filter.mp hk
  obtain ⟨d,hd,hid,hjd,hkd⟩ := get4 sub.2 i j k
  by_contra h0
  have no : ∀ a ∈ q, w.testBit a = false := by
    intro a ha
    cases hwa : w.testBit a with
    | false => rfl
    | true => exact (h0 ⟨a,mem_inter.mpr ⟨ha,(hw a (sub.1 ha)).mp hwa⟩⟩).elim
  have ok := chk x hx i (ar i hi xi) (no i hi) j (ar j hj xj) (no j hj)
    (lk i hi j hj hij) k (ar k hk xk) (no k hk) (lk i hi k hk hik) (lk j hj k hk hjk)
  have eq := congrArg (fun v : ℕ => v.testBit d) ok
  simp only [triple,Nat.testBit_and,lk i hi d hd hid,lk j hj d hd hjd,lk k hk d hd hkd,
    no d hd,Bool.true_and,Bool.false_eq_true] at eq
end OK2
