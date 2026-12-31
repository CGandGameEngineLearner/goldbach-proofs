import Conjectures.TriangleLogSaving.Gv04.Defs
import Conjectures.TriangleLogSaving.Gc07

-- Uses tiphereth-a's uniform sieve (Gc07) and kamyururi's interval (Gu03).
open Finset SiftU3
namespace LiftM
open scoped Classical
noncomputable def mates (n : ℕ) (d : ℤ) :=
  (AA n).filter fun (x : ℕ) => ∃ b ∈ BB n, (b:ℤ) = x + d

open DualSieve319

private theorem mateData {n x : ℕ} {d : ℤ} (h : x ∈ mates n d) :
    x ≤ n ∧ -(n:ℤ) < d ∧ d < n ∧ strong n ((x:ℤ)+0) ∧
      strong n ((x:ℤ)+(d-n)) := by
  obtain ⟨ha,b,hb,he⟩ := mem_filter.mp h
  obtain ⟨hi,hp⟩ := mem_filter.mp ha
  obtain ⟨hj,hq⟩ := mem_filter.mp hb
  obtain ⟨hl,hu⟩ := (mem_filter.mp hi).2
  have hv := (mem_filter.mp hj).2.2
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold strong
    rw [add_zero, Int.natAbs_natCast]
    exact ⟨hp,hl⟩
  · unfold strong
    rw [DualSieve319.back he.symm hv]
    exact ⟨hq,by omega⟩

theorem twins : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1024 ≤ n →
    (∀ d : ℤ, d ≠ 0 → ((BB n ∩ mates n d).card:ℝ) *
      (Real.log n)^((11:ℝ)/4) ≤ n) ∧
    ∀ d e : ℤ, d ≠ 0 → e ≠ 0 → d ≠ e →
      ((SS n ∩ mates n d ∩ mates n e).card:ℝ) *
        (Real.log n)^((13:ℝ)/4) ≤ n := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((DualSieve319.uniform 3 0 (by decide) (1/4) (by norm_num)).and
      (DualSieve319.uniform 3 1 (by decide) (1/4) (by norm_num)))
  refine ⟨N, ?_⟩
  intro n hn hn'
  obtain ⟨h₀,h₁⟩ := hN n hn
  constructor
  · intro d hd
    by_cases ht : (BB n ∩ mates n d).Nonempty
    · obtain ⟨t,ht⟩ := ht
      obtain ⟨_,hl,hu,_⟩ := mateData (mem_inter.mp ht).2
      let A : Finset ℤ := {0,-(n:ℤ),d-n}
      have ha : A.card = 3 := by
        unfold A
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        all_goals simp only [mem_insert, mem_singleton]; omega
      rw [show (11:ℝ)/4 = ((3:ℕ):ℝ)+((0:ℕ):ℝ)/2-1/4 by norm_num]
      refine h₀ A A (by exact fun _ h => h) ha ha ?_ _ ?_
      · intro a h
        simp only [A, mem_insert, mem_singleton] at h
        rw [abs_le]
        omega
      intro x hx
      obtain ⟨hb,hm⟩ := mem_inter.mp hx
      obtain ⟨hx',_,_,hp,hq⟩ := mateData hm
      have hs : ∀ a ∈ A, strong n ((x:ℤ)+a) := by
        intro a h
        simp only [A, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact hp
        · obtain ⟨hi,hr⟩ := mem_filter.mp hb
          have hi' := (mem_filter.mp hi).2.2
          unfold strong
          rw [show ((x:ℤ) + -(n:ℤ)).natAbs = n-x by omega]
          exact ⟨hr,by omega⟩
        · exact hq
      exact ⟨hx', fun a h => Or.inl (hs a h), hs⟩
    · simp [not_nonempty_iff_eq_empty.mp ht]
  · intro d e hd he hde
    by_cases ht : (SS n ∩ mates n d ∩ mates n e).Nonempty
    · obtain ⟨t,ht⟩ := ht
      obtain ⟨htd,hte⟩ := mem_inter.mp ht
      obtain ⟨_,hl,hu,_⟩ := mateData (mem_inter.mp htd).2
      obtain ⟨_,hl',hu',_⟩ := mateData hte
      let B : Finset ℤ := {0,d-n,e-n}
      have hb : B.card = 3 := by
        unfold B
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        all_goals simp only [mem_insert, mem_singleton]; omega
      have ha : (insert (-(n:ℤ)) B).card = 3+1 := by
        rw [card_insert_of_notMem, hb]
        simp only [B, mem_insert, mem_singleton]
        omega
      rw [show (13:ℝ)/4 = ((3:ℕ):ℝ)+((1:ℕ):ℝ)/2-1/4 by norm_num]
      refine h₁ _ B (subset_insert _ _) ha hb ?_ _ ?_
      · intro a h
        simp only [B, mem_insert, mem_singleton] at h
        rw [abs_le]
        omega
      intro x hx
      obtain ⟨hxd,hxe⟩ := mem_inter.mp hx
      obtain ⟨hw,hm⟩ := mem_inter.mp hxd
      obtain ⟨hx',_,_,hp,hq⟩ := mateData hm
      have hs : ∀ a ∈ B, strong n ((x:ℤ)+a) := by
        intro a h
        simp only [B, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact hp
        · exact hq
        · exact (mateData hxe).2.2.2.2
      refine ⟨hx', ?_, hs⟩
      intro a h
      rcases mem_insert.mp h with rfl | h
      · right
        unfold weak
        rw [show ((x:ℤ) + -(n:ℤ)).natAbs = n-x by omega]
        exact (mem_filter.mp hw).2
      · exact Or.inl (hs a h)
    · simp [not_nonempty_iff_eq_empty.mp ht]

end LiftM
