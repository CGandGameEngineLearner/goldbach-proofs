import Mathlib
import Conjectures.PaperProblems.MarkelDistinctDerivedInvertedEvenOrder
import Conjectures.PaperProblems.MarkelDistinctInvolutionCentralizerIndexGeThree

theorem Conjectures.PaperProblems.MarkelDistinctCoprimeZpowersDisjoint : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (z w : G), p.Prime ∧ Odd p ∧ orderOf z = 2 ∧ orderOf w = p ∧ w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ ∀ x : G, x ∈ Subgroup.zpowers w → x ∈ Subgroup.zpowers z → x = 1) := by
  intro G _ _ h hn
  obtain ⟨z,hz,_⟩ := Conjectures.PaperProblems.MarkelDistinctInvolutionCentralizerIndexGeThree G h hn
  obtain ⟨p,w,c,hp,ho,hw,hd,_⟩ := Conjectures.PaperProblems.MarkelDistinctDerivedInvertedEvenOrder G h hn
  refine ⟨p,z,w,hp,ho,hz,hw,hd,?_⟩
  intro x hx hy
  have a := orderOf_dvd_of_mem_zpowers hx
  have b := orderOf_dvd_of_mem_zpowers hy
  rw [hw] at a
  rw [hz] at b
  apply orderOf_eq_one_iff.mp
  rcases hp.eq_one_or_self_of_dvd _ a with he | he
  · exact he
  have h2 := Nat.le_of_dvd (by decide : 0 < 2) b
  have h3 := hp.two_le
  obtain ⟨k,hk⟩ := ho
  omega
