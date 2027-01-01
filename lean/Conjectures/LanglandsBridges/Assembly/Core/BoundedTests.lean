import Conjectures.LanglandsBridges.Assembly.ConstantTerm.RightSums
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Support

namespace LiuAssembly
open Module
theorem boundedIntersection {V I : Type} [AddCommGroup V] [Module ℂ V]
    (E : I → Submodule ℂ V) (D : Submodule ℂ V) [FiniteDimensional ℂ D] :
    ∃ S : Finset I, S.card ≤ finrank ℂ D ∧
      ∀ x ∈ D, (∀ i ∈ S, x ∈ E i) → ∀ i, x ∈ E i := by
  classical
  suffices ∀ n : ℕ, ∀ B : Submodule ℂ V, ∀ [FiniteDimensional ℂ B], finrank ℂ B ≤ n →
      ∃ S : Finset I, S.card ≤ n ∧ ∀ x ∈ B, (∀ i ∈ S, x ∈ E i) → ∀ i, x ∈ E i from
    this _ D le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B inst hb
    by_cases h : ∀ i, B ≤ E i
    · exact ⟨∅,by simp,fun _ hx _ i => h i hx⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    have lt : B ⊓ E i < B := lt_of_le_not_ge inf_le_left (fun e => hi (e.trans inf_le_right))
    let : FiniteDimensional ℂ (B ⊓ E i : Submodule ℂ V) := Submodule.finiteDimensional_of_le lt.le
    have hn := (Submodule.finrank_lt_finrank_of_lt lt).trans_le hb
    obtain ⟨S,hs,he⟩ := ih _ hn _ le_rfl
    refine ⟨insert i S,(Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (hs.trans_lt hn)),?_⟩
    intro x hx h
    exact he x ⟨hx,h i (Finset.mem_insert_self _ _)⟩ fun j hj => h j (Finset.mem_insert_of_mem hj)

end LiuAssembly
#print axioms LiuAssembly.boundedIntersection
