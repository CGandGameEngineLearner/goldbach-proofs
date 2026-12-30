import Mixed
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {U V : Type} {I : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V]

theorem kernel_sample (A : I → U →ₗ[ℂ] V) (S : Submodule ℂ U) :
    ∃ l : List I, l.length ≤ finrank ℂ S ∧ ∀ x ∈ S, (∀ i ∈ l, A i x = 0) → ∀ i, A i x = 0 := by
  classical
  by_cases h : ∀ x ∈ S, ∀ i, A i x = 0
  · exact ⟨[],Nat.zero_le _,fun x hx _ => h x hx⟩
  push Not at h
  obtain ⟨x,hx,i,hi⟩ := h
  let T := S ⊓ LinearMap.ker (A i)
  have lt : T < S := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    exact hi (show x ∈ LinearMap.ker (A i) from (h hx).2)
  have hlt := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨l,hl,hu⟩ := kernel_sample A T
  refine ⟨i::l,by rw [List.length_cons];omega,?_⟩
  intro y hy hd
  exact hu y ⟨hy,hd i (by simp)⟩ (fun j hj => hd j (List.mem_cons_of_mem _ hj))
termination_by finrank ℂ S

theorem test_sample (A : I → U →ₗ[ℂ] V) :
    ∃ l : List I, l.length ≤ finrank ℂ U ∧ ∀ x, (∀ i ∈ l, A i x = 0) ↔ ∀ i, A i x = 0 := by
  obtain ⟨l,hl,hu⟩ := kernel_sample A ⊤
  exact ⟨l,by simpa using hl,fun x => ⟨hu x trivial,fun h i _ => h i⟩⟩
