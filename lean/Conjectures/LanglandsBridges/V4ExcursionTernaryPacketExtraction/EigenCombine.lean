import Mathlib

namespace ETP
open Matrix Module.End
variable {k : Type} [Field k] {d : ℕ}

private theorem avoid [Infinite k] (a b : Matrix (Fin d) (Fin d) k) :
    ∃ t : k, ∀ x : Fin d → k, x ≠ 0 →
      (∃ c : k, a.mulVec x = c • x) → (∃ c : k, b.mulVec x = c • x) →
      (a+t • b).mulVec x = 0 → a.mulVec x = 0 ∧ b.mulVec x = 0 := by
  obtain ⟨t,ht⟩ := (((Module.End.finite_hasEigenvalue a.mulVecLin).prod (Module.End.finite_hasEigenvalue b.mulVecLin)).image
    (fun p : k × k => -p.1 / p.2)).exists_notMem
  refine ⟨t,?_⟩
  rintro x hx ⟨u,hu⟩ ⟨v,hv⟩ h
  rw [add_mulVec,smul_mulVec,hu,hv,smul_smul,← add_smul] at h
  have he := (smul_eq_zero.mp h).resolve_right hx
  have h0 : v = 0 := by
    by_contra hn
    apply ht
    refine ⟨(u,v),⟨?_,?_⟩,?_⟩
    · exact hasEigenvalue_of_hasEigenvector (f := a.mulVecLin) (μ := u) (x := x)
        ⟨mem_eigenspace_iff.mpr hu,hx⟩
    · exact hasEigenvalue_of_hasEigenvector (f := b.mulVecLin) (μ := v) (x := x)
        ⟨mem_eigenspace_iff.mpr hv,hx⟩
    · change -u / v = t
      apply (div_eq_iff hn).mpr
      exact (eq_neg_of_add_eq_zero_right he).symm
  rw [h0,mul_zero,add_zero] at he
  rw [hu,hv,he,h0,zero_smul]
  exact ⟨rfl,rfl⟩

theorem combine [Infinite k] (N : Set (Matrix (Fin d) (Fin d) k)) :
    ∃ a ∈ Submodule.span k N, ∀ x : Fin d → k, x ≠ 0 →
      (∀ b ∈ Submodule.span k N, ∃ c : k, b.mulVec x = c • x) →
      a.mulVec x = 0 → ∀ b ∈ N, b.mulVec x = 0 := by
  classical
  let S := Submodule.span k N
  have step (s : Finset (Matrix (Fin d) (Fin d) k)) (h : ↑s ⊆ N) :
      ∃ a ∈ S, ∀ x : Fin d → k, x ≠ 0 →
        (∀ b ∈ S, ∃ c : k, b.mulVec x = c • x) →
        a.mulVec x = 0 → ∀ b ∈ s, b.mulVec x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,S.zero_mem, by simp⟩
    | @insert b s _ ih =>
      obtain ⟨a,ha,hA⟩ := ih (fun z hz => h (Finset.mem_insert_of_mem hz))
      have hb : b ∈ S := Submodule.subset_span (h (Finset.mem_insert_self b s))
      obtain ⟨t,ht⟩ := avoid a b
      refine ⟨a+t • b,S.add_mem ha (S.smul_mem t hb),?_⟩
      intro x hx e h y hy
      have h' := ht x hx (e a ha) (e b hb) h
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h'.2
      · exact hA x hx e h'.1 y hy
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := k) N).mp
    (IsNoetherian.noetherian S)
  obtain ⟨a,ha,h⟩ := step s hs
  refine ⟨a,ha,?_⟩
  intro x hx e he b hb
  have hb' : b ∈ Submodule.span k (s : Set _) := hspan ▸ (Submodule.subset_span hb : b ∈ Submodule.span k N)
  clear hb
  induction hb' using Submodule.span_induction with
  | mem b hb => exact h x hx e he b hb
  | zero => exact zero_mulVec x
  | add a b _ _ ha hb => rw [add_mulVec,ha,hb,add_zero]
  | smul t b _ hb => rw [smul_mulVec,hb,smul_zero]

end ETP