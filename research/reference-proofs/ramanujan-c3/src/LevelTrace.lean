import LevelReps
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K L : Subgroup A) {d : ℕ} (t : Fin d → A)

def fiberCount : ℕ := (Finset.univ.filter (fun i => cell Γ Ξ L 1 (t i))).card

theorem fiber_pos (h : ∃ i, t i ∈ L) : 0 < fiberCount Γ Ξ L t := by
  obtain ⟨i,hi⟩ := h
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    1,Γ.one_mem,1,Ξ.one_mem,t i,hi,by simp⟩⟩

theorem trace_cell (hz : Ξ ≤ Subgroup.center A) (hl : L ≤ K)
    (ht : ∀ i, t i ∈ K)
    (hp : ∀ u ∈ K, ∃ p : Equiv.Perm (Fin d), ∀ i, (t (p i))⁻¹ * (u * t i) ∈ L)
    (g : A) : ∑ i, deltaCell Γ Ξ L 1 (g*t i) =
      (fiberCount Γ Ξ L t : ℂ) * deltaCell Γ Ξ K 1 g := by
  by_cases h : cell Γ Ξ K 1 g
  · rw [show deltaCell Γ Ξ K 1 g = 1 from ite_eq_left h,mul_one]
    obtain ⟨a,ha,b,hb,u,hu,rfl⟩ := h
    obtain ⟨p,he⟩ := hp u hu
    have e : ∀ i, deltaCell Γ Ξ L 1 (a*b*1*u*t i) = deltaCell Γ Ξ L 1 (t (p i)) := by
      intro i
      simpa [mul_assoc] using (delta_periodic Γ Ξ L hz 1).1 a ha b hb (t (p i)) _ (he i)
    simp_rw [e]
    rw [Equiv.sum_comp p (fun i => deltaCell Γ Ξ L 1 (t i))]
    simp [deltaCell,fiberCount]
  · rw [show deltaCell Γ Ξ K 1 g = 0 from ite_eq_right h,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    rintro ⟨a,ha,b,hb,u,hu,e⟩
    apply h
    exact ⟨a,ha,b,hb,u*(t i)⁻¹,K.mul_mem (hl hu) (K.inv_mem (ht i)),
      by simpa [mul_assoc] using congrArg (fun z => z*(t i)⁻¹) e⟩
