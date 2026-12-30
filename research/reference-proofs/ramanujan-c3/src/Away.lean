import BasedCriterion
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
   [FiniteDimensional ℂ V] (ρ : Representation ℂ A V)

omit [FiniteDimensional ℂ V] in
theorem simple_spectrum (ss : ρ.IsSemisimpleRepresentation) (g : A)
    (h : ∀ (L : Submodule ℂ V) (hl : SimpleBlock ρ L),
      UnitRoots ((ρ g).restrict (fun x hx => hl.1 g x hx))) : UnitRoots (ρ g) := by
  intro x hx z hz
  obtain ⟨L,M,hl,hm,e,hx'⟩ := separating_block ρ ss x hx
  apply h L hl _ hx' z
  apply Subtype.ext
  have hc := congrArg (fun u : End ℂ V => u x) (projection_commutes hl.1 hm e g).eq
  change L.projection M e (ρ g x) = ρ g (L.projection M e x) at hc
  rw [hz,map_smul] at hc
  exact hc.symm

theorem simple_twisted (ss : ρ.IsSemisimpleRepresentation) (g a : A) (hg : UnitRoots (ρ g))
    (d₀ d : ℕ) (hd : 0 < d₀)
    (h : ∀ (L : Submodule ℂ V) (hl : SimpleBlock ρ L), ∃ c : ℂˣ,
      UnitRoots (((c : ℂ)^d₀) • (ρ g).restrict (fun x hx => hl.1 g x hx)) ∧
      UnitRoots (((c : ℂ)^d) • (ρ a).restrict (fun x hx => hl.1 a x hx))) :
    UnitRoots (ρ a) := by
  apply simple_spectrum ρ ss a
  intro L hl
  obtain ⟨c,h0,h1⟩ := h L hl
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl.2.1
  have he : ‖(c : ℂ)‖ = 1 := twist_abs_one (X := (ρ g).restrict (fun x hx => hl.1 g x hx))
    hg h0 L.subtype L.subtype_injective (fun _ => rfl) hd (fun _ => rfl)
  intro x hx z hz
  have e := h1 x hx ((c : ℂ)^d*z) (by rw [LinearMap.smul_apply,hz,smul_smul])
  simpa only [norm_mul,norm_pow,he,one_pow,one_mul] using e

variable {ι : Type} (w : ι → A)

theorem finite_exceptions (ss : ρ.IsSemisimpleRepresentation)
    (h : ∀ (L : Submodule ℂ V) (hl : SimpleBlock ρ L),
      {i | ¬ UnitRoots ((ρ (w i)).restrict (fun x hx => hl.1 (w i) x hx))}.Finite) :
    {i | ¬ UnitRoots (ρ (w i))}.Finite := by
  classical
  let bad (N : Submodule ℂ V) : Set ι :=
    {i | ∃ x ∈ N, x ≠ 0 ∧ ∃ z : ℂ, ρ (w i) x = z • x ∧ ‖z‖ ≠ 1}
  have step (N : Submodule ℂ V) : (bad N).Finite := by
    induction N using WellFounded.induction (measure (fun L : Submodule ℂ V => finrank ℂ L)).wf with
    | h N ih =>
      by_cases e : N = ⊥
      · simp [bad,e]
      obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
      obtain ⟨L,M,hl,hm,c,ne⟩ := separating_block ρ ss x nx
      have lt : N ⊓ M < N := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro eq
        have hx' : x ∈ N ⊓ M := eq.symm ▸ hx
        exact ne ((Submodule.projectionOnto_apply_eq_zero_iff c).mpr hx'.2)
      apply ((ih _ (Submodule.finrank_lt_finrank_of_lt lt)).union (h L hl)).subset
      rintro i ⟨y,hy,ny,z,he,hn⟩
      by_cases he' : y ∈ M
      · exact Or.inl ⟨y,⟨hy,he'⟩,ny,z,he,hn⟩
      right
      intro hu
      apply hn
      apply hu (L.projectionOnto M c y) (mt (Submodule.projectionOnto_apply_eq_zero_iff c).mp he') z
      apply Subtype.ext
      have hc := congrArg (fun u : End ℂ V => u y) (projection_commutes hl.1 hm c (w i)).eq
      change L.projection M c (ρ (w i) y) = ρ (w i) (L.projection M c y) at hc
      rw [he,map_smul] at hc
      exact hc.symm
  apply (step ⊤).subset
  intro i hi
  change ¬ UnitRoots _ at hi
  unfold UnitRoots at hi
  push Not at hi
  obtain ⟨x,hx,z,he,hn⟩ := hi
  exact ⟨x,Submodule.mem_top,hx,z,he,hn⟩
