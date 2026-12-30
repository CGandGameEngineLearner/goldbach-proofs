import Away
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {A V ι : Type} [Group A] [AddCommGroup V] [Module ℂ V]
   [FiniteDimensional ℂ V] (ρ : Representation ℂ A V)
   (w : ι → A) (degree : ι → ℕ)

def OpenBlockSpectrum : Prop :=
  ∀ (L : Submodule ℂ V) (hl : SimpleBlock ρ L),
    ∃ c : ℂˣ, ∃ S : Set ι, S.Finite ∧
      (∃ i ∉ S, 0 < degree i ∧ UnitRoots (ρ (w i))) ∧
      ∀ i ∉ S, UnitRoots (((c : ℂ)^degree i) • (ρ (w i)).restrict
        (fun x hx => hl.1 (w i) x hx))

theorem finite_bad_set (ss : ρ.IsSemisimpleRepresentation)
    (h : OpenBlockSpectrum ρ w degree) : {i | ¬ UnitRoots (ρ (w i))}.Finite := by
  apply finite_exceptions ρ w ss
  intro L hl
  obtain ⟨c,S,hS,⟨j,hj,hd,hg⟩,hu⟩ := h L hl
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl.2.1
  have he : ‖(c : ℂ)‖ = 1 := twist_abs_one (X := (ρ (w j)).restrict (fun x hx => hl.1 (w j) x hx))
    hg (hu j hj) L.subtype L.subtype_injective (fun _ => rfl) hd (fun _ => rfl)
  apply hS.subset
  intro i hi
  by_contra hn
  apply hi
  intro x hx z hz
  have e := hu i hn x hx ((c : ℂ)^degree i*z) (by rw [LinearMap.smul_apply,hz,smul_smul])
  simpa only [norm_mul,norm_pow,he,one_pow,one_mul] using e

def ExceptionalLift {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W}
    {B : DualFrame W V} (P : LocalWD D B) (n : ℕ) (i : ι) : Prop :=
  ∀ (L : Submodule ℂ V) (hl : SimpleBlock ρ L),
    ∃ (c : ℂˣ) (f : BlockLift P n L) (j : ι),
      0 < degree j ∧ UnitRoots (ρ (w j)) ∧
      UnitRoots (((c : ℂ)^degree j) • (ρ (w j)).restrict (fun x hx => hl.1 (w j) x hx)) ∧
      ∀ x ∈ L, x ≠ 0 → ∀ z : ℂ, (c : ℂ)^degree i • f.act (D.frob,1) x = z • x → ‖z‖ = 1

theorem exceptional_good {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W}
    {B : DualFrame W V} (P : LocalWD D B) (n : ℕ) (i : ι)
    (ss : ρ.IsSemisimpleRepresentation)
    (h : ExceptionalLift ρ w degree P n i) : GoodLift P n ⊤ := by
  apply lift_all P n ρ ss _ ⊤ (fun _ _ _ => Submodule.mem_top)
  intro L hl
  obtain ⟨c,f,j,hd,hg,hu,hf⟩ := h L hl
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl.2.1
  have he : ‖(c : ℂ)‖ = 1 := twist_abs_one (X := (ρ (w j)).restrict (fun x hx => hl.1 (w j) x hx))
    hg hu L.subtype L.subtype_injective (fun _ => rfl) hd (fun _ => rfl)
  refine ⟨f,?_⟩
  intro x hx hx' z hz
  have e := hf x hx hx' ((c : ℂ)^degree i*z) (by rw [hz,smul_smul])
  simpa only [norm_mul,norm_pow,he,one_pow,one_mul] using e
