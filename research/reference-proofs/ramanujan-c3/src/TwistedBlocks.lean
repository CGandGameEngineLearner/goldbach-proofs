import JoinLift
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {W V A : Type} [Group W] [TopologicalSpace W] [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
  (P : LocalWD D B) (n : ℕ) (ρ : Representation ℂ A V)

def TwistedBlocks (g : A) (d₀ d : ℕ) : Prop :=
  ∀ (L : Submodule ℂ V) (hl : SimpleBlock ρ L),
    ∃ (c : ℂˣ) (f : BlockLift P n L),
      UnitRoots (((c : ℂ)^d₀) • (ρ g).restrict (fun x hx => hl.1 g x hx)) ∧
      ∀ x ∈ L, x ≠ 0 → ∀ z : ℂ, (c : ℂ)^d • f.act (D.frob,1) x = z • x → ‖z‖ = 1

theorem pure_of_twisted_blocks (hn : 2 ≤ n) (hz : P.N^n = 0)
    (ss : ρ.IsSemisimpleRepresentation) (g : A) (hg : UnitRoots (ρ g))
    (d₀ d : ℕ) (hd : 0 < d₀) (hb : TwistedBlocks P n ρ g d₀ d)
    (hc : ∃ ψ, Completes P ψ) : PureZero P := by
  refine (pure_iff_linear_completion P).mpr ⟨hc,global_lift P n hn hz
    (lift_all P n ρ ss ?_ ⊤ (fun _ _ _ => Submodule.mem_top))⟩
  intro L hl
  obtain ⟨c,f,hu,hf⟩ := hb L hl
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl.2.1
  have he : ‖(c : ℂ)‖ = 1 := twist_abs_one (X := (ρ g).restrict (fun x hx => hl.1 g x hx))
    hg hu L.subtype L.subtype_injective (fun _ => rfl) hd (fun _ => rfl)
  refine ⟨f,?_⟩
  intro x hx hx' z h
  have hu' := hf x hx hx' ((c : ℂ)^d * z) (by rw [h,smul_smul])
  simpa only [norm_mul,norm_pow,he,one_pow,one_mul] using hu'
