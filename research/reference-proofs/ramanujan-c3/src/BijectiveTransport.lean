import FixedRiesz
namespace ResearchSupport.Defs.Ramanujan.C3.UnitaryTransport
open GroupModel Module MeasureTheory
noncomputable section
variable {A H V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : H →* End ℂ W}

omit [IsTopologicalGroup A] [IsTopologicalGroup H] in
theorem intertwiner_bijective (hp : SmoothAdmissibleUnitary π) (hs : SmoothAdmissibleUnitary σ)
    (e : A ≃ₜ* H) (T : V →ₗ[ℂ] W) (hn : T ≠ 0)
    (ht : ∀ a x, T (π a x) = σ (e a) (T x)) : Function.Bijective T := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine (hp.1.2 (LinearMap.ker T) ?_).resolve_right (mt LinearMap.ker_eq_top.mp hn)
    intro a x hx
    rw [LinearMap.mem_ker,ht,show T x = 0 from hx,map_zero]
  · apply LinearMap.range_eq_top.mp
    refine (hs.1.2 (LinearMap.range T) ?_).resolve_left (mt LinearMap.range_eq_bot.mp hn)
    rintro b _ ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨_,ht a x⟩
