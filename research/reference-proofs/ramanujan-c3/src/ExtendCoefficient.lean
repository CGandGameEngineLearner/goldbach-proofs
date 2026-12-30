import OuterCoefficient
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
open Module
noncomputable section
open scoped Classical
variable {A V : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] {G J : Subgroup Aˣ}
  {n : ℕ} (H : Subgroup (Fin n → G)) [AddCommGroup V] [Module ℂ V] (ρ : H →* End ℂ V)

variable [Finite ((Fin n → G) ⧸ H)] [FiniteDimensional ℂ V]

def extendCoefficient (hind : (fun g => if g ∈ H then (1 : ℂ) else 0) ∈ regularTuples G n)
    (hr : LocalRegular H ρ) (v : V) (l : Dual ℂ V)
    (hd : ∀ a : G, a.val ∈ J → (fun _ : Fin n => a) ∈ H)
    (hf : ∀ a : G, ∀ ha : a.val ∈ J, let b : H := ⟨_,hd a ha⟩
      ρ b v = v ∧ ∀ w, l (ρ b w) = l w) : Coefficient G J n where
  V := (Fin n → G) ⧸ H → V
  ρ := outerAction H ρ
  v := baseIn H v
  l := l.comp (baseOut H)
  regular w u := by
    obtain ⟨p,e⟩ := outer_regular H ρ hind hr w u
    exact ⟨p,fun x => (congrFun e x).symm⟩
  fixed a ha := by
    let b : H := ⟨_,hd a ha⟩
    obtain ⟨hv,hl⟩ := hf a ha
    refine ⟨(include_outer H ρ b v).trans (congrArg (baseIn H) hv),fun w => ?_⟩
    exact (congrArg l (project_outer H ρ b w)).trans (hl _)

omit [Algebra ℂ A] [Finite ((Fin n → G) ⧸ H)] [FiniteDimensional ℂ V] [Module.Finite ℂ A] in
theorem read_restricted (v : V) (l : Dual ℂ V) (a : H) :
    (l.comp (baseOut H)) (outerAction H ρ a.val (baseIn H v)) = l (ρ a v) := by
  rw [include_outer,LinearMap.comp_apply,base_retract]
