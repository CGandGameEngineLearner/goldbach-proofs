import ShortWord138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def reflected (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  (ℂ ∙ ev m reflectRoot) * lowPowers m * (ℂ ∙ ev m reflectRoot⁻¹)

theorem lower_mem (m : ℕ) (t : ℂ) : ev m (lower t) ∈ reflected m := by
  rw [flipConjugate,map_mul,map_mul]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) (upper_mem _ _)) (Submodule.mem_span_singleton_self _)

def wide (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  reflected m * (lowPowers m * reflected m * lowPowers m)

theorem ev_mem (m : ℕ) (s : SL) : ev m s ∈ wide m := by
  obtain ⟨a,x,y,z,rfl⟩ := short_word s
  simp only [map_mul]
  exact Submodule.mul_mem_mul (lower_mem _ _) (Submodule.mul_mem_mul
    (Submodule.mul_mem_mul (upper_mem _ _) (lower_mem _ _)) (upper_mem _ _))

instance wideFinite (m : ℕ) : FiniteDimensional ℂ (wide m) := by
  have hu : (lowPowers m).FG := Submodule.fg_span (Set.finite_range _)
  have hl : (reflected m).FG :=
    ((Submodule.fg_span_singleton _).mul hu).mul (Submodule.fg_span_singleton _)
  exact (Submodule.fg_iff_finiteDimensional _).mp (hl.mul ((hu.mul hl).mul hu))

def coordEv (m : ℕ) (s : SL) : wide m := ⟨ev m s,ev_mem m s⟩

#print axioms wideFinite
#print axioms ev_mem
