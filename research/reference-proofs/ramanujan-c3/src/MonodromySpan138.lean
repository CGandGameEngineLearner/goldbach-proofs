import PointBound138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def nilValue (m : ℕ) : wide m :=
  ⟨fun k => k.N,by
    have hl : (1 : Kind m → (End ℂ (Fin m → ℂ))) ∈ reflected m := by
      simpa only [lowerZero,map_one] using lower_mem m 0
    have hu : (1 : Kind m → (End ℂ (Fin m → ℂ))) ∈ lowPowers m := by
      simpa only [upperZero,map_one] using upper_mem m 0
    have hn : (fun k : Kind m => k.N) ∈ lowPowers m :=
      Submodule.subset_span ⟨⟨1,by omega⟩,by funext;exact pow_one _⟩
    simpa only [wide,one_mul,mul_one] using Submodule.mul_mem_mul hl
      (Submodule.mul_mem_mul (Submodule.mul_mem_mul hn hl) hu)⟩

theorem dual_deriv (l : Dual ℂ (wide m)) :
    HasDerivAt (fun t => l (coordEv m (upper t))) (l (nilValue m)) 0 := by
  have hl := (show l ∈ (⊤ : Submodule ℂ (Dual ℂ (wide m))) from Submodule.mem_top)
  rw [← read_span] at hl
  induction hl using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,v,r⟩,rfl⟩ := hf
    let L : Dual ℂ (End ℂ (Fin m → ℂ)) := r.comp (LinearMap.applyₗ (R := ℂ) v)
    change HasDerivAt (fun t => L (k.f (upper t)).val) (L k.N) 0
    simp_rw [fixed_exp]
    exact truncVelocity _ _ (degree_nil k) L
  | zero => simpa using hasDerivAt_const (𝕜 := ℂ) 0 (0 : ℂ)
  | add x y _ _ h g => exact h.fun_add g
  | smul c x _ h => exact h.const_mul c

theorem nil_span (m : ℕ) : (fun k : Kind m => k.N) ∈ circleSpan m := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := circleSpan m),Submodule.mem_dualCoannihilator]
  intro l hl
  have d := dual_deriv (l.comp (wide m).subtype)
  have e : (fun t => (l.comp (wide m).subtype) (coordEv m (upper t))) = fun _ => 0 :=
    funext fun t => (Submodule.mem_dualAnnihilator l).mp hl _ (full_circle m (upper t))
  rw [e] at d
  exact d.unique (hasDerivAt_const (𝕜 := ℂ) 0 (0 : ℂ))

#print axioms nil_span
