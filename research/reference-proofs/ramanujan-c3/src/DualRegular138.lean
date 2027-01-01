import FiniteWords138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def readAt (k : Kind m) (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)) : Dual ℂ (wide m) where
  toFun x := l ((x.val k) v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem read_span (m : ℕ) :
    Submodule.span ℂ (Set.range (fun t : Kind m × (Fin m → ℂ) × Dual ℂ (Fin m → ℂ) =>
      readAt t.1 t.2.1 t.2.2)) = ⊤ := by
  refine Reynolds.span_dual (V := ↥(wide m)) (fun t : Kind m × (Fin m → ℂ) × Dual ℂ (Fin m → ℂ) => readAt t.1 t.2.1 t.2.2) ?_
  intro x h
  apply Subtype.ext
  funext k
  apply LinearMap.ext
  intro v
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l => h (k,v,l)

theorem dual_regular (l : Dual ℂ (wide m)) : ∃ p : Poly, ∀ s,
    l (coordEv m s) = MvPolynomial.eval (entries s) p := by
  have hl := (show l ∈ (⊤ : Submodule ℂ (Dual ℂ (wide m))) from Submodule.mem_top)
  rw [← read_span] at hl
  induction hl using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,v,r⟩,rfl⟩ := hf
    exact k.regular v r
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ h g =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := g
    exact ⟨p+q,fun s => by rw [LinearMap.add_apply,hp,hq,map_add]⟩
  | smul a x _ h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨MvPolynomial.C a * p,fun s => by simp [hp]⟩

#print axioms dual_regular
