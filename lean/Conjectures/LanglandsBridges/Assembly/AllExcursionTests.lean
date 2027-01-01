import Conjectures.LanglandsBridges.Assembly.SpectralOccurrence

namespace LiuCuspLink
noncomputable section
variable {k H : Type} [Field k] [Group H] {m : ℕ}

/-- Coordinates in a given closed matrix realization, including inverse entries. -/
def entries (ρ : H →* Matrix (Fin m) (Fin m) k) (I : Type) : Set ((I → H) → k) :=
  {u | ∃ (i : I) (a b : Fin m) (inv : Bool),
    u = fun t => ρ (if inv then (t i)⁻¹ else t i) a b}

def allTests (ρ : H →* Matrix (Fin m) (Fin m) k) (D : Subgroup H) (I : Type) :
    Set ((I → H) → k) :=
  {u | u ∈ Algebra.adjoin k (entries ρ I) ∧ ∀ (a b : D) (t : I → H),
    u (fun i => a.val * t i * b.val⁻¹) = u t}

variable {ρ : H →* Matrix (Fin m) (Fin m) k} {D : Subgroup H} {I J : Type}

theorem allTests.continuous [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace H] [IsTopologicalGroup H] (hρ : Continuous ρ)
    {u : (I → H) → k} (hu : u ∈ allTests ρ D I) : Continuous u := by
  apply Algebra.adjoin_induction (p := fun x _ => Continuous x) _ _ _ _ hu.1
  · rintro _ ⟨i,a,b,inv,rfl⟩
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  · intro r; exact continuous_const
  · intro x y _ _ hx hy; exact hx.add hy
  · intro x y _ _ hx hy; exact hx.mul hy

/-- Pullback along any map of leg sets, including repetitions and the empty set. -/
def changeLegs (e : I → J) (u : ↥(allTests ρ D I)) : ↥(allTests ρ D J) := by
  refine ⟨fun t => u.val (t ∘ e),?_,?_⟩
  · apply Algebra.adjoin_induction (p := fun x _ => (fun t : J → H => x (t ∘ e)) ∈
      Algebra.adjoin k (entries ρ J)) _ _ _ _ u.property.1
    · rintro _ ⟨i,a,b,inv,rfl⟩
      exact Algebra.subset_adjoin ⟨e i,a,b,inv,rfl⟩
    · intro r; exact Subalgebra.algebraMap_mem _ r
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  · intro a b t; exact u.property.2 a b (t ∘ e)

theorem changeLegs_eval (e : I ≃ J) (u : ↥(allTests ρ D I)) (t : I → H) :
    (changeLegs e u).val (t ∘ e.symm) = u.val t := by
  change u.val ((t ∘ e.symm) ∘ e) = _
  simp [Function.comp_assoc]

/-- Every pair of distinct legs supplies the usual simultaneous-conjugation
trace test of the relative element; this is not just a one-leg class function. -/
theorem relativeTrace (i j : I) :
    (fun t : I → H => Matrix.trace (ρ (t i * (t j)⁻¹))) ∈ allTests ρ D I := by
  constructor
  · let A := Algebra.adjoin k (entries ρ I)
    let x := fun a b (t : I → H) => ρ (t i) a b
    let y := fun a b (t : I → H) => ρ (t j)⁻¹ a b
    have hx (a b) : x a b ∈ A := Algebra.subset_adjoin ⟨i,a,b,false,rfl⟩
    have hy (a b) : y a b ∈ A := Algebra.subset_adjoin ⟨j,a,b,true,rfl⟩
    have eq : (fun t : I → H => Matrix.trace (ρ (t i * (t j)⁻¹))) =
        ∑ a, ∑ b, x a b * y b a := by
      funext t
      simp [map_mul,Matrix.trace,Matrix.mul_apply,Finset.sum_apply,x,y]
    rw [eq]
    exact A.sum_mem fun a _ => A.sum_mem fun b _ => A.mul_mem (hx a b) (hy b a)
  · intro a b t
    have eq : a.val * t i * b.val⁻¹ * (a.val * t j * b.val⁻¹)⁻¹ =
        a.val * (t i * (t j)⁻¹) * a.val⁻¹ := by group
    dsimp only
    rw [eq,map_mul,Matrix.trace_mul_comm,← map_mul,inv_mul_cancel_left]

#print axioms relativeTrace
#print axioms changeLegs_eval
end
end LiuCuspLink
