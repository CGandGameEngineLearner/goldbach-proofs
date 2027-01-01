import Conjectures.Liuxiv.ChevalleyChar0TensorSs

namespace AC.Poly
open scoped TensorProduct

variable {Ω : Type} [Group Ω]

inductive Realized : (Ω → ℂ) → Prop where
  | mk {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ Ω V) (h : IsSemisimpleModule (MonoidAlgebra ℂ Ω) ρ.asModule)
      (L : V →ₗ[ℂ] ℂ) (v : V) : Realized (fun g => L (ρ g v))

theorem Realized.mul {f h : Ω → ℂ} (hf : Realized f) (hh : Realized h) :
    Realized (fun g => f g * h g) := by
  cases hf with
  | @mk V _ _ _ ρ hs L v =>
    cases hh with
    | @mk W _ _ _ σ ht M w =>
      let D := (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map L M)
      have hss := (Conjectures.Liuxiv.ChevalleyChar0TensorSs Ω V W ρ σ hs ht).1
      have he : (fun g => L (ρ g v) * M (σ g w)) =
          (fun g => D ((ρ.tprod σ) g (v ⊗ₜ[ℂ] w))) := by
        funext g
        simp only [D,LinearMap.comp_apply,Representation.tprod_apply,
          TensorProduct.map_tmul,LinearMap.mul'_apply]
      rw [he]
      exact Realized.mk _ hss _ _

theorem col {n : ℕ} (ρ : Representation ℂ Ω (Fin n → ℂ))
    (h : IsSemisimpleModule (MonoidAlgebra ℂ Ω) ρ.asModule)
    (i j : Fin n) : Realized (fun g => ρ g (Pi.single j 1) i) :=
  Realized.mk ρ h (LinearMap.proj i) _

theorem inverse_col {n : ℕ} (ρ : Representation ℂ Ω (Fin n → ℂ))
    (h : IsSemisimpleModule (MonoidAlgebra ℂ Ω) ρ.asModule)
    (i j : Fin n) : Realized (fun g : Ω => ρ g⁻¹ (Pi.single j 1) i) := by
  have hss := (Conjectures.Liuxiv.ChevalleyChar0TensorSs Ω _ _ ρ ρ h h).2.1
  let D : Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f (Pi.single j 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Realized.mk ρ.dual hss D (LinearMap.proj i)

end AC.Poly
