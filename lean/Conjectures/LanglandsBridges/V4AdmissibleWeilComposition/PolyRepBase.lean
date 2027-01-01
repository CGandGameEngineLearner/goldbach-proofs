import Mathlib

namespace AC.Poly
noncomputable section

variable {Ω : Type} [Group Ω] {V : Type} [AddCommGroup V] [Module ℂ V]

def right (Ω : Type) [Group Ω] : Representation ℂ Ω (Ω → ℂ) where
  toFun g :=
    { toFun := fun f h => f (h*g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f h; change f (h * 1) = f h; rw [mul_one]
  map_mul' := by
    intro g h
    ext f x
    change f (x * (g * h)) = f (x * g * h)
    rw [mul_assoc]

def coeff (ρ : Representation ℂ Ω V) (L : V →ₗ[ℂ] ℂ) :
    ρ.asModule →ₗ[MonoidAlgebra ℂ Ω] (right Ω).asModule where
  toFun x := (right Ω).asModuleEquiv.symm (fun g => L (ρ g (ρ.asModuleEquiv x)))
  map_add' x y := by
    apply (right Ω).asModuleEquiv.injective
    simp only [map_add,LinearEquiv.apply_symm_apply]
    funext g
    simp
  map_smul' t x := by
    simp only [RingHom.id_apply]
    apply (right Ω).asModuleEquiv.injective
    simp only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    induction t using MonoidAlgebra.induction_linear with
    | zero => ext; simp
    | add a b ha hb =>
      rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,← ha,← hb]
      ext; simp
    | single g c =>
      rw [Representation.asAlgebraHom_single,Representation.asAlgebraHom_single]
      ext h
      change L (ρ h (c • ρ g (ρ.asModuleEquiv x))) = c • L (ρ (h*g) (ρ.asModuleEquiv x))
      rw [map_smul,map_smul,map_mul,mul_apply_eq_comp]

def soc (Ω : Type) [Group Ω] : Submodule (MonoidAlgebra ℂ Ω) (right Ω).asModule :=
  ⨆ N : Submodule (MonoidAlgebra ℂ Ω) (right Ω).asModule,
    ⨆ _ : IsSemisimpleModule (MonoidAlgebra ℂ Ω) N, N

theorem soc_ss (Ω : Type) [Group Ω] : IsSemisimpleModule (MonoidAlgebra ℂ Ω) (soc Ω) :=
  isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
    (s := {N : Submodule (MonoidAlgebra ℂ Ω) (right Ω).asModule |
      IsSemisimpleModule (MonoidAlgebra ℂ Ω) N}) (p := id) (fun _ h => h)

def nice (Ω : Type) [Group Ω] : Submodule ℂ (Ω → ℂ) :=
  ((soc Ω).restrictScalars ℂ).comap (right Ω).asModuleEquiv.symm.toLinearMap

theorem coeff_nice (ρ : Representation ℂ Ω V)
    (hs : IsSemisimpleModule (MonoidAlgebra ℂ Ω) ρ.asModule)
    (L : V →ₗ[ℂ] ℂ) (v : V) : (fun g => L (ρ g v)) ∈ nice Ω := by
  have h : LinearMap.range (coeff ρ L) ≤ soc Ω :=
    le_iSup₂_of_le _ (IsSemisimpleModule.range (coeff ρ L)) le_rfl
  exact h (show (right Ω).asModuleEquiv.symm (fun g => L (ρ g v)) ∈ LinearMap.range (coeff ρ L)
    from ⟨ρ.asModuleEquiv.symm v, rfl⟩)

theorem ss_of_nice {n : ℕ} (ρ : Representation ℂ Ω (Fin n → ℂ))
    (h : ∀ (i : Fin n) v, (fun g => ρ g v i) ∈ nice Ω) :
    IsSemisimpleModule (MonoidAlgebra ℂ Ω) ρ.asModule := by
  have := soc_ss Ω
  let F : ρ.asModule →ₗ[MonoidAlgebra ℂ Ω] (Fin n → soc Ω) :=
    LinearMap.pi fun i => (coeff ρ (LinearMap.proj i)).codRestrict (soc Ω)
      (fun x => h i (ρ.asModuleEquiv x))
  apply IsSemisimpleModule.of_injective (M := Fin n → soc Ω) F
  intro x y e
  apply ρ.asModuleEquiv.injective
  funext i
  have ee := congrArg (fun t : Fin n → soc Ω => (right Ω).asModuleEquiv (t i).val 1) e
  change ρ 1 (ρ.asModuleEquiv x) i = ρ 1 (ρ.asModuleEquiv y) i at ee
  simpa using ee

end
end AC.Poly
