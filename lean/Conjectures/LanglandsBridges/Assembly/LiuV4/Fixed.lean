import Conjectures.LanglandsBridges.Assembly.LiuV4.TwistedModels
namespace LiuGlobalTransfer
namespace Twisted
variable {B Γ : Type} [Field B] {n : ℕ}
abbrev Mat (B : Type) (n : ℕ) := Matrix (Fin n) (Fin n) B
def fixed (G : Subgroup (Mat B n)ˣ) (σ : Γ → Equiv.Perm (Fin n))
    (γ : Γ → B ≃+* B) (a : Γ → G) : Subgroup G := by
  let lhs : Γ → G →* Mat B n := fun g =>
    ((Matrix.reindexAlgEquiv B B (σ g).symm).toMonoidHom.comp
      (Units.coeHom _)).comp (G.subtype.comp (MulAut.conj (a g)⁻¹).toMonoidHom)
  let rhs : Γ → G →* Mat B n := fun g =>
    ((γ g).toRingHom.mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp G.subtype
  exact ⨅ g, (lhs g).eqLocus (rhs g)
theorem mem_fixed (G : Subgroup (Mat B n)ˣ) (σ : Γ → Equiv.Perm (Fin n))
    (γ : Γ → B ≃+* B) (a : Γ → G) (x : G) :
    x ∈ fixed G σ γ a ↔ ∀ g i j,
      ((a g)⁻¹ * x * a g).val.val (σ g i) (σ g j) = γ g (x.val.val i j) := by
  unfold fixed
  rw [Subgroup.mem_iInf]
  refine forall_congr' fun g => ?_
  have locus (f k : G →* Mat B n) : x ∈ f.eqLocus k ↔ f x = k x := Iff.rfl
  rw [locus, ← Matrix.ext_iff]
  simp only [MonoidHom.comp_apply]
  rfl

theorem restrict {m : ℕ} {G : Subgroup (Mat B n)ˣ} {H : Subgroup (Mat B m)ˣ}
    (σ : Γ → Equiv.Perm (Fin n)) (τ : Γ → Equiv.Perm (Fin m))
    (γ : Γ → B ≃+* B) (a : Γ → G) (e : G ≃* H)
    (compat : ∀ (g : Γ) (x : G),
      (∀ i j, ((a g)⁻¹ * x * a g).val.val (σ g i) (σ g j) = γ g (x.val.val i j)) ↔
      (∀ i j, ((e (a g))⁻¹ * e x * e (a g)).val.val (τ g i) (τ g j) = γ g ((e x).val.val i j))) :
    ∃ t : fixed G σ γ a ≃* fixed H τ γ (e ∘ a), ∀ x, (t x).val = e x.val := by
  have h (x : G) : x ∈ fixed G σ γ a ↔ e x ∈ fixed H τ γ (e ∘ a) := by
    rw [mem_fixed,mem_fixed]
    exact forall_congr' fun g => compat g x
  refine ⟨{ toFun := fun x => ⟨e x.val,(h _).mp x.property⟩
            invFun := fun y => ⟨e.symm y.val,(h _).mpr (by rw [e.apply_symm_apply];exact y.property)⟩
            left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
            right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
            map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val) }, fun _ => rfl⟩
end Twisted
end LiuGlobalTransfer
