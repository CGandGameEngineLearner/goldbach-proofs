import Conjectures.LanglandsBridges.Assembly.LiuV4.DualIso
namespace LiuGlobalTransfer.Dual
open PinEquivariant
abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Z (n : ℕ) := ICv.Z (Fin n)
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
def Stable (G : Subgroup (M k n)ˣ) (σ : Γ →* Equiv.Perm (Fin n)) :=
  ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, y.val = act (σ g) x.val
def Poly (e : G ≃* H) :=
  ∀ i : Z m, ∃ f : MvPolynomial (Z n) k, ∀ x : G,
    ICv.coord (e x).val i = MvPolynomial.eval (ICv.coord x.val) f
def Equivariance (σ : Γ →* Equiv.Perm (Fin n)) (τ : Γ →* Equiv.Perm (Fin m)) (e : G ≃* H) :=
  ∀ g, ∀ x y : G, y.val.val = act (σ g) x.val.val →
    (e y).val.val = act (τ g) (e x).val.val
noncomputable def rot (h : Stable G σ) (g : Γ) (x : G) : G :=
  ⟨reunit (σ g) x.val,reunit_mem _ (h g) x.property⟩
theorem rot_val (h : Stable G σ) (g : Γ) (x : G) :
    (rot h g x).val.val = act (σ g) x.val.val := rfl
theorem ext {x y : G} (h : x.val.val = y.val.val) : x = y := Subtype.ext (Units.ext h)
theorem Equivariance.rot_eq {e : G ≃* H} (h : Equivariance σ τ e)
    (a : Stable G σ) (b : Stable H τ) (g : Γ) (x : G) :
    e (rot a g x) = rot b g (e x) := ext (h g x _ rfl)
theorem Equivariance.symm {e : G ≃* H} (h : Equivariance σ τ e)
    (a : Stable G σ) (b : Stable H τ) : Equivariance τ σ e.symm := by
  intro g x y hy
  have eq : y = rot b g x := ext hy
  have he : e.symm y = rot a g (e.symm x) := e.injective (by
    rw [e.apply_symm_apply,h.rot_eq a b,e.apply_symm_apply,eq])
  exact congrArg (fun z : G => z.val.val) he

def Cocy (W : Set Γ) (σ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G) :=
  ∀ g ∈ W, ∀ h ∈ W, (ρ (g*h)).val.val = (ρ g).val.val * act (σ g) (ρ h).val.val

def Ell (W : Set Γ) (σ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G) :=
  ∃ R : Finset G, ∀ b : G,
    (∀ g ∈ W, b.val.val * (ρ g).val.val = (ρ g).val.val * act (σ g) b.val.val) →
    ∃ a ∈ R, b*a⁻¹ ∈ Subgroup.center G ∧ ∀ g, act (σ g) (b*a⁻¹).val.val = (b*a⁻¹).val.val

theorem cocycle (W : Set Γ) (a : Stable G σ) (b : Stable H τ) (e : G ≃* H)
    (he : Equivariance σ τ e) (ρ : Γ → G) :
    Cocy W σ ρ ↔ Cocy W τ (e ∘ ρ) := by
  unfold Cocy
  refine forall_congr' fun g => imp_congr Iff.rfl (forall_congr' fun h => imp_congr Iff.rfl ?_)
  have eq : ρ (g*h) = ρ g * rot a g (ρ h) ↔
      e (ρ (g*h)) = e (ρ g) * rot b g (e (ρ h)) := by
    rw [←he.rot_eq a b,←map_mul,e.injective.eq_iff]
  exact ⟨fun t => congrArg (fun z : H => z.val.val) (eq.mp (ext t)),
    fun t => congrArg (fun z : G => z.val.val) (eq.mpr (ext t))⟩

theorem ellMap (W : Set Γ) (a : Stable G σ) (b : Stable H τ) (e : G ≃* H)
    (he : Equivariance σ τ e) (ρ : Γ → G) (h : Ell W σ ρ) : Ell W τ (e ∘ ρ) := by
  classical
  obtain ⟨R,hR⟩ := h
  refine ⟨R.image e,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy (g) (hg : g ∈ W) : y * ρ g = ρ g * rot a g y := by
    apply e.injective
    rw [map_mul,map_mul,he.rot_eq a b]
    exact ext (hx g hg)
  obtain ⟨z,hz,hc,hf⟩ := hR y (fun g hg => congrArg (fun t : G => t.val.val) (hy g hg))
  refine ⟨e z,Finset.mem_image_of_mem _ hz,?_⟩
  rw [←map_inv,←map_mul]
  constructor
  · rw [Subgroup.mem_center_iff] at hc ⊢
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [←map_mul,←map_mul,hc]
  intro g
  exact (he g _ _ (hf g).symm).symm

theorem elliptic (W : Set Γ) (a : Stable G σ) (b : Stable H τ) (e : G ≃* H)
    (he : Equivariance σ τ e) (ρ : Γ → G) : Ell W σ ρ ↔ Ell W τ (e ∘ ρ) := by
  refine ⟨ellMap W a b e he ρ,fun h => ?_⟩
  have eq : e.symm ∘ (e ∘ ρ) = ρ := funext fun _ => e.symm_apply_apply _
  rw [←eq]
  exact ellMap W b a e.symm (he.symm a b) _ h
#print axioms elliptic
end LiuGlobalTransfer.Dual
