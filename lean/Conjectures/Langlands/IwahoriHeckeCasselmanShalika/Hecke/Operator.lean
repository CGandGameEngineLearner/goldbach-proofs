
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Associativity
import Mathlib.RepresentationTheory.Basic

/-! The unnormalized action on fixed vectors of an arbitrary representation. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]
variable {V : Type*} [AddCommMonoid V] [Module R V] (ρ : Representation R G V)

def fixed (H : Subgroup G) : Submodule R V :=
  { carrier := {v | ∀ h ∈ H, ρ h v = v},
    zero_mem' := fun _ _ => map_zero _, add_mem' := fun {u v} hu hv h hh => by rw [map_add, hu h hh, hv h hh],
    smul_mem' := fun r v hv h hh => by rw [map_smul, hv h hh] }

theorem orbit_right (v : fixed ρ J) : RightInv J (fun x => ρ x v.val) := by
  intro x a ha
  simp only [map_mul, mul_apply_eq_comp, v.property a ha]

theorem orbit_fixed (f : Kernel R H J) (v : fixed ρ J) :
    weigh f.val (fun x => ρ x v.val) ∈ fixed ρ H := by
  intro a ha
  rw [map_weigh]
  simpa only [map_mul, mul_apply_eq_comp] using weigh_left f ha (orbit_right ρ v)

def operator : Kernel R H J →ₗ[R] fixed ρ J →ₗ[R] fixed ρ H where
  toFun f :=
    { toFun := fun v => ⟨_, orbit_fixed ρ f v⟩
      map_add' := fun v w => by
        apply Subtype.ext
        change weigh f.val (fun x => ρ x (v.val + w.val)) = _
        simp only [map_add, weigh_add]
        rfl
      map_smul' := fun r v => by
        apply Subtype.ext
        change weigh f.val (fun x => ρ x (r • v.val)) = _
        simp only [map_smul, weigh_smul]
        rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((Finsupp.linearCombination R
      (fun q : G ⧸ J => ρ q.out v.val)).map_add f.val g.val)
  map_smul' r f := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((Finsupp.linearCombination R
      (fun q : G ⧸ J => ρ q.out v.val)).map_smul r f.val)

theorem operator_apply (f : Kernel R H J) (v : fixed ρ J) :
    (operator ρ f v).val = weigh f.val (fun x => ρ x v.val) := rfl

theorem operator_reps (f : Kernel R H J) (v : fixed ρ J)
    (s : G ⧸ J → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    (operator ρ f v).val = ∑ q ∈ f.val.support, f.val q • ρ (s q) v.val :=
  weigh_reps _ (orbit_right ρ v) s hs

theorem operator_conv (f : Kernel R H J) (g : Kernel R J K) :
    operator ρ (conv f g) = (operator ρ f).comp (operator ρ g) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [LinearMap.comp_apply, operator_apply, operator_apply, operator_apply,
    weigh_conv f g (orbit_right ρ v)]
  simp only [map_weigh, map_mul, mul_apply_eq_comp]

theorem operator_unit (H : Subgroup G) :
    operator ρ (unitKernel R H) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [operator_apply, weigh_unit (orbit_right ρ v), map_one]
  rfl

open scoped Hecke

def action [IsHeckeTriple Δ H J] :
    HeckeCosetModule Δ H J R →ₗ[R] fixed ρ J →ₗ[R] fixed ρ H :=
  (operator ρ).comp expand

theorem action_basis [IsHeckeTriple Δ H J] (x : Δ) (v : fixed ρ J) :
    (action ρ (basisElt R H J x) v).val =
      ∑ q ∈ (pieces_finite H J x).toFinset, ρ q.out v.val :=
  weigh_basis (R := R) x (fun y => ρ y v.val)

end LFInfra.Hecke
