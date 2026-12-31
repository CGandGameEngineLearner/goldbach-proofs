
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Torus


noncomputable section
namespace LFInfra.Excursion


namespace Torus
variable {K Γ : Type*} [Field K] [Group Γ] {r : ℕ}

abbrev Ops (K Γ : Type*) [Field K] [Group Γ] (r : ℕ) :=
  ∀ (I : Type) [Finite I], (coordinates K r).ring I → (I → Γ) → Module.End K K

def operators (E : ExcursionSystem (coordinates K r) Γ K) : Ops K Γ r := fun _ _ => E.S

/-- Scalar systems identified by all their operators, independent of presentations. -/
def Scalar (K Γ : Type*) [Field K] [Group Γ] (r : ℕ) :=
  ↥(Set.range (operators (K := K) (Γ := Γ) (r := r)))

namespace Scalar
variable (s : Scalar K Γ r)

def character : Character K Γ r :=
  let E := s.property.choose
  E.extract (ExcursionSystem.atOne.comp E.algebra.val)

lemma character_apply {I : Type} [Finite I] (f : (coordinates K r).ring I) (z : I → Γ) :
    s.character.atTuple z f = s.val I f z 1 := by
  change operators s.property.choose I f z 1 = _
  rw [s.property.choose_spec]

def fromHom (ρ : Γ →* T K r) : Scalar K Γ r :=
  ⟨operators (ExcursionSystem.ofParameter K ρ covered), _, rfl⟩

theorem fromHom_character (ρ : Γ →* T K r) :
    (fromHom ρ).character = Pseudo.parameter (coordinates K r) ρ := by
  apply Pseudo.ext
  funext I _ z
  apply AlgHom.ext
  intro f
  rw [character_apply]
  exact congrArg (fun P : Character K Γ r => P.atTuple z f) (ExcursionSystem.extract_parameter ρ covered)

theorem ext (t : Scalar K Γ r) (h : s.character = t.character) : s = t := by
  apply Subtype.ext
  funext I _ f z
  apply LinearMap.ext
  intro a
  have e : s.val I f z 1 = t.val I f z 1 := by rw [← character_apply, ← character_apply, h]
  simpa only [map_smul, smul_eq_mul, mul_one] using
    (show s.val I f z (a • (1 : K)) = t.val I f z (a • (1 : K)) by
      rw [map_smul, map_smul, e])

def classification : Scalar K Γ r ≃ (Γ →* T K r) where
  toFun s := equivalence s.character
  invFun := fromHom
  left_inv s := by
    apply ext
    rw [fromHom_character]
    exact equivalence.left_inv _
  right_inv ρ := by
    change equivalence (fromHom ρ).character = ρ
    rw [fromHom_character]
    exact equivalence.right_inv _

end Scalar
end Torus
end LFInfra.Excursion
