import Mathlib
open Filter Topology
noncomputable section
namespace LiuAssembly.ProperLevi
variable {B Λ : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Group Λ]

/-- Representatives of a finite centralizer modulo the target center.
The representatives need only cover the centralizing elements. -/
def FiniteModuloCenter (D : Submonoid B) (ρ : Λ →* Bˣ) : Prop :=
  ∃ R : Set Bˣ, R.Finite ∧ ∀ g ∈ D, (∀ w, Commute (ρ w).val g) →
    ∃ r ∈ R, ∃ z : B, (∀ h ∈ D, Commute z h) ∧ g = r.val * z

theorem central_tangent (D : Submonoid B) (ρ : Λ →* Bˣ)
    (finite : FiniteModuloCenter D ρ) (x : B)
    (hex : ∀ t : ℂ, NormedSpace.exp (t • x) ∈ D)
    (fix : ∀ w, Commute (ρ w).val x) :
    ∀ h ∈ D, Commute x h := by
  intro h hh
  obtain ⟨R,hr,hR⟩ := finite
  let F : ℂ → B := fun t => NormedSpace.exp (t • x)
  have hd : HasDerivAt F x 0 := by
    simpa [F] using hasDerivAt_exp_smul_const x (0 : ℂ)
  let C := (fun r : Bˣ => r.val * h * (r⁻¹).val) '' R
  have hc : C.Finite := hr.image _
  have hconj (t : ℂ) : ∃ a ∈ C, F t * h = a * F t := by
    obtain ⟨r,hr',z,hz,e⟩ := hR (F t) (hex t) (fun w => ((fix w).smul_right t).exp_right)
    refine ⟨_,⟨r,hr',rfl⟩,?_⟩
    rw [e,mul_assoc r.val z,(hz h hh).eq,← mul_assoc _ r.val z,
      mul_assoc (r.val * h),show (r⁻¹).val * r.val = 1 from r.inv_val,mul_one,mul_assoc]
  have avoid : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a ∈ C \ {h}, F t * h ≠ a * F t := by
    apply (eventually_all_finite (show (C \ {h}).Finite from hc.sdiff)).mpr
    intro a ha
    have hne : F 0 * h ≠ a * F 0 := by
      have : a ≠ h := ha.2
      simpa [F] using this.symm
    have hn := ((hd.continuousAt.mul_const h).sub (hd.continuousAt.const_mul a)).eventually_ne
      (sub_ne_zero.mpr hne)
    exact hn.mono fun _ hl => sub_ne_zero.mp hl
  have eq : (fun t => F t * h) =ᶠ[𝓝 (0 : ℂ)] (fun t => h * F t) := by
    filter_upwards [avoid] with t ht
    obtain ⟨a,ha,e⟩ := hconj t
    by_cases h' : a = h
    · exact h' ▸ e
    exact (ht a ⟨ha,h'⟩ e).elim
  exact (hd.mul_const h).unique ((hd.const_mul h).congr_of_eventuallyEq eq)
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.central_tangent
