-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Adelic.CuspSpace

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup Matrix
open scoped MatrixGroups NNReal Pointwise

variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ}

def atReal : GL (Fin 2) (𝔸 ℓ) →* GL (Fin 2) ℝ := GeneralLinearGroup.map (RingHom.fst _ _)

scoped instance : MulAction (G ℓ) ℍ := .compHom ℍ (M := Equiv.Perm ℍ) (N := G ℓ) <|
  QuotientGroup.lift _ ((MulAction.toPermHom _ ℍ).comp (atReal.comp (AdelicGLRationalDet ℓ).subtype)) fun g (m : g.1 ∈ Subgroup.center _) => by
    obtain ⟨u, e⟩ := GeneralLinearGroup.center_eq_range_scalar.le m
    ext1 z
    simp [← e, atReal, GeneralLinearGroup.map_scalar]

theorem cls_smul (g : AdelicGLRationalDet ℓ) (z : ℍ) : cls g • z = atReal g.1 • z := rfl

@[simp] theorem real_smul (r) (z : ℍ) : real (ℓ := ℓ) r • z = r • z := congrArg (· • z) (Units.ext rfl : atReal _ = SpecialLinearGroup.mapGL ℝ r)

@[simp] theorem fin_smul (u) (z : ℍ) : fin (ℓ := ℓ) u • z = z := (congrArg (· • z) (Units.ext rfl : atReal (slToAdelicGL (pairSL (1, u))).1 = 1)).trans (one_smul _ _)

@[simp] theorem int_smul (γ : SL(2, ℤ)) (z : ℍ) : rat (intSLToRationalGL (ℓ := ℓ) γ) • z = γ • z := by rw [rat_int, mul_smul, fin_smul, real_smul]; rfl

scoped instance : ContinuousSMul (G ℓ) ℍ := ⟨(isOpenQuotientMap_cls.prodMap .id).continuous_comp_iff.1 <|
  have : Continuous (atReal (ℓ := ℓ)) := Units.continuous_map (continuous_id.matrix_map continuous_fst)
  show Continuous fun p : AdelicGLRationalDet ℓ × ℍ => atReal p.1.1 • p.2 by fun_prop⟩

variable (ℓ M) in
def part : Subgroup (G ℓ) where
  carrier := {g | ∃ r, ∃ u ∈ level ℓ 1 M, real r * u = g}
  one_mem' := ⟨1, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨r, u, a, rfl⟩ ⟨s, v, b, rfl⟩
    exact ⟨r * s, u * v, mul_mem a b, by rw [map_mul, (commute_real_level a s).mul_mul_mul_comm]⟩
  inv_mem' := by rintro _ ⟨r, u, a, rfl⟩; exact ⟨r⁻¹, u⁻¹, inv_mem a, by rw [map_inv, (commute_real_level a r).mul_inv]⟩

theorem real_mem (r) : real r ∈ part ℓ M := ⟨r, 1, one_mem _, mul_one _⟩

omit [Fact ℓ.Prime] in
theorem ne_zero (n : ¬ℓ ∣ M) : M ≠ 0 := by rintro rfl; simp at n

theorem mem_Gamma0 {γ : SL(2, ℤ)} : γ ∈ Gamma0 M ↔ (M : ℤ) ∣ γ 1 0 := by rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

end Maass.Automorphic.Lift
