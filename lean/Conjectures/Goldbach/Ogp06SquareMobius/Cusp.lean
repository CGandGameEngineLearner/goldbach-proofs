import Conjectures.Goldbach.Ogp06SquareMobius.Roots
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M18

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Cusp.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The hypotheses on the Fourier series give a genuine holomorphic cusp form
at level Γ₁(N) with the specified character. -/
noncomputable section
namespace OGP.Form
open UpperHalfPlane CongruenceSubgroup ModularForm
open RamanujanPeterssonNebentypus
open scoped MatrixGroups ModularForm
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  (f : Form N k χ a)

theorem slash_energy (g : SL(2, ℤ)) (z : ℍ) :
    ‖(waveFun a ∣[(k:ℤ)] g) z‖^2 * z.im^k = energy k a (g • z) := by
  rw [SL_slash_apply,zpow_neg,zpow_natCast,norm_mul,norm_inv,norm_pow,
    energy,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,
    div_pow,mul_pow,inv_pow,← pow_mul,mul_comm k,pow_mul]
  rw [div_eq_mul_inv]
  ring

include f in
theorem vanishes (g : SL(2, ℤ)) : IsZeroAtImInfty (waveFun a ∣[(k:ℤ)] g) := by
  obtain ⟨B,b,t⟩ := f.wave.bounded_energy
  rw [isZeroAtImInfty_iff]
  intro ε u
  refine ⟨max 1 (B/ε^2),fun z h => ?_⟩
  have x : 1 ≤ z.im := (le_max_left _ _).trans h
  have y : B / ε^2 ≤ z.im^k := ((le_max_right _ _).trans h).trans
    (le_self_pow₀ x (by have := f.weight;omega))
  have w := t (g • z)
  rw [← slash_energy] at w
  apply le_of_sq_le_sq _ u.le
  exact le_of_mul_le_mul_right (w.trans ((div_le_iff₀' (by positivity)).mp y))
    (pow_pos z.im_pos k)

include f in
theorem slash_char (g : SL(2, ℤ)) (e : g ∈ Gamma0 N) :
    waveFun a ∣[(k:ℤ)] g = χ ((g 1 1:ℤ):ZMod N) • waveFun a := by
  have d := g.property
  rw [Matrix.det_fin_two] at d
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma0_mem.mp e)
  funext z
  have h := f.modular _ _ _ _ d v z z.im_pos
  have w : waveFun a (g • z) = χ ((g 1 1:ℤ):ZMod N) * (denom g z)^k * waveFun a z := by
    rw [waveFun,coe_specialLinearGroup_apply,waveFun]
    simp only [algebraMap_int_eq,Int.coe_castRingHom,Complex.ofReal_intCast]
    rw [h]
    have l : denom g z = ((g 1 0:ℤ):ℂ)*z + ((g 1 1:ℤ):ℂ) := by
      change (↑((g 1 0:ℤ):ℝ):ℂ)*z + (↑((g 1 1:ℤ):ℝ):ℂ) = _
      simp only [Complex.ofReal_intCast]
    rw [l]
  rw [SL_slash_apply,w,zpow_neg,zpow_natCast,Pi.smul_apply,smul_eq_mul]
  field_simp [denom_ne_zero g z]

def cusp (f : Form N k χ a) : CuspForm (Gamma1 N) (k:ℤ) where
  toFun := waveFun a
  holo' := f.wave.holo
  slash_action_eq' := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨_,d,u⟩ := (Gamma1_mem _ _).mp hg
    change waveFun a ∣[(k:ℤ)] g = waveFun a
    rw [f.slash_char g (Gamma0_mem.mpr u),d,map_one,one_smul]
  zero_at_cusps' := by
    intro c hc
    apply (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (by
      rintro _ ⟨g,_,rfl⟩
      exact ⟨g,rfl⟩))).mpr
    exact fun g _ => f.vanishes g

def neb (f : Form N k χ a) : NebentypusCuspForm N (k:ℤ) χ :=
  ⟨f.cusp,fun g h => f.slash_char g h⟩

theorem coeff (n : ℕ) : coeffχ f.neb n = a n := (f.wave.coeff n).symm

theorem eigen {p : ℕ} (hp : p.Prime) : IsHeckeEigenformAtχ f.neb p (a p) := by
  intro n
  simp only [f.coeff]
  have q : ((k:ℤ)-1) = (↑(k-1:ℕ):ℤ) := by have := f.weight;omega
  rw [q,zpow_natCast]
  rcases Nat.eq_zero_or_pos n with l|l
  · simp [l,f.zero]
  exact (f.at_prime hp l).symm
end OGP.Form
