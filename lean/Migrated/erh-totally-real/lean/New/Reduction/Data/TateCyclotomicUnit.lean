import New.Derivatives.Vacuum.IntrinsicWeilObstructions
import Lib.CM.TateHalfTransfer

/-! # The Tate multiplier on the physical cyclotomic unit

Read the complex automorphism on the same copy of the algebraic numbers as
the Tate marks. Its action on the finite additive character determines the
physical cyclotomic unit modulo every rational integer. -/

noncomputable section
open NumberField
open scoped Classical
namespace New.CMType

/-- Restriction of the complex automorphism to the copy of Ω used to read the CM type. -/
def tateRestrict (σ : ℂ ≃+* ℂ) : Gal(Ω/ℚ) :=
  let _ := isComplexConj_cmConj.choose.toAlgebra
  σ.toRatAlgEquiv.restrictNormal Ω

theorem tateRestrict_commutes (σ : ℂ ≃+* ℂ) (x : Ω) :
    isComplexConj_cmConj.choose (tateRestrict σ x) = σ (isComplexConj_cmConj.choose x) := by
  let _ := isComplexConj_cmConj.choose.toAlgebra
  exact σ.toRatAlgEquiv.restrictNormal_commutes Ω x

/-- The finite cyclotomic character on Ω describes the action on every complex root of unity. -/
theorem pow_of_tateRestrict_cyclotomic (σ : ℂ ≃+* ℂ) (N d : ℕ) [NeZero N]
    (hd : (cyclotomicCharMod Ω N (tateRestrict σ)).val = d) {ζ : ℂ} (hζ : ζ^N = 1) :
    σ ζ = ζ^d := by
  obtain ⟨r,hr⟩ := HasEnoughRootsOfUnity.prim (M := Ω) (n := N)
  let j := isComplexConj_cmConj.choose
  have he : IsPrimitiveRoot (j r) N := hr.map_of_injective j.injective
  obtain ⟨k, _, hk⟩ := he.eq_pow_of_pow_eq_one hζ
  have hpow : tateRestrict σ r = r^d :=
    (cyclotomicCharMod_eq_iff (Ω := Ω) (N := N)).mp hd r hr.pow_eq_one
  have hσ : σ (j r) = (j r)^d := (tateRestrict_commutes σ r).symm.trans (by rw [hpow, map_pow])
  rw [← hk, map_pow, hσ, pow_right_comm]

/-- The unit of the actual Weil-data caller reduces modulo N to the residue of the
cyclotomic character, at every rational finite place. -/
theorem cyclotomicUnit_sub_mem (σ : ℂ ≃+* ℂ) (N d : ℕ) [NeZero N]
    (hd : (cyclotomicCharMod Ω N (tateRestrict σ)).val = d) :
    ∃ z ∈ Ô ℚ, (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val - (d : 𝔸f ℚ) = N * z := by
  let κ := (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val
  let n := (isUnit_natCast_finAdele (E := ℚ) (NeZero.ne N)).unit
  let z := n⁻¹.val * (κ - d)
  have hn : n.val = (N : 𝔸f ℚ) := rfl
  have hψ (u : 𝔸f ℚ) (hu : u ∈ Ô ℚ) : ψf ℚ (u * z) = 1 := by
    let t := u * n⁻¹.val
    have hnt : (N : 𝔸f ℚ) * t = u := by
      dsimp [t]; rw [← hn, mul_comm u, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hζ : (ψf ℚ t : ℂ)^N = 1 := by
      rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hnt, ψf_eq_one_of_mem hu, Circle.coe_one]
    have hh := (ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ ℚ t).symm.trans
      (pow_of_tateRestrict_cyclotomic σ N d hd hζ)
    rw [show finAdeleIncl ℚ ℚ κ = κ from adeleMap_id _] at hh
    have hψeq : ψf ℚ (t * κ) = ψf ℚ (t * (d : 𝔸f ℚ)) := by
      apply Subtype.ext
      rw [mul_comm t κ, mul_comm t, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]
      exact hh
    change ψf ℚ (u * (n⁻¹.val * (κ - d))) = 1
    rw [← mul_assoc, show u * n⁻¹.val = t from rfl, mul_sub, AddChar.map_sub_eq_div, hψeq, div_self']
  have hi := (forall_ψf_mul_eq_one_iff.mp hψ) _ (discr_mem_differentIdeal ℚ (𝓞 ℚ))
  have hz : z ∈ Ô ℚ := by simpa only [discr_rat, Int.cast_one, map_one, one_mul] using hi
  refine ⟨z, hz, ?_⟩
  change κ - d = N * (n⁻¹.val * (κ - d))
  rw [← hn, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end New.CMType
