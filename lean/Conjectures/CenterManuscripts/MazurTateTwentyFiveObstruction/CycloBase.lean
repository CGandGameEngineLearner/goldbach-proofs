import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuinticForm

/- Arithmetic of the fifth cyclotomic field for the two quartic forms.
   The cyclotomic reduction is suggested by C. Liu, Perfect Powers in
   Homogeneous Prime Cyclotomic Forms, Section 10, version 2612.06079v1.
   Here it will suffice to distinguish the unit classes modulo five.
   The implementations and local calculations are independent. -/
namespace M25.Cyclo
open NumberField IsCyclotomicExtension
noncomputable section

abbrev L := CyclotomicField 5 ℚ
instance cyclo5 : IsCyclotomicExtension {5} ℚ L := CyclotomicField.isCyclotomicExtension 5 ℚ
abbrev O := 𝓞 L
def ξ : O := (zeta_spec 5 ℚ L).toInteger
theorem prim : IsPrimitiveRoot ξ 5 := (zeta_spec 5 ℚ L).toInteger_isPrimitiveRoot
theorem fifth : ξ^5 = 1 := prim.pow_eq_one
theorem geom : 1+ξ+ξ^2+ξ^3+ξ^4 = 0 := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add, pow_one]
    using prim.geom_sum_eq_zero (by decide : 1 < 5)

def rootU : Oˣ := ⟨ξ,ξ^4,by rw [← pow_succ',fifth],by rw [← pow_succ,fifth]⟩
def plusU : Oˣ := ⟨1+ξ,-ξ-ξ^3,by linear_combination -geom,by linear_combination -geom⟩

def basis : Module.Basis (Fin 4) ℤ O :=
  (zeta_spec 5 ℚ L).integralPowerBasis.basis.reindex
    (finCongr (show (zeta_spec 5 ℚ L).integralPowerBasis.dim = 4 by
      rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime (by decide : Nat.Prime 5)]))

theorem basis_val (i : Fin 4) : basis i = ξ^i.val := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

def lin (a b c d : ℤ) : O := a + b*ξ + c*ξ^2 + d*ξ^3

theorem lin_sum (f : Fin 4 → ℤ) :
    ∑ j : Fin 4, f j • basis j = lin (f 0) (f 1) (f 2) (f 3) := by
  simp [Fin.sum_univ_succ, basis_val, zsmul_eq_mul, lin, add_assoc]

theorem gen (w : O) : ∃ a b c d : ℤ, w = lin a b c d := by
  let f : Fin 4 → ℤ := fun n => basis.repr w n
  exact ⟨f 0, f 1, f 2, f 3, (basis.sum_repr w).symm.trans (lin_sum f)⟩

theorem lin_zero {a b c d : ℤ} (h : lin a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let f : Fin 4 → ℤ := ![a,b,c,d]
  have h0 : ∑ j, f j • basis j = 0 := (lin_sum f).trans h
  have hf : ∀ j, f j = 0 :=
    Fintype.linearIndependent_iff.mp basis.linearIndependent f h0
  exact ⟨hf 0,hf 1,hf 2,hf 3⟩

theorem lin_dvd {a b c d : ℤ} (h : (5:O) ∣ lin a b c d) :
    5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨r,s,t,u,rfl⟩ := gen v
  have hh : lin (a-5*r) (b-5*s) (c-5*t) (d-5*u) = 0 := by
    unfold lin at *
    push_cast
    linear_combination hv
  obtain ⟨ha,hb,hc,hd⟩ := lin_zero hh
  exact ⟨⟨_,sub_eq_zero.mp ha⟩,⟨_,sub_eq_zero.mp hb⟩,⟨_,sub_eq_zero.mp hc⟩,⟨_,sub_eq_zero.mp hd⟩⟩

end
end M25.Cyclo
