import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
open OAI.NumberTheory.RankCircuits NumberField
namespace Dot1Sha.IntegralTable
variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} [Fact p.val.Prime]
theorem evaluation_integral (v : FinEmb K p) (z : RingOfIntegers K) :
    v (z : K) ∈ (PadicComplexInt p.val).toSubring := by
  let R := ↥(PadicComplexInt p.val)
  have hz : IsIntegral ℤ (z : K) := z.isIntegral_coe
  have hv : IsIntegral R (v (z : K)) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom R) v (RingHom.ext_int _ _) hz
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff.mp hv)
  change ((r : R) : Cp p) = v (z : K) at hr
  rw [← hr]
  exact r.property
noncomputable def table {d : ℕ} (ν : Fin d ≃ FinEmb K p) :
    RingOfIntegers K →+* (Fin d → ↥(PadicComplexInt p.val)) :=
  RingHom.pi (fun i => ((ν i).comp (algebraMap (RingOfIntegers K) K)).codRestrict
    (PadicComplexInt p.val).toSubring (fun z => evaluation_integral (ν i) z))
theorem table_apply {d : ℕ} (ν : Fin d ≃ FinEmb K p)
    (z : RingOfIntegers K) (i : Fin d) :
    (table ν z i : Cp p) = ν i (z : K) := rfl
theorem cpIntResidue_closed (p : Nat.Primes) [Fact p.val.Prime] :
    IsAlgClosed (IsLocalRing.ResidueField ↥(PadicComplexInt p.val)) := by
  let R := ↥(PadicComplexInt p.val)
  let C := Cp p
  change IsAlgClosed (IsLocalRing.ResidueField R)
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  have hl := Polynomial.mem_lifts_of_surjective (f := IsLocalRing.residue R)
    (IsLocalRing.residue_surjective (R := R)) f
  obtain ⟨q, hq, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hf
  have hqn : q.degree ≠ 0 := by
    rw [hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  have hinj : Function.Injective (algebraMap R C) := Subtype.val_injective
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap R C) hinj q hqn
  have hxint : IsIntegral R x := ⟨q, hmon, hx⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxint
  have hqr : q.eval r = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply, hr]
    exact hx
  refine ⟨IsLocalRing.residue R r, ?_⟩
  rw [← hq, Polynomial.eval_map_apply, hqr, map_zero]

private theorem small_mem_max (p : ℕ) [Fact p.Prime] (z : PadicComplexInt p)
    (hz : (PadicComplex.valued p).v (z : PadicComplex p) < 1) :
    z ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
  apply (IsLocalRing.mem_maximalIdeal _).mpr
  apply mem_nonunits_iff.mpr
  intro hu
  obtain ⟨u,rfl⟩ := hu
  have hi : (PadicComplex.valued p).v (((↑u⁻¹ : PadicComplexInt p) : PadicComplex p)) ≤ 1 :=
    (↑u⁻¹ : PadicComplexInt p).property
  have hm : (PadicComplex.valued p).v ((↑u : PadicComplexInt p) : PadicComplex p) *
      (PadicComplex.valued p).v (((↑u⁻¹ : PadicComplexInt p) : PadicComplex p)) = 1 := by
    rw [← map_mul, ← Subring.coe_mul]
    simp
  have hh : (PadicComplex.valued p).v ((↑u : PadicComplexInt p) : PadicComplex p) *
      (PadicComplex.valued p).v (((↑u⁻¹ : PadicComplexInt p) : PadicComplex p)) ≤
      (PadicComplex.valued p).v ((↑u : PadicComplexInt p) : PadicComplex p) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (by positivity)
  have hlt := hh.trans_lt hz
  rw [hm] at hlt
  exact (lt_irrefl _) hlt

theorem cpInt_prime_mem (p : Nat.Primes) [Fact p.val.Prime] :
    (p.val : ↥(PadicComplexInt p.val)) ∈
      IsLocalRing.maximalIdeal ↥(PadicComplexInt p.val) := by
  apply small_mem_max p.val
  change Valued.v ((p.val : ↥(PadicComplexInt p.val)) : Cp p) < 1
  rw [show ((p.val : ↥(PadicComplexInt p.val)) : Cp p) = (p.val : Cp p) from
      map_natCast (algebraMap ↥(PadicComplexInt p.val) (Cp p)) p.val,
    PadicComplex.valuation_p]
  have hp : (1 : NNReal) < (p.val : NNReal) := by exact_mod_cast p.property.one_lt
  simpa only [div_one] using
    one_div_lt_one_div_of_lt (by norm_num : (0 : NNReal) < 1) hp
end Dot1Sha.IntegralTable
