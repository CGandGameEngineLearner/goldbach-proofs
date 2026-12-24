import Conjectures.Bsd.ClosureDotPort01.Dot1PadNormalizedAnnihilator
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
noncomputable section
namespace DOT1.S1PadResidual
open Polynomial
open IsLocalRing
private theorem cpMemIff (p : ℕ) [Fact p.Prime] (x : PadicComplex p) :
    x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  change (PadicComplex.valued p).v x ≤ 1 ↔ ‖x‖ ≤ 1
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm
private theorem cpSmallIff (p : ℕ) [Fact p.Prime] (x : PadicComplex p) :
    (PadicComplex.valued p).v x < 1 ↔ ‖x‖ < 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_lt_one_iff (x := x)).symm
private def integerMap (p : ℕ) [Fact p.Prime] : PadicInt p →+* PadicComplexInt p := by
  let f := (algebraMap (Padic p) (PadicComplex p)).comp
    (PadicInt.Coe.ringHom (p := p))
  exact f.codRestrict (PadicComplexInt p).toSubring (fun z => by
    apply (cpMemIff p _).mpr
    change ‖algebraMap (Padic p) (PadicComplex p) (z : Padic p)‖ ≤ 1
    rw [show ‖algebraMap (Padic p) (PadicComplex p) (z : Padic p)‖ = ‖(z : Padic p)‖ from
      PadicComplex.norm_extends' p (z : Padic p), PadicInt.norm_coe]
    exact PadicInt.norm_le_one z)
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

private instance integerMapLocal (p : ℕ) [Fact p.Prime] : IsLocalHom (integerMap p) where
  map_nonunit z hz := by
    by_contra hn
    have hsmall : ‖((integerMap p z : PadicComplexInt p) : PadicComplex p)‖ < 1 := by
      change ‖algebraMap (Padic p) (PadicComplex p) (z : Padic p)‖ < 1
      rw [show ‖algebraMap (Padic p) (PadicComplex p) (z : Padic p)‖ = ‖(z : Padic p)‖ from
        PadicComplex.norm_extends' p (z : Padic p), PadicInt.norm_coe]
      exact PadicInt.not_isUnit_iff.mp hn
    have hv : (PadicComplex.valued p).v ((integerMap p z : PadicComplexInt p) : PadicComplex p) < 1 :=
      (cpSmallIff p ((integerMap p z : PadicComplexInt p) : PadicComplex p)).mpr hsmall
    have hmem : integerMap p z ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) :=
      small_mem_max p (integerMap p z) hv
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)) hz
def primeResidual (p : ℕ) [Fact p.Prime] :
    ZMod p →+* ResidueField (PadicComplexInt p) :=
  (ResidueField.map (integerMap p)).comp (PadicInt.residueField (p := p)).symm.toRingHom
private theorem primeResidual_comp (p : ℕ) [Fact p.Prime] :
    (primeResidual p).comp (PadicInt.toZMod (p := p)) =
      (residue (PadicComplexInt p)).comp (integerMap p) := by
  ext z
  change ResidueField.map (integerMap p) ((PadicInt.residueField (p := p)).symm
    (PadicInt.toZMod z)) = residue _ (integerMap p z)
  rw [PadicInt.toZMod_eq_residueField_comp_residue, RingHom.comp_apply]
  change ResidueField.map (integerMap p) ((PadicInt.residueField (p := p)).symm
    ((PadicInt.residueField (p := p)) (residue _ z))) = _
  rw [RingEquiv.symm_apply_apply, ResidueField.map_residue]
theorem residueAnnihilator (p : ℕ) [Fact p.Prime] (x : PadicComplexInt p)
    (hx : IsAlgebraic (Padic p) (x : PadicComplex p)) :
    ∃ Q : (ZMod p)[X], Q ≠ 0 ∧ Q.eval₂ (primeResidual p) (residue _ x) = 0 := by
  classical
  obtain ⟨F,i,hFi,hF⟩ := normalizedAnnihilator p (x : PadicComplex p) hx
  let G : (PadicInt p)[X] := F
  have hGi : G.coeff i = 1 := hFi
  have hG : G.eval₂ (integerMap p) x = 0 := by
    apply (PadicComplexInt p).subtype_injective
    rw [map_zero, Polynomial.hom_eval₂]
    exact hF
  have hR := congrArg (residue (PadicComplexInt p)) hG
  rw [map_zero, Polynomial.hom_eval₂] at hR
  refine ⟨G.map PadicInt.toZMod, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff i) hz
    simpa only [Polynomial.coeff_map, hGi, map_one, Polynomial.coeff_zero, one_ne_zero] using h
  · rw [Polynomial.eval₂_map, primeResidual_comp]
    exact hR
theorem residueIsAlgebraic (p : ℕ) [Fact p.Prime] (x : PadicComplexInt p)
    (hx : IsAlgebraic (Padic p) (x : PadicComplex p)) :
    letI := (primeResidual p).toAlgebra
    IsAlgebraic (ZMod p) (residue _ x) := by
  letI := (primeResidual p).toAlgebra
  exact residueAnnihilator p x hx
end DOT1.S1PadResidual
