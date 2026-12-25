import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionHilbertFunction

open MvPolynomial ChartRanks Conjectures.CenterManuscripts.ModelProjectionEquation

noncomputable section
namespace NodalCollision

variable {cd : CurveData}

def grad (u : Y cd) (a : AList) (i : Fin 2) : cd.L :=
  aeval ![u.val.1,u.val.2] (pderiv i (fE cd.L a))

def Smooth (u : Y cd) : Prop := ∃ i, grad u cd.l i ≠ 0

def tan (u : Y cd) (a : AList) : cd.L :=
  grad u cd.l 1 * grad u a 0 - grad u cd.l 0 * grad u a 1

def velocity (u : Y cd) (j : Fin cd.n → Fin cd.m) : cd.L :=
  ∑ i, scalar cd (j i) * ((tan u (cd.r i) * val cd cd.D u.val -
      val cd (cd.r i) u.val * tan u cd.D) / val cd cd.D u.val ^ 2)

abbrev velY (u : Y cd) := velocity u (Fin.castAdd cd.n)
abbrev velZ (u : Y cd) := velocity u (Fin.natAdd cd.n)

open KaehlerDifferential

theorem vary_aux {ι L : Type} [Field L] [CharZero L]
    [Algebra (MvPolynomial ι ℚ) L] [Algebra.FormallyEtale (MvPolynomial ι ℚ) L]
    (e : ι → L) :
    ∃ d : Derivation ℚ L L, ∀ i, d (algebraMap (MvPolynomial ι ℚ) L (X i)) = e i := by
  let R := MvPolynomial ι ℚ
  let d₀ : Derivation ℚ R L := MvPolynomial.mkDerivation ℚ e
  let l := d₀.liftKaehlerDifferential.liftBaseChange L
  let τ := tensorKaehlerEquivOfFormallyEtale ℚ R L
  refine ⟨(l ∘ₗ τ.symm.toLinearMap).compDer (D ℚ L), fun i => ?_⟩
  change l (τ.symm (D ℚ L (algebraMap R L (X i)))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]
  exact MvPolynomial.mkDerivation_X ℚ e i

theorem vary (cd : CurveData) (e : Fin cd.m → cd.L) :
    ∃ d : Derivation ℚ cd.L cd.L, ∀ i, d (scalar cd i) = e i := by
  let : Algebra.FormallyEtale cd.R cd.F :=
    .of_isLocalization (nonZeroDivisors cd.R)
  let : Algebra.FormallyEtale cd.F cd.L := .of_isSeparable cd.F cd.L
  let : Algebra.FormallyEtale cd.R cd.L := .comp cd.R cd.F cd.L
  obtain ⟨d,hd⟩ := vary_aux e
  exact ⟨d, fun i => (congrArg d (IsScalarTower.algebraMap_apply cd.R cd.F cd.L (X i)).symm).trans (hd i)⟩

end NodalCollision
