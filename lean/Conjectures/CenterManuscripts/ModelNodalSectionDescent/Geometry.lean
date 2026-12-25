import Mathlib
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Differential
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Branches

/- The centre at a double fibre is adapted from sariabell,
ModelGenericSingularLifts, commit eb74bfe74. The transfer of values
uses ChartRanks from ModelProjectionHilbertFunction. -/

open MvPolynomial IntermediateField Curve ChartRanks
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelGenericSingularLifts
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

noncomputable section
namespace NodalPlaces

local instance primeL (cd : CurveData) :
    (Ideal.span {fE cd.L cd.l}).IsPrime := planeCoord_isPrime cd.fL_irred

variable {cd : CurveData}

private lemma agrees_fibre {u : Y cd} {P : Place cd.L (PF cd)}
    (hx : P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1)
    (hy : P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2)
    {H : PF cd} {h : Y cd → cd.L} (hm : Agrees cd H h) :
    P ∈ fibre cd.L H (h u) := by
  obtain ⟨j,p,eg,ep⟩ := hm
  have base (q : ChartRanks.Poly cd.L) :
      P ∈ fibre cd.L (generic cd q) (points cd q u) := by
    rw [at_point,aeval_eq_eval]
    exact Place.aeval_mem_fibre (Fin.forall_fin_two.mpr ⟨hx,hy⟩) _
  have hd : points cd (fE cd.L cd.D) u ≠ 0 := by
    rw [points_val]
    exact u.property.2
  have hg : generic cd (fE cd.L cd.D) ≠ 0 := cd.evalC_D_ne_zero cd.L cd.fL_irred
  have hf := mul_mem_fibre (base p)
    (inv_mem_fibre (pow_mem_fibre (base (fE cd.L cd.D)) j) (pow_ne_zero j hd))
  rw [← eg,← ep,Pi.mul_apply,Pi.pow_apply,mul_inv_cancel_right₀ (pow_ne_zero j hg),
    mul_inv_cancel_right₀ (pow_ne_zero j hd)] at hf
  exact hf

lemma proj_fibre {u : Y cd} {P : Place cd.L (PF cd)}
    (hx : P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1)
    (hy : P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2) :
    P ∈ fibre cd.L cd.genYL (xy cd 0 u) ∧ P ∈ fibre cd.L cd.genZL (xy cd 1 u) :=
  ⟨agrees_fibre hx hy (pair_match cd 0),agrees_fibre hx hy (pair_match cd 1)⟩

lemma source_equation {a b : cd.L} {P : Place cd.L (PF cd)}
    (hx : P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) a)
    (hy : P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) b) :
    aeval ![a,b] (fE cd.L cd.l) = 0 := by
  have hx' : P ∈ fibre cd.L (generic cd (fE cd.L cd.l)) (eval ![a,b] (fE cd.L cd.l)) :=
    Place.aeval_mem_fibre (Fin.forall_fin_two.mpr ⟨hx,hy⟩) _
  have e : generic cd (fE cd.L cd.l) = 0 :=
    (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
  rw [e] at hx'
  rw [aeval_eq_eval]
  exact fibre.unique hx' (by simp [mem_fibre])

lemma lift_unique {u : Y cd} {P Q : Place cd.L (PF cd)}
    (hs : NodalCollision.Smooth u)
    (hx : P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1)
    (hy : P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2)
    (hx' : Q ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1)
    (hy' : Q ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2) : P = Q := by
  let _ : IsFunctionField cd.L (PF cd) := planeFunc_isFunctionField cd cd.fL_irred
  have hg : generic cd (fE cd.L cd.l) = 0 :=
    (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
  refine unique_place_of_smooth_point hg (planeFunc_adjoin_eq_top cd cd.fL_irred)
    (source_equation hx hy) ?_ hx hy hx' hy'
  obtain ⟨i,hi⟩ := hs
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

private lemma coord_fibres {P : Place cd.L (PF cd)}
    (reg : ∀ i : Fin cd.n, P.1 (cd.sig cd.L cd.fL_irred i) ≤ 1) :
    P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) (P.value (cd.coordX cd.L cd.fL_irred)) ∧
    P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) (P.value (cd.coordY cd.L cd.fL_irred)) := by
  let _ : IsFunctionField cd.L (PF cd) := planeFunc_isFunctionField cd cd.fL_irred
  rw [← cd.sig_ix cd.L cd.fL_irred,← cd.sig_iy cd.L cd.fL_irred]
  exact ⟨P.mem_fibre_value P.deg_eq_one (reg _),P.mem_fibre_value P.deg_eq_one (reg _)⟩

set_option maxHeartbeats 1000000 in
theorem lift_smooth (hl : one cd.l) {a b : cd.L} {P Q : Place cd.L (PF cd)}
    (hne : P ≠ Q) (hy : P ∈ fibre cd.L cd.genYL a) (hz : P ∈ fibre cd.L cd.genZL b)
    (hy' : Q ∈ fibre cd.L cd.genYL a) (hz' : Q ∈ fibre cd.L cd.genZL b) :
    ∃ u : Y cd, NodalCollision.Smooth u ∧
      P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1 ∧
      P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2 ∧
      xy cd 0 u = a ∧ xy cd 1 u = b := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ : IsFunctionField cd.L (PF cd) := planeFunc_isFunctionField cd cd.fL_irred
  have preg := place_regular_on_sig cd P (fibre.valuation_le_one hy)
  have qreg := place_regular_on_sig cd Q (fibre.valuation_le_one hy')
  obtain ⟨px,py⟩ := coord_fibres preg
  obtain ⟨qx,qy⟩ := coord_fibres qreg
  have hc := source_equation px py
  have hk := no_K_point_of_two_places cd (linearSysK_separates cd hl).1 P Q _ _ _ _
    hne preg qreg hy hz hy' hz' px py qx qy (source_equation qx qy)
  obtain ⟨hd,hs⟩ := notK_good cd _ _ hc hk
  let v := (P.value (cd.coordX cd.L cd.fL_irred),P.value (cd.coordY cd.L cd.fL_irred))
  let u : Y cd := ⟨v,(extK cd cd.l v).symm.trans hc,
    fun e => hd ((extK cd cd.D v).trans e)⟩
  obtain ⟨fy,fz⟩ := proj_fibre (u := u) px py
  refine ⟨u,?_,px,py,fibre.unique fy hy,fibre.unique fz hz⟩
  rcases hs with h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

end NodalPlaces
