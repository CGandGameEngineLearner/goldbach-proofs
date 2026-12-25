import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionHilbertFunction
import Conjectures.CenterManuscripts.ModelGenericSingularLifts.IdentifyEq

noncomputable section
open ChartRanks MvPolynomial IntermediateField
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelGenericSingularLifts

namespace NodalPlaces

local instance primeL (c : CurveData) :
    (Ideal.span {fE c.L c.l}).IsPrime := planeCoord_isPrime c.fL_irred
local instance primeF (c : CurveData) :
    (Ideal.span {fE c.F c.l}).IsPrime := planeCoord_isPrime c.fF_irred

variable (cd : CurveData)

lemma projection_degree :
    Module.finrank cd.L⟮cd.genYL⟯ (PF cd) = cd.n ∧
    cd.L⟮cd.genYL,cd.genZL⟯ = ⊤ := by
  obtain ⟨hi,hdeg⟩ := cd.genYZ_minpoly_deg_L
  obtain ⟨hf,hle⟩ := cd.finrank_le_n cd.L cd.fL_irred cd.genYL_mem_W1 cd.genYL_transcendental
  have he := (IntermediateField.adjoin.finrank hi).trans hdeg
  have ht : cd.L⟮cd.genYL,cd.genZL⟯ = ⊤ :=
    adjoin_pair_eq_top_of_finrank_le cd.genYL cd.genZL (hle.trans he.ge)
  exact ⟨(finrank_adjoin_eq_of_adjoin_pair_top cd.genYL cd.genZL ht).symm.trans he,ht⟩

lemma nonconstant_y (a : cd.L) : cd.genYL - algebraMap cd.L (PF cd) a ≠ 0 := by
  intro h
  apply cd.genYL_transcendental
  rw [sub_eq_zero.mp h]
  apply isAlgebraic_algebraMap

lemma nonconstant_z (a : cd.L) : cd.genZL - algebraMap cd.L (PF cd) a ≠ 0 := by
  intro h
  have e : (minpoly cd.L⟮cd.genYL⟯ cd.genZL).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr
      ⟨algebraMap cd.L cd.L⟮cd.genYL⟯ a, (sub_eq_zero.mp h).symm⟩
  rw [cd.genYZ_minpoly_deg_L.2] at e
  have := ChartRanks.degree_ge cd
  omega

def eqL (g : MvPolynomial (Fin 2) cd.R) : ChartRanks.Poly cd.L :=
  MvPolynomial.map (algebraMap cd.F cd.L) (MvPolynomial.map (algebraMap cd.R cd.F) g)

lemma projection_eq (g : MvPolynomial (Fin 2) cd.R)
    (hg : ∀ (x : Fin cd.m → ℚ) (u : cd.V),
      let y := ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u
      let z := ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u
      aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) :
    aeval ![cd.genYL,cd.genZL] (eqL cd g) = 0 := by
  have e := aeval_genYZ_of_specializations cd g hg
  rw [eqL,← algHom_aeval_map (E₂:=cd.L) (liftMap cd) (fun a => (liftMap cd).commutes a)
    cd.genY cd.genZ cd.genYL cd.genZL rfl rfl,e,map_zero]

end NodalPlaces
