import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Cubic
import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Marked

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Fibre.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open WeierstrassCurve RamanujanPetersson
namespace OgpMobiusProof

/-! Complete the square and identify the trace of the elliptic fibre. -/
noncomputable section
namespace OGP.Geo
open Polynomial WeierstrassCurve RamanujanPetersson RamanujanPeterssonGeneral
  Dw Finset

variable {F : Type} [Field F] {s : F}

def squareChange (s : F) (h : (2:F) ≠ 0) : VariableChange F :=
  ⟨(Units.mk0 2 h)⁻¹,0,-s/2,-(s-1)/2⟩

theorem change_formula (s : F) (h : (2:F) ≠ 0) :
    squareChange s h • curve s =
    (⟨0,atS s qa,0,atS s qb,atS s qc⟩ : WeierstrassCurve F) := by
  ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,squareChange,inv_inv,Units.val_mk0,curve,tnf,
    qa,qb,qc,map_pow,map_mul,map_add,map_sub,map_ofNat,map_one,atS_X] <;>
    field_simp <;> ring

variable [Fintype F] [DecidableEq F]

theorem trace_at (e : 2 < ringChar F) (h : (curve s).Δ ≠ 0) :
    Dw.trace s fibre = traceFrob (curve s) := by
  have t : (2:F) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,CharP.cast_eq_zero_iff F (ringChar F)]
    exact fun d => e.not_ge (Nat.le_of_dvd (by decide) d)
  let C := squareChange s t
  haveI := elliptic h
  rw [← traceFrob_variableChange (curve s) C, traceFrob_eq_neg_sum e.ne' _ _ _]
  · change _ = -∑ x : F, quadraticChar F (x ^ 3 + (squareChange s t • curve s).a₂ * x ^ 2 +
      (squareChange s t • curve s).a₄ * x + (squareChange s t • curve s).a₆)
    rw [change_formula]
    simp only [Dw.trace,fibre,Rows.cubic,map_add,map_mul,map_pow,atXY_X,atXY_C]
  · rw [change_formula]
  rw [change_formula]

theorem labelled_exists {M : ℕ} (m : 0 < M) :
    ∃ (Z : Pencil) (a : ℤ), Models Z a (cover M) (exclude M) fibre disc :=
  build _ _ _ _ disc_ne (cover_monic _) (cover_regular _ m) fibre_monic fibre_regular fibre_degree

theorem good_at {M : ℕ} {Z : Pencil} {a : ℤ}
    (g : Models Z a (cover M) (exclude M) fibre disc)
    (e : 2 < ringChar F) (h : atS s Z.R ≠ 0) :
    (curve (s+a)).Δ ≠ 0 ∧ nroots s Z.Y.P = marked (cover M) (exclude M) (s+a) ∧
      Dw.trace s Z.E.P = traceFrob (curve (s+a)) := by
  obtain ⟨u,v,w⟩ := g s h
  rw [disc_at,atS_X] at u
  exact ⟨u,v,w.trans (trace_at e u)⟩
end OGP.Geo
