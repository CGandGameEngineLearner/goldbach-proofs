import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

/-!
Proof of `Conjectures.Bsd.UpperAirBudgetV1.Chamber.AbChamberFlats`
(`L-bsd-upper-ab-chamber-flats`).

Adapted from `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`lean/OAI/NumberTheory/RankCircuits/Assembly/Flats.lean`), Apache-2.0.
Changes: standalone plain-Mathlib proof targeting
`Conjectures.Bsd.UpperAirBudgetV1.Chamber.AbChamberFlats`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAbChamberFlatsProof

open Real
open scoped Matrix
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Assembly
open OAI.NumberTheory.RankCircuits.Assembly.Param
open Conjectures.Bsd.UpperAirBudgetV1.Chamber

private lemma sum_two {i j : Fin 2} (h : i ≠ j) (f : Fin 2 → ℝ) :
    ∑ k, f k = f i + f j := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · contradiction
  · rfl
  · exact add_comm _ _
  · contradiction

private lemma kill {g : GL (Fin 2) ℝ} {i j : Fin 2} (h : i ≠ j) (hj : g.val j 1 = 0) :
    ∃ a b θ, ∀ v : Fin 2 → ℝ,
      SPD.flat g v = SPD.hv (a + v j) (b + v i) θ := by
  let o := SPD.flat g 0
  refine ⟨o.logH, o.logV, o.theta, fun v => ?_⟩
  have entry (v : Fin 2 → ℝ) (k : Fin 2) :
      (SPD.flat g v).mat k 1 = g.val i k * exp (v i) * g.val i 1 := by
    rw [SPD.flat, SPD.mat_pull, SPD.mat_diagE, Matrix.mul_apply, sum_two h]
    simp [hj]
  have hv : (SPD.flat g v).logV = o.logV + v i := by
    apply exp_injective
    rw [exp_add, SPD.exp_logV, SPD.exp_logV, entry, entry]
    simp only [o, Pi.zero_apply, exp_zero, mul_one]
    ring
  have hh : (SPD.flat g v).logH = o.logH + v j := by
    rw [SPD.logH, SPD.logH, hv, SPD.logdet_flat, SPD.logdet_flat, sum_two h]
    simp only [o, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    ring
  have ht : (SPD.flat g v).theta = o.theta := by
    rw [SPD.theta, SPD.theta, div_eq_div_iff (SPD.posDef _).diag_pos.ne'
      (SPD.posDef _).diag_pos.ne', entry, entry, entry, entry]
    ring
  rw [← hh, ← hv, ← ht, SPD.hv_coords]

private lemma dsq_flat (r : ℝ) (g : GL (Fin 2) ℝ) (u v : Vec) :
    dsq r (flat g u) (flat g v) =
      (∑ i : Fin 2, (v.1 i - u.1 i) ^ 2) + r / 2 * (v.2 - u.2) ^ 2 := by
  rw [dsq, flat, flat, row_ofRow, row_ofRow, SPD.dsq_flat]
  rfl

private lemma chord_flat (g : GL (Fin 2) ℝ) (u v : Vec) (t : ℝ) :
    (flat g u).chord (flat g v) t = flat g ((1 - t) • u + t • v) := by
  rw [chord, flat, flat, row_ofRow, row_ofRow, SPD.chord_flat]
  rfl

private lemma exists_flat_generic {p q : Param} (h : p.θ ≠ q.θ) :
    ∃ g : GL (Fin 2) ℝ, Generic g ∧ ∃ u v : Vec, p = flat g u ∧ q = flat g v := by
  obtain ⟨g, u, v, hu, hv⟩ := SPD.exists_flat p.row q.row
  have hp : p = ofRow (SPD.flat g u) p.c := by rw [← hu, ofRow_row]
  have hq : q = ofRow (SPD.flat g v) q.c := by rw [← hv, ofRow_row]
  refine ⟨g, ?_, (u, p.c), (v, q.c), hp, hq⟩
  intro j hj
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨a, b, θ, hflat⟩ := kill hi hj
  apply h
  rw [hp, hq, hflat, hflat]
  simp [ofRow]

private lemma chart {g : GL (Fin 2) ℝ} (hg : Generic g) {i j : Fin 2} (h : i ≠ j) :
    ∃ (k a b θ : ℝ), ∀ v : Vec,
      ((flat g v).shear k).row.pull SPD.swapXY = SPD.hv (a + v.1 j) (b + v.1 i) θ := by
  let k : ℝ := -(g.val j 0) / g.val j 1
  let G : GL (Fin 2) ℝ := g * (SPD.shear k * SPD.swapXY)
  have hG : G.val j 1 = 0 := by
    rw [show G.val = g.val * ((SPD.shear k).val * SPD.swapXY.val) from rfl,
      Matrix.mul_apply]
    simp only [SPD.val_shear, SPD.swapXY, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
    have hne : g.val j 1 ≠ 0 := hg j
    dsimp only [k]
    field_simp [hne]
    ring
  obtain ⟨a, b, θ, hv⟩ := kill h hG
  refine ⟨k, a, b, θ, fun v => ?_⟩
  rw [shear_row, SPD.pull_pull, flat, row_ofRow, SPD.pull_flat]
  exact hv v.1

private lemma chart_J {r : ℝ} (hr : 0 < r) {g : GL (Fin 2) ℝ} (hg : Generic g) (i : Fin 2) :
    ∃ (k c : ℝ), ∀ v : Vec,
      Real.log (J r ((flat g v).shear k)) = c + v.1 i + v.2 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, a, b, θ, hv⟩ := chart hg (Ne.symm hj)
  refine ⟨k, Real.log r + b, fun v => ?_⟩
  have h : ((flat g v).shear k).row.mat 0 0 = exp (b + v.1 i) := by
    simpa [SPD.mat_swap, SPD.mat_hv] using
      congrArg (fun row => row.mat 1 1) (hv v)
  apply exp_injective
  rw [exp_log (J_pos hr _), J, h, show ((flat g v).shear k).c = v.2 from rfl]
  simp only [exp_add, exp_log hr]
  ring

end Conjectures.Bsd.UpperAbChamberFlatsProof

theorem Conjectures.Bsd.UpperAbChamberFlats : (Conjectures.Bsd.UpperAirBudgetV1.Chamber.AbChamberFlats) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Conjectures.Bsd.UpperAbChamberFlatsProof.dsq_flat
  · exact Conjectures.Bsd.UpperAbChamberFlatsProof.chord_flat
  · intro p q h
    exact Conjectures.Bsd.UpperAbChamberFlatsProof.exists_flat_generic h
  · intro g hg i j h
    exact Conjectures.Bsd.UpperAbChamberFlatsProof.chart hg h
  · intro r hr g hg i
    exact Conjectures.Bsd.UpperAbChamberFlatsProof.chart_J hr hg i
