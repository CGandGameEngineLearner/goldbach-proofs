
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.SmallPosets
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.CyclicFrobenius


/-! Explicit endpoint polynomials and a singular, order-sensitive three-cycle. -/
noncomputable section
namespace LFInfra.SatakeIC.Regression

open Polynomial IncidenceAlgebra Matrix

variable {P : Type*} [PartialOrder P] [DecidableLE P] [DecidableEq P]
  [Fintype P] [LocallyFiniteOrder P]

def Values (w : Grading P) (s : Shape) (x y : P) (r z : ℤ[X]) : Prop :=
  let k := rTable w s
  let f := kls w .right k
  let g := kls w .left k
  k x y = r ∧ f x y = 1 ∧ g x y = 1 ∧ Z k f g x y = z ∧
    reflect (w.rank x y) z = z

theorem values {w : Grading P} {s : Shape} (h : Computation w s) {x y : P} (l : x ≤ y) :
    Values w s x y (Rpoly s (w.rank x y)) (Zpoly s (w.rank x y)) := by
  obtain ⟨_, hr, hl, hz, he⟩ := h
  refine ⟨rTable_apply w s l, by rw [hr, zeta_of_le l], by rw [hl, zeta_of_le l], he x y l, ?_⟩
  rw [← he x y l, ← bar_apply, hz]

theorem B₂_values : Values boolean₂ .boolean (0,0) (1,1) ((X-1)^2) ((1+X)^2) :=
  values square (by decide)

theorem B₃_values : Values boolean₃ .boolean (0,0,0) (1,1,1) ((X-1)^3) ((1+X)^3) :=
  values cube (by decide)

theorem S₃_values : Values bruhat .bruhat ⟨(0,0), by decide⟩ ⟨(2,2), by decide⟩
    ((X-1) * (X^2-X+1)) (1 + 2*X + 2*X^2 + X^3) :=
  values typeA₂ (by decide)

abbrev Block := Matrix (Fin 2) (Fin 2) ℤ

/-- All three blocks have rank one. Reversing the multiplication order
would change the trace of the full lap from 12 to 28. -/
def blocks : Fin 3 → Block :=
  ![!![1,2; 2,4], !![1,0; 3,0], !![0,2; 0,1]]

theorem singular : ∀ i, (blocks i).det = 0 := by
  simp only [Matrix.det_fin_two]
  decide

theorem lap_product : monodromy blocks = blocks 2 * blocks 1 * blocks 0 := by
  simp [monodromy, transport, Matrix.mul_assoc]

theorem lap_entries : monodromy blocks = !![6,12; 3,6] := by
  rw [lap_product]
  ext i j
  simp [blocks, Matrix.mul_apply, Fin.sum_univ_two]
  revert i j
  decide

theorem reversed_trace : (blocks 0 * blocks 1 * blocks 2).trace = 28 := by decide

theorem singular_euler :
    (1 - (X : ℤ[X]) • (frobenius blocks).map C).det =
      (1 - (X : ℤ[X]) ^ 3 • (blocks 2 * blocks 1 * blocks 0).map C).det := by
  rw [eulerFactor, lap_product]

theorem singular_euler_value :
    (1 - (X : ℤ[X]) • (frobenius blocks).map C).det = 1 - 12 * X ^ 3 := by
  rw [eulerFactor, lap_entries, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]
  ring

theorem singular_trace :
    (frobenius blocks).trace = 0 ∧ (frobenius blocks ^ 2).trace = 0 ∧
      (frobenius blocks ^ 3).trace = 36 := by
  refine ⟨by simpa using trace_not_dvd blocks (r := 1) (by decide),
    trace_not_dvd blocks (by decide), ?_⟩
  have h := trace_laps blocks 1
  rw [lap_entries, pow_one, Nat.mul_one] at h
  rw [h]
  decide

end LFInfra.SatakeIC.Regression
