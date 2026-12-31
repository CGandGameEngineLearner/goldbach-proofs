import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelResidue
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBezout
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBase
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelPair

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Cubic Families `F_add`, `G_add`, Implicit Branches `S_pt`, `tQ`, and `GoodB2`)

Constructs the linear systems `MFMat`, `MGMat`, implicit residual branches `S_pt` and `tQ`,
smoothness, identity/symmetry laws (`tQ 0 tB = tB`, `tQ tA 0 = tA`), open-embedding shear
`Φ (tA, tB) = (tA, tQ tA tB)`, and open density of `GoodB tA` (`exists_abelBranchSetup`).
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## 2. Exact Linear Systems `MFMat` and `MGMat` and the Cubic Families `F_add`, `G_add` -/

/-- The `9 × 9` matrix `MFMat C tA tB` (columns `k = 1..9`, fixing `c 0 = -2`). -/
noncomputable def MFMat (C : CanonicalCharts) (tA tB : Fin 3 → ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun row col =>
    match row with
    | 0 => mon3 col.succ (C.γ 0 (tA 0) 0) (C.γ 0 (tA 0) 1) (C.γ 0 (tA 0) 2)
    | 1 => divDiff (fun t => mon3 col.succ (C.γ 0 t 0) (C.γ 0 t 1) (C.γ 0 t 2)) (tA 0) (tB 0)
    | 2 => mon3 col.succ (C.γ 1 (tA 1) 0) (C.γ 1 (tA 1) 1) (C.γ 1 (tA 1) 2)
    | 3 => divDiff (fun t => mon3 col.succ (C.γ 1 t 0) (C.γ 1 t 1) (C.γ 1 t 2)) (tA 1) (tB 1)
    | 4 => mon3 col.succ (C.γ 2 (tA 2) 0) (C.γ 2 (tA 2) 1) (C.γ 2 (tA 2) 2)
    | 5 => divDiff (fun t => mon3 col.succ (C.γ 2 t 0) (C.γ 2 t 1) (C.γ 2 t 2)) (tA 2) (tB 2)
    | 6 => mon3 col.succ 1 1 0
    | 7 => mon3 col.succ 1 0 1
    | 8 => mon3 col.succ 5 3 2

/-- Right-hand side `MFRhs C tA tB` (moving `c 0 = -2` to the RHS as `+2 * mon3 0`). -/
noncomputable def MFRhs (C : CanonicalCharts) (tA tB : Fin 3 → ℂ) : Fin 9 → ℂ
  | 0 => 2 * mon3 0 (C.γ 0 (tA 0) 0) (C.γ 0 (tA 0) 1) (C.γ 0 (tA 0) 2)
  | 1 => 2 * divDiff (fun t => mon3 0 (C.γ 0 t 0) (C.γ 0 t 1) (C.γ 0 t 2)) (tA 0) (tB 0)
  | 2 => 2 * mon3 0 (C.γ 1 (tA 1) 0) (C.γ 1 (tA 1) 1) (C.γ 1 (tA 1) 2)
  | 3 => 2 * divDiff (fun t => mon3 0 (C.γ 1 t 0) (C.γ 1 t 1) (C.γ 1 t 2)) (tA 1) (tB 1)
  | 4 => 2 * mon3 0 (C.γ 2 (tA 2) 0) (C.γ 2 (tA 2) 1) (C.γ 2 (tA 2) 2)
  | 5 => 2 * divDiff (fun t => mon3 0 (C.γ 2 t 0) (C.γ 2 t 1) (C.γ 2 t 2)) (tA 2) (tB 2)
  | 6 => 2 * mon3 0 1 1 0
  | 7 => 2 * mon3 0 1 0 1
  | 8 => 2 * mon3 0 5 3 2

/-- First cubic family `F_add C tA tB : Fin 10 → ℂ` with `c 0 = -2`. -/
noncomputable def F_add (C : CanonicalCharts) (tA tB : Fin 3 → ℂ) : Fin 10 → ℂ :=
  Fin.cons (-2) (solveLinear9 (MFMat C tA tB) (MFRhs C tA tB))

lemma MFMat_zero (C : CanonicalCharts) :
    MFMat C 0 0 = MF0Int.map (Int.castRingHom ℂ) := by
  ext row col
  fin_cases row
  · fin_cases col <;> simp [MFMat, MF0Int, mon3, CanonicalCharts.γ, C.hw0_0]
  · change divDiff (fun t => mon3 col.succ (C.γ 0 t 0) (C.γ 0 t 1) (C.γ 0 t 2)) 0 0 = _
    rw [divDiff_self, C.mon3_γ_deriv_zero col 0]; simp
  · fin_cases col <;> simp [MFMat, MF0Int, mon3, CanonicalCharts.γ, C.hw1_0]
  · change divDiff (fun t => mon3 col.succ (C.γ 1 t 0) (C.γ 1 t 1) (C.γ 1 t 2)) 0 0 = _
    rw [divDiff_self, C.mon3_γ_deriv_zero col 1]; simp
  · fin_cases col <;> simp [MFMat, MF0Int, mon3, CanonicalCharts.γ, C.hw2_0]
  · change divDiff (fun t => mon3 col.succ (C.γ 2 t 0) (C.γ 2 t 1) (C.γ 2 t 2)) 0 0 = _
    rw [divDiff_self, C.mon3_γ_deriv_zero col 2]; simp
  · fin_cases col <;> simp [MFMat, MF0Int, mon3]
  · fin_cases col <;> simp [MFMat, MF0Int, mon3]
  · fin_cases col <;> simp [MFMat, MF0Int, mon3] <;> norm_num

lemma MFMat_zero_det_ne (C : CanonicalCharts) : (MFMat C 0 0).det ≠ 0 := by
  rw [MFMat_zero]; exact MF0Int_det_ne_zero

lemma evalV3_eq_row_dot (c : Fin 10 → ℂ) (x y z : ℂ) :
    evalV3 c x y z = c 0 * mon3 0 x y z + ∑ k : Fin 9, mon3 k.succ x y z * c k.succ := by
  rw [evalV3_eq_sum_mon3, Fin.sum_univ_succ]
  congr 1; apply Finset.sum_congr rfl; intro k _; ring

lemma MFMat_mulVec_iff (C : CanonicalCharts) {tA tB : Fin 3 → ℂ}
    (htA : ∀ j, tA j ∈ Metric.ball 0 C.r₀) (htB : ∀ j, tB j ∈ Metric.ball 0 C.r₀)
    (c : Fin 10 → ℂ) (hc0 : c 0 = -2) :
    (MFMat C tA tB).mulVec (fun k => c k.succ) = MFRhs C tA tB ↔
      (∀ j : Fin 3, evalV3 c (C.γ j (tA j) 0) (C.γ j (tA j) 1) (C.γ j (tA j) 2) = 0) ∧
      (∀ j : Fin 3, divDiff (fun t => evalV3 c (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (tA j) (tB j) = 0) ∧
      evalV3 c 1 1 0 = 0 ∧ evalV3 c 1 0 1 = 0 ∧ evalV3 c 5 3 2 = 0 := by
  have hdd : ∀ j : Fin 3,
      divDiff (fun t => evalV3 c (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (tA j) (tB j) =
      c 0 * divDiff (fun t => mon3 0 (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (tA j) (tB j) +
      ∑ k : Fin 9, divDiff (fun t => mon3 k.succ (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (tA j) (tB j) *
        c k.succ := by
    intro j
    have heq : (fun t => evalV3 c (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) =
        fun t => ∑ k : Fin 10, c k * mon3 k (C.γ j t 0) (C.γ j t 1) (C.γ j t 2) :=
      funext fun t => evalV3_eq_sum_mon3 c _ _ _
    rw [heq, divDiff_finset_sum Finset.univ c _ (fun k _ => C.mon3_γ_smooth k j) (htA j) (htB j),
      Fin.sum_univ_succ]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have hrow : ∀ r : Fin 9,
      ((MFMat C tA tB).mulVec (fun k => c k.succ) r = MFRhs C tA tB r) ↔
        match r with
        | 0 => evalV3 c (C.γ 0 (tA 0) 0) (C.γ 0 (tA 0) 1) (C.γ 0 (tA 0) 2) = 0
        | 1 => divDiff (fun t => evalV3 c (C.γ 0 t 0) (C.γ 0 t 1) (C.γ 0 t 2)) (tA 0) (tB 0) = 0
        | 2 => evalV3 c (C.γ 1 (tA 1) 0) (C.γ 1 (tA 1) 1) (C.γ 1 (tA 1) 2) = 0
        | 3 => divDiff (fun t => evalV3 c (C.γ 1 t 0) (C.γ 1 t 1) (C.γ 1 t 2)) (tA 1) (tB 1) = 0
        | 4 => evalV3 c (C.γ 2 (tA 2) 0) (C.γ 2 (tA 2) 1) (C.γ 2 (tA 2) 2) = 0
        | 5 => divDiff (fun t => evalV3 c (C.γ 2 t 0) (C.γ 2 t 1) (C.γ 2 t 2)) (tA 2) (tB 2) = 0
        | 6 => evalV3 c 1 1 0 = 0
        | 7 => evalV3 c 1 0 1 = 0
        | 8 => evalV3 c 5 3 2 = 0 := by
    intro r
    fin_cases r <;> simp only [Matrix.mulVec, dotProduct, MFMat, MFRhs, Matrix.of_apply]
    · rw [evalV3_eq_row_dot, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [hdd 0, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [evalV3_eq_row_dot, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [hdd 1, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [evalV3_eq_row_dot, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [hdd 2, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [evalV3_eq_row_dot, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [evalV3_eq_row_dot, hc0]; constructor <;> intro h <;> linear_combination h
    · rw [evalV3_eq_row_dot, hc0]; constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    refine ⟨fun j => by fin_cases j; exact (hrow 0).mp (congrFun h 0); exact (hrow 2).mp (congrFun h 2); exact (hrow 4).mp (congrFun h 4),
      fun j => by fin_cases j; exact (hrow 1).mp (congrFun h 1); exact (hrow 3).mp (congrFun h 3); exact (hrow 5).mp (congrFun h 5),
      (hrow 6).mp (congrFun h 6), (hrow 7).mp (congrFun h 7), (hrow 8).mp (congrFun h 8)⟩
  · rintro ⟨hA, hD, h2, h3, h6⟩
    ext r; fin_cases r
    · exact (hrow 0).mpr (hA 0)
    · exact (hrow 1).mpr (hD 0)
    · exact (hrow 2).mpr (hA 1)
    · exact (hrow 3).mpr (hD 1)
    · exact (hrow 4).mpr (hA 2)
    · exact (hrow 5).mpr (hD 2)
    · exact (hrow 6).mpr h2
    · exact (hrow 7).mpr h3
    · exact (hrow 8).mpr h6

lemma F_add_zero (C : CanonicalCharts) : F_add C 0 0 = c0 := by
  have hsol : (MFMat C 0 0).mulVec (fun k => c0 k.succ) = MFRhs C 0 0 := by
    rw [MFMat_mulVec_iff C (tA := 0) (tB := 0) (fun _ => Metric.mem_ball_self C.hr₀)
      (fun _ => Metric.mem_ball_self C.hr₀) c0 (by rfl)]
    refine ⟨fun j => (C.F0_γ_derivs j).1, fun j => by rw [divDiff_self]; exact (C.F0_γ_derivs j).2.1,
      by rw [evalV3_c0_factor]; ring, by rw [evalV3_c0_factor]; ring, by rw [evalV3_c0_factor]; ring⟩
  have hu := solveLinear9_unique (MFMat_zero_det_ne C) hsol
  ext k; unfold F_add
  exact Fin.cases (by rw [Fin.cons_zero]; rfl) (fun i => by rw [Fin.cons_succ]; exact (congrFun hu i).symm) k

lemma F_add_props (C : CanonicalCharts) {tA tB : Fin 3 → ℂ}
    (htA : ∀ j, tA j ∈ Metric.ball 0 C.r₀) (htB : ∀ j, tB j ∈ Metric.ball 0 C.r₀)
    (hdet : (MFMat C tA tB).det ≠ 0) :
    F_add C tA tB 0 = -2 ∧
    (∀ j : Fin 3, evalV3 (F_add C tA tB) (C.γ j (tA j) 0) (C.γ j (tA j) 1) (C.γ j (tA j) 2) = 0) ∧
    (∀ j : Fin 3, divDiff (fun t => evalV3 (F_add C tA tB) (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (tA j) (tB j) = 0) ∧
    (∀ j : Fin 3, evalV3 (F_add C tA tB) (C.γ j (tB j) 0) (C.γ j (tB j) 1) (C.γ j (tB j) 2) = 0) ∧
    evalV3 (F_add C tA tB) 1 1 0 = 0 ∧
    evalV3 (F_add C tA tB) 1 0 1 = 0 ∧
    evalV3 (F_add C tA tB) 5 3 2 = 0 := by
  have hm : (MFMat C tA tB).mulVec (fun k => F_add C tA tB k.succ) = MFRhs C tA tB := by
    simpa [F_add] using solveLinear9_mulVec hdet (MFRhs C tA tB)
  obtain ⟨hA, hD, h2, h3, h6⟩ := (MFMat_mulVec_iff C htA htB (F_add C tA tB) rfl).mp hm
  refine ⟨rfl, hA, hD, fun j => ?_, h2, h3, h6⟩
  have hsm : ContDiffOn ℂ (⊤ : ℕ∞) (fun t => evalV3 (F_add C tA tB) (C.γ j t 0) (C.γ j t 1) (C.γ j t 2))
      (Metric.ball 0 C.r₀) := by
    have heq : (fun t => evalV3 (F_add C tA tB) (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) =
        fun t => ∑ k : Fin 10, F_add C tA tB k * mon3 k (C.γ j t 0) (C.γ j t 1) (C.γ j t 2) :=
      funext fun t => evalV3_eq_sum_mon3 _ _ _ _
    rw [heq]; exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (C.mon3_γ_smooth k j)
  have hsub := divDiff_mul_sub hsm (htA j) (htB j)
  rw [hD j, mul_zero, hA j, sub_zero] at hsub
  exact hsub.symm

lemma F_add_symm (C : CanonicalCharts) {tA tB : Fin 3 → ℂ}
    (htA : ∀ j, tA j ∈ Metric.ball 0 C.r₀) (htB : ∀ j, tB j ∈ Metric.ball 0 C.r₀)
    (hdetAB : (MFMat C tA tB).det ≠ 0) (hdetBA : (MFMat C tB tA).det ≠ 0) :
    F_add C tA tB = F_add C tB tA := by
  obtain ⟨hc0, _, hD, hB, h2, h3, h6⟩ := F_add_props C htA htB hdetAB
  have hsol : (MFMat C tB tA).mulVec (fun k => F_add C tA tB k.succ) = MFRhs C tB tA := by
    rw [MFMat_mulVec_iff C htB htA (F_add C tA tB) hc0]
    exact ⟨hB, fun j => by rw [divDiff_symm]; exact hD j, h2, h3, h6⟩
  have hu := solveLinear9_unique hdetBA hsol
  ext k; unfold F_add
  exact Fin.cases (by rw [Fin.cons_zero, Fin.cons_zero]) (fun i => by rw [Fin.cons_succ, Fin.cons_succ]; exact congrFun hu i) k

/-- The `9 × 9` matrix `MGMat S` for `(P₀, P₁, P₄, P₂, P₃, P₆, S 0, S 1, S 2)` with `c 0 = -2`. -/
def MGMat (S : Fin 3 → ℂ × ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun row col =>
    match row with
    | 0 => mon3 col.succ 1 0 0
    | 1 => mon3 col.succ 0 1 0
    | 2 => mon3 col.succ 1 1 1
    | 3 => mon3 col.succ 1 1 0
    | 4 => mon3 col.succ 1 0 1
    | 5 => mon3 col.succ 5 3 2
    | 6 => mon3 col.succ (S 0).1 (S 0).2 1
    | 7 => mon3 col.succ (S 1).1 (S 1).2 1
    | 8 => mon3 col.succ (S 2).1 (S 2).2 1

def MGRhs (S : Fin 3 → ℂ × ℂ) : Fin 9 → ℂ
  | 0 => 2 * mon3 0 1 0 0
  | 1 => 2 * mon3 0 0 1 0
  | 2 => 2 * mon3 0 1 1 1
  | 3 => 2 * mon3 0 1 1 0
  | 4 => 2 * mon3 0 1 0 1
  | 5 => 2 * mon3 0 5 3 2
  | 6 => 2 * mon3 0 (S 0).1 (S 0).2 1
  | 7 => 2 * mon3 0 (S 1).1 (S 1).2 1
  | 8 => 2 * mon3 0 (S 2).1 (S 2).2 1

noncomputable def G_of_S (S : Fin 3 → ℂ × ℂ) : Fin 10 → ℂ :=
  Fin.cons (-2) (solveLinear9 (MGMat S) (MGRhs S))

lemma MGMat_S0Pt_eq : MGMat S0Pt = MG0Mat := by
  have hs := sqrt37C_sq
  ext row col
  fin_cases row
  · fin_cases col <;> simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3]
  · fin_cases col <;> simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3]
  · fin_cases col <;> simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3]
  · fin_cases col <;> simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3]
  · fin_cases col <;> simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3]
  · fin_cases col <;> (simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3]; norm_num)
  · fin_cases col <;> simp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3, S0Pt]; norm_num
  · fin_cases col <;> dsimp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3, S0Pt]
    · ring
    · linear_combination (1 / 36) * hs
    · linear_combination (1 / 216 * (sqrt37C + 33)) * hs
    · ring
    · linear_combination (1 / 12) * hs
    · linear_combination (1 / 72 * (sqrt37C + 29)) * hs
    · linear_combination (1 / 4) * hs
    · linear_combination (1 / 24 * (sqrt37C + 25)) * hs
    · linear_combination (1 / 8 * (sqrt37C + 21)) * hs
  · fin_cases col <;> dsimp [MGMat, MG0Mat, MG0AInt, MG0BInt, mon3, S0Pt]
    · ring
    · linear_combination (1 / 36) * hs
    · linear_combination (1 / 216 * (-sqrt37C + 33)) * hs
    · ring
    · linear_combination (1 / 12) * hs
    · linear_combination (1 / 72 * (-sqrt37C + 29)) * hs
    · linear_combination (1 / 4) * hs
    · linear_combination (1 / 24 * (-sqrt37C + 25)) * hs
    · linear_combination (1 / 8 * (-sqrt37C + 21)) * hs

lemma MGMat_S0Pt_det_ne : (MGMat S0Pt).det ≠ 0 := by
  rw [MGMat_S0Pt_eq]; exact MG0Mat_det_ne_zero

lemma MGMat_mulVec_iff (S : Fin 3 → ℂ × ℂ) (c : Fin 10 → ℂ) (hc0 : c 0 = -2) :
    (MGMat S).mulVec (fun k => c k.succ) = MGRhs S ↔
      evalV3 c 1 0 0 = 0 ∧ evalV3 c 0 1 0 = 0 ∧ evalV3 c 1 1 1 = 0 ∧
      evalV3 c 1 1 0 = 0 ∧ evalV3 c 1 0 1 = 0 ∧ evalV3 c 5 3 2 = 0 ∧
      ∀ s : Fin 3, evalV3 c (S s).1 (S s).2 1 = 0 := by
  have hrow : ∀ r : Fin 9,
      ((MGMat S).mulVec (fun k => c k.succ) r = MGRhs S r) ↔
        match r with
        | 0 => evalV3 c 1 0 0 = 0
        | 1 => evalV3 c 0 1 0 = 0
        | 2 => evalV3 c 1 1 1 = 0
        | 3 => evalV3 c 1 1 0 = 0
        | 4 => evalV3 c 1 0 1 = 0
        | 5 => evalV3 c 5 3 2 = 0
        | 6 => evalV3 c (S 0).1 (S 0).2 1 = 0
        | 7 => evalV3 c (S 1).1 (S 1).2 1 = 0
        | 8 => evalV3 c (S 2).1 (S 2).2 1 = 0 := by
    intro r
    fin_cases r <;> simp only [Matrix.mulVec, dotProduct, MGMat, MGRhs, Matrix.of_apply] <;>
      rw [evalV3_eq_row_dot, hc0] <;> (constructor <;> intro h <;> linear_combination h)
  constructor
  · intro h
    refine ⟨(hrow 0).mp (congrFun h 0), (hrow 1).mp (congrFun h 1), (hrow 2).mp (congrFun h 2),
      (hrow 3).mp (congrFun h 3), (hrow 4).mp (congrFun h 4), (hrow 5).mp (congrFun h 5),
      fun s => by fin_cases s; exact (hrow 6).mp (congrFun h 6); exact (hrow 7).mp (congrFun h 7); exact (hrow 8).mp (congrFun h 8)⟩
  · rintro ⟨h0, h1, h4, h2, h3, h6, hS⟩
    ext r; fin_cases r
    · exact (hrow 0).mpr h0
    · exact (hrow 1).mpr h1
    · exact (hrow 2).mpr h4
    · exact (hrow 3).mpr h2
    · exact (hrow 4).mpr h3
    · exact (hrow 5).mpr h6
    · exact (hrow 6).mpr (hS 0)
    · exact (hrow 7).mpr (hS 1)
    · exact (hrow 8).mpr (hS 2)

lemma G_of_S_S0Pt : G_of_S S0Pt = c0 := by
  have hsol : (MGMat S0Pt).mulVec (fun k => c0 k.succ) = MGRhs S0Pt := by
    rw [MGMat_mulVec_iff S0Pt c0 rfl]
    exact ⟨by rw [evalV3_c0_factor]; ring, by rw [evalV3_c0_factor]; ring, by rw [evalV3_c0_factor]; ring,
      by rw [evalV3_c0_factor]; ring, by rw [evalV3_c0_factor]; ring, by rw [evalV3_c0_factor]; ring,
      S0Pt_evalV3_c0⟩
  have hu := solveLinear9_unique MGMat_S0Pt_det_ne hsol
  ext k; unfold G_of_S
  exact Fin.cases (by rw [Fin.cons_zero]; rfl) (fun i => by rw [Fin.cons_succ]; exact (congrFun hu i).symm) k

/-! ## 3. Exact Simple-Zero Certificate and Packaged `AbelAdditionData` -/

/-- Exact statement that a cubic `F : Fin 10 → ℂ` vanishes simply at 12 given projective points
`P : Fin 12 → (Fin 3 → ℂ)` on `Q_f(ℂ)` and nowhere else on `Q_f(ℂ)`. -/
structure ExactSimpleCubicZeros (F : Fin 10 → ℂ) (P : Fin 12 → (Fin 3 → ℂ)) : Prop where
  hD_ne : cubicDetPoly F ≠ 0
  hP_nz : ∀ k, P k 0 ≠ 0 ∨ P k 1 ≠ 0 ∨ P k 2 ≠ 0
  hP_Qf : ∀ k, qfPoly (P k 0) (P k 1) (P k 2) = 0
  hP_F : ∀ k, evalV3 F (P k 0) (P k 1) (P k 2) = 0
  hP_distinct : ∀ k₁ k₂ : Fin 12, k₁ ≠ k₂ → ¬ ∃ c : ℂ, c ≠ 0 ∧ P k₁ = c • P k₂
  hAll_aff : ∀ x y : ℂ, qfPoly x y 1 = 0 → evalV3 F x y 1 = 0 →
    ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ P k = c • ![x, y, 1]
  hSimple_aff : ∀ k : Fin 12, P k 2 ≠ 0 →
    let x := P k 0 / P k 2
    let y := P k 1 / P k 2
    qfDx x y 1 ≠ 0 ∧
    evalV3Dy F x y 1 - evalV3Dx F x y 1 * (qfDy x y 1 / qfDx x y 1) ≠ 0
  hInf0 : evalV3 F 1 0 0 = 0 → evalV3Dy F 1 0 0 ≠ 0 ∧ ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ P k = c • ![1, 0, 0]
  hInf1 : evalV3 F 0 1 0 = 0 → evalV3Dz F 0 1 0 ≠ 0 ∧ ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ P k = c • ![0, 1, 0]
  hInf2 : evalV3 F 1 1 0 = 0 → evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 ∧
    ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ P k = c • ![1, 1, 0]

/-- Packaged local Abel–Jacobi addition law and simple-cubic shift certificate on `Q_f(ℂ)`. -/
structure AbelAdditionData (C : CanonicalCharts) where
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_le : δ ≤ C.r₀
  S_pt : (Fin 3 → ℂ) → (Fin 3 → ℂ) → Fin 3 → ℂ × ℂ
  G_add : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 10 → ℂ)
  tQ : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  htQ_ball : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ, ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) δ,
    ∀ j : Fin 3, tQ tA tB j ∈ Metric.ball 0 C.r₀
  hajLoc_add : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ, ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) δ,
    C.ajLoc (tQ tA tB) = C.ajLoc tA + C.ajLoc tB
  GoodB : (Fin 3 → ℂ) → Set (Fin 3 → ℂ)
  hGoodB_sub : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ, GoodB tA ⊆ Metric.ball (0 : Fin 3 → ℂ) δ
  hGoodB_F : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ, ∀ tB ∈ GoodB tA,
    ExactSimpleCubicZeros (F_add C tA tB)
      ![C.γ 0 (tA 0), C.γ 1 (tA 1), C.γ 2 (tA 2),
        C.γ 0 (tB 0), C.γ 1 (tB 1), C.γ 2 (tB 2),
        ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
        ![(S_pt tA tB 0).1, (S_pt tA tB 0).2, 1],
        ![(S_pt tA tB 1).1, (S_pt tA tB 1).2, 1],
        ![(S_pt tA tB 2).1, (S_pt tA tB 2).2, 1] ]
  hGoodB_G : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ, ∀ tB ∈ GoodB tA,
    ExactSimpleCubicZeros (G_add tA tB)
      ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1],
        C.γ 0 (tQ tA tB 0), C.γ 1 (tQ tA tB 1), C.γ 2 (tQ tA tB 2),
        ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
        ![(S_pt tA tB 0).1, (S_pt tA tB 0).2, 1],
        ![(S_pt tA tB 1).1, (S_pt tA tB 1).2, 1],
        ![(S_pt tA tB 2).1, (S_pt tA tB 2).2, 1] ]
  ε₁ : ℝ
  hε₁_pos : 0 < ε₁
  hε₁_le : 3 * ε₁ ≤ C.ε₀
  hε₁_inv_ball : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * ε₁), C.ajInv v ∈ Metric.ball (0 : Fin 3 → ℂ) δ
  htQ_ajInv : ∀ v₁ ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * ε₁), ∀ v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁,
    tQ (C.ajInv v₁) (C.ajInv v₂) = C.ajInv (v₁ + v₂)
  exists_good_shift : ∀ v₁ ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁, ∀ v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁,
    ∃ u ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁,
      C.ajInv u ∈ GoodB (C.ajInv v₁) ∧
      C.ajInv (v₁ + u) ∈ GoodB (C.ajInv v₂) ∧
      C.ajInv u ∈ GoodB (C.ajInv (v₁ + v₂))

/-! ## 4. Residual Branches `S_pt`, `q_of_G` and Construction of `AbelAdditionData` -/

private lemma exists_residual_branch (s : Fin 3) :
    ∃ (rS : ℝ) (xS : ℂ → ℂ) (yS : (Fin 10 → ℂ) → ℂ),
      0 < rS ∧
      yS c0 = (S0Pt s).2 ∧ xS (S0Pt s).2 = (S0Pt s).1 ∧
      (∀ c ∈ Metric.ball c0 rS,
        qfPoly (xS (yS c)) (yS c) 1 = 0 ∧
        evalV3 c (xS (yS c)) (yS c) 1 = 0 ∧
        ‖yS c - (S0Pt s).2‖ < 1 / 20 ∧
        qfDiscY (yS c) ≠ 0) ∧
      (∃ L : (Fin 10 → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt yS L c0) ∧
      (∃ L : (Fin 10 → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (fun c => xS (yS c)) L c0) ∧
      (∀ c ∈ Metric.ball c0 rS, DifferentiableAt ℂ yS c ∧ DifferentiableAt ℂ (fun c => xS (yS c)) c) := by
  have hQ_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 q.1 1) :=
    contDiff_qfPoly_comp contDiff_snd contDiff_fst contDiff_const
  obtain ⟨rx, _, xS, hrx, _, hx0, hx_p, _, hx_sm, hx_d⟩ :=
    holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
      (fun q => qfDx q.2 q.1 1) (S0Pt s).2 (S0Pt s).1 hQ_sm hasFDerivAt_qf_z1_yx'
      (S0Pt_on_Qf s) (S0Pt_qfDx_ne_zero s)
  let G : (Fin 10 → ℂ) × ℂ → ℂ := fun p => evalV3 p.1 (xS p.2) p.2 1
  let Lc : (Fin 10 → ℂ) → ℂ → ((Fin 10 → ℂ) →L[ℂ] ℂ) := fun _ y =>
    ∑ k : Fin 10, mon3 k (xS y) y 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k
  let dyG : (Fin 10 → ℂ) → ℂ → ℂ := fun c y =>
    evalV3Dy c (xS y) y 1 - evalV3Dx c (xS y) y 1 * (qfDy (xS y) y 1 / qfDx (xS y) y 1)
  have hG_fd : ∀ p : (Fin 10 → ℂ) × ℂ, p.2 ∈ Metric.ball (S0Pt s).2 rx →
      HasFDerivAt G ((Lc p.1 p.2).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ) +
        dyG p.1 p.2 • ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) p := by
    intro ⟨c, y⟩ hy
    have hx_at : HasFDerivAt (fun q : (Fin 10 → ℂ) × ℂ => xS q.2)
        ((-(qfDy (xS y) y 1) / qfDx (xS y) y 1) • ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) (c, y) := by
      have hcomp := (hx_d y hy).hasFDerivAt.comp (c, y) (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin 10 → ℂ) (F := ℂ))
      have heq : (ContinuousLinearMap.toSpanSingleton ℂ (-(qfDy (xS y) y 1) / qfDx (xS y) y 1)).comp
          (ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) =
          (-(qfDy (xS y) y 1) / qfDx (xS y) y 1) • ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ := by
        apply ContinuousLinearMap.ext; rintro ⟨dc, dy⟩; simp [mul_comm]
      rwa [heq] at hcomp
    have hy_at : HasFDerivAt (fun q : (Fin 10 → ℂ) × ℂ => q.2)
        (ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) (c, y) := hasFDerivAt_snd
    have hc_at : ∀ k : Fin 10, HasFDerivAt (fun q : (Fin 10 → ℂ) × ℂ => q.1 k)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)) (c, y) :=
      fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).hasFDerivAt.comp (c, y) hasFDerivAt_fst
    have hd := (((((((((hc_at 0).add ((hc_at 1).mul hy_at)).add ((hc_at 2).mul (hy_at.pow 2))).add
      ((hc_at 3).mul (hy_at.pow 3))).add ((hc_at 4).mul hx_at)).add (((hc_at 5).mul hx_at).mul hy_at)).add
      (((hc_at 6).mul hx_at).mul (hy_at.pow 2))).add ((hc_at 7).mul (hx_at.pow 2))).add
      (((hc_at 8).mul (hx_at.pow 2)).mul hy_at)).add ((hc_at 9).mul (hx_at.pow 3))
    have hrew : G = fun q : (Fin 10 → ℂ) × ℂ =>
        q.1 0 + q.1 1 * q.2 + q.1 2 * q.2 ^ 2 + q.1 3 * q.2 ^ 3 + q.1 4 * xS q.2 +
        q.1 5 * xS q.2 * q.2 + q.1 6 * xS q.2 * q.2 ^ 2 + q.1 7 * xS q.2 ^ 2 +
        q.1 8 * xS q.2 ^ 2 * q.2 + q.1 9 * xS q.2 ^ 3 := by
      ext ⟨c', y'⟩; simp [G, evalV3]
    have hreplace : ∀ {L₁ L₂ : ((Fin 10 → ℂ) × ℂ) →L[ℂ] ℂ},
        HasFDerivAt G L₁ (c, y) → L₁ = L₂ → HasFDerivAt G L₂ (c, y) := fun h he => he ▸ h
    refine hreplace (by rw [hrew]; exact hd) ?_
    apply ContinuousLinearMap.ext; rintro ⟨dc, dy⟩
    simp only [Lc, dyG, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply,
      Fin.sum_univ_succ, Fin.reduceSucc, mon3, evalV3Dx, evalV3Dy, add_zero, one_pow, mul_one,
      Finset.univ_eq_empty, Finset.sum_empty]
    ring
  have hG_strict0 : HasStrictFDerivAt G
      ((Lc c0 (S0Pt s).2).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ) +
        dyG c0 (S0Pt s).2 • ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) (c0, (S0Pt s).2) := by
    have hopen : IsOpen (Set.univ ×ˢ Metric.ball (S0Pt s).2 rx : Set ((Fin 10 → ℂ) × ℂ)) :=
      isOpen_univ.prod Metric.isOpen_ball
    have hcd : ContDiffOn ℂ ((0 : ℕ∞) + 1) G (Set.univ ×ˢ Metric.ball (S0Pt s).2 rx) := by
      have hx_cd : ContDiffOn ℂ ((0 : ℕ∞) + 1) (fun q : (Fin 10 → ℂ) × ℂ => xS q.2)
          (Set.univ ×ˢ Metric.ball (S0Pt s).2 rx) :=
        (hx_sm.of_le (by norm_cast)).comp contDiffOn_snd fun q hq => hq.2
      have hrew : G = fun q : (Fin 10 → ℂ) × ℂ =>
          q.1 0 + q.1 1 * q.2 + q.1 2 * q.2 ^ 2 + q.1 3 * q.2 ^ 3 + q.1 4 * xS q.2 +
          q.1 5 * xS q.2 * q.2 + q.1 6 * xS q.2 * q.2 ^ 2 + q.1 7 * xS q.2 ^ 2 +
          q.1 8 * xS q.2 ^ 2 * q.2 + q.1 9 * xS q.2 ^ 3 := by
        ext ⟨c', y'⟩; simp [G, evalV3]
      rw [hrew]
      have hcoord : ∀ k : Fin 10, ContDiffOn ℂ ((0 : ℕ∞) + 1) (fun q : (Fin 10 → ℂ) × ℂ => q.1 k)
          (Set.univ ×ˢ Metric.ball (S0Pt s).2 rx) := fun k =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp
          (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)).contDiff.contDiffOn
      have h2 : ContDiffOn ℂ ((0 : ℕ∞) + 1) (fun q : (Fin 10 → ℂ) × ℂ => q.2)
          (Set.univ ×ˢ Metric.ball (S0Pt s).2 rx) := contDiffOn_snd
      exact (((((((((hcoord 0).add ((hcoord 1).mul h2)).add ((hcoord 2).mul (h2.pow 2))).add
        ((hcoord 3).mul (h2.pow 3))).add ((hcoord 4).mul hx_cd)).add (((hcoord 5).mul hx_cd).mul h2)).add
        (((hcoord 6).mul hx_cd).mul (h2.pow 2))).add ((hcoord 7).mul (hx_cd.pow 2))).add
        (((hcoord 8).mul (hx_cd.pow 2)).mul h2)).add ((hcoord 9).mul (hx_cd.pow 3))
    exact (hcd.contDiffAt (hopen.mem_nhds ⟨trivial, Metric.mem_ball_self hrx⟩)).hasStrictFDerivAt
      (hG_fd (c0, (S0Pt s).2) (Metric.mem_ball_self hrx)) (by simp)
  have hG0 : G (c0, (S0Pt s).2) = 0 := by dsimp [G]; rw [hx0]; exact S0Pt_evalV3_c0 s
  have hdy0 : dyG c0 (S0Pt s).2 ≠ 0 := by dsimp [dyG]; rw [hx0]; exact S0Pt_dF0_dy_ne_zero s
  obtain ⟨r1, δ1, yS, hr1, hδ1, hyS0, hyS_p, _, hyS_strict, hyS_fd⟩ :=
    holo_implicit_param G c0 (S0Pt s).2 (Lc c0 (S0Pt s).2) (dyG c0 (S0Pt s).2) hG_strict0 hG0 hdy0
  have hyS_cont : ContinuousAt yS c0 := hyS_strict.continuousAt
  have hdisc0 : qfDiscY (S0Pt s).2 ≠ 0 := by
    fin_cases s
    · exact qfDiscY_base_ne_zero.2.2.1
    · exact qfDiscY_base_ne_zero.2.2.2.2.1
    · exact qfDiscY_base_ne_zero.2.2.2.2.2
  have hdy_cont : ContinuousAt (fun c => dyG c (yS c)) c0 := by
    have hx_c : ContinuousAt (fun c => xS (yS c)) c0 :=
      ContinuousAt.comp (f := yS) (g := xS)
        (by rw [hyS0]; exact hx_sm.continuousOn.continuousAt (Metric.ball_mem_nhds (S0Pt s).2 hrx)) hyS_cont
    have hck : ∀ k : Fin 10, ContinuousAt (fun c : Fin 10 → ℂ => c k) c0 := fun k => continuousAt_apply k c0
    have hq0 : qfDx (xS (yS c0)) (yS c0) 1 ≠ 0 := by rw [hyS0, hx0]; exact S0Pt_qfDx_ne_zero s
    have hEVy : ContinuousAt (fun c => evalV3Dy c (xS (yS c)) (yS c) 1) c0 := by
      unfold evalV3Dy
      exact ((((((hck 1).mul (continuousAt_const.pow 2)).add
        (((continuousAt_const.mul (hck 2)).mul hyS_cont).mul continuousAt_const)).add
        ((continuousAt_const.mul (hck 3)).mul (hyS_cont.pow 2))).add
        (((hck 5).mul hx_c).mul continuousAt_const)).add
        (((continuousAt_const.mul (hck 6)).mul hx_c).mul hyS_cont)).add
        ((hck 8).mul (hx_c.pow 2))
    have hEVx : ContinuousAt (fun c => evalV3Dx c (xS (yS c)) (yS c) 1) c0 := by
      unfold evalV3Dx
      exact ((((((hck 4).mul (continuousAt_const.pow 2)).add
        (((hck 5).mul hyS_cont).mul continuousAt_const)).add
        ((hck 6).mul (hyS_cont.pow 2))).add
        (((continuousAt_const.mul (hck 7)).mul hx_c).mul continuousAt_const)).add
        (((continuousAt_const.mul (hck 8)).mul hx_c).mul hyS_cont)).add
        ((continuousAt_const.mul (hck 9)).mul (hx_c.pow 2))
    have hQDy : ContinuousAt (fun c => qfDy (xS (yS c)) (yS c) 1) c0 := by
      unfold qfDy
      exact (((((continuousAt_const.mul (hx_c.pow 2)).mul hyS_cont).add
        ((continuousAt_const.mul hx_c).mul (hyS_cont.pow 2))).add
        ((continuousAt_const.mul hx_c).mul (continuousAt_const.pow 2))).add
        ((continuousAt_const.mul hyS_cont).mul (continuousAt_const.pow 2))).sub
        (continuousAt_const.mul (continuousAt_const.pow 3))
    have hQDx : ContinuousAt (fun c => qfDx (xS (yS c)) (yS c) 1) c0 := by
      unfold qfDx
      exact ((((((continuousAt_const.mul (hx_c.pow 2)).mul continuousAt_const).sub
        ((continuousAt_const.mul hx_c).mul (hyS_cont.pow 2))).sub
        ((continuousAt_const.mul hx_c).mul (continuousAt_const.pow 2))).add
        (hyS_cont.pow 3)).add
        ((continuousAt_const.mul hyS_cont).mul (continuousAt_const.pow 2))).add
        (continuousAt_const.pow 3)
    exact hEVy.sub (hEVx.mul (hQDy.div hQDx hq0))
  have hnhds : ({ c : Fin 10 → ℂ | ‖yS c - (S0Pt s).2‖ < min rx (1 / 20) } ∩
      { c : Fin 10 → ℂ | qfDiscY (yS c) ≠ 0 } ∩
      { c : Fin 10 → ℂ | dyG c (yS c) ≠ 0 } ∩
      Metric.ball c0 r1) ∈ 𝓝 c0 := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) (Metric.ball_mem_nhds c0 hr1)
    · exact ((hyS_cont.sub continuousAt_const).norm).preimage_mem_nhds
        (Iio_mem_nhds (show ‖yS c0 - (S0Pt s).2‖ < min rx (1 / 20) by rw [hyS0, sub_self, norm_zero]; positivity))
    · exact (qfDiscY_continuous.continuousAt.comp hyS_cont).preimage_mem_nhds
        (isOpen_ne.mem_nhds (by change qfDiscY (yS c0) ≠ 0; rw [hyS0]; exact hdisc0))
    · exact hdy_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hyS0]; exact hdy0))
  obtain ⟨rS, hrS, hrS_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hxS_strict0 : HasStrictDerivAt xS (-(qfDy (xS (S0Pt s).2) (S0Pt s).2 1) / qfDx (xS (S0Pt s).2) (S0Pt s).2 1)
      (S0Pt s).2 :=
    ((hx_sm.of_le (by norm_cast)).contDiffAt (Metric.ball_mem_nhds (S0Pt s).2 hrx)).hasStrictDerivAt
      (hx_d (S0Pt s).2 (Metric.mem_ball_self hrx)) (by simp)
  refine ⟨rS, xS, yS, hrS, hyS0, hx0, fun c hc => ?_, ⟨_, hyS_strict⟩, ?_, fun c hc => ?_⟩
  · have hm := hrS_sub hc
    have hy_ball : yS c ∈ Metric.ball (S0Pt s).2 rx := by
      rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hm.1.1.1 (min_le_left _ _)
    exact ⟨(hx_p (yS c) hy_ball).1, (hyS_p c hm.2).1, lt_of_lt_of_le hm.1.1.1 (min_le_right _ _), hm.1.1.2⟩
  · exact ⟨_, HasStrictFDerivAt.comp (f := yS) (g := xS) c0
      (by rw [hyS0]; exact hxS_strict0.hasStrictFDerivAt) hyS_strict⟩
  · have hm := hrS_sub hc
    have hy_ball : yS c ∈ Metric.ball (S0Pt s).2 rx := by
      rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hm.1.1.1 (min_le_left _ _)
    have hyd : HasFDerivAt yS _ c := hyS_fd c hm.2 (Lc c (yS c)) (dyG c (yS c)) hm.1.2 (hG_fd (c, yS c) hy_ball)
    exact ⟨hyd.differentiableAt, ((hx_d (yS c) hy_ball).differentiableAt.comp c hyd.differentiableAt)⟩

private lemma exists_q_branch (C : CanonicalCharts) (j : Fin 3) :
    ∃ (rq δq : ℝ) (q : (Fin 10 → ℂ) → ℂ),
      0 < rq ∧ 0 < δq ∧ δq ≤ C.r₀ ∧ q c0 = 0 ∧
      (∀ c ∈ Metric.ball c0 rq,
        divDiff (fun t => evalV3 c (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 (q c) = 0 ∧
        ‖q c‖ < δq) ∧
      (∀ c ∈ Metric.ball c0 rq, ∀ t' : ℂ, ‖t'‖ < δq →
        divDiff (fun t => evalV3 c (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 t' = 0 → t' = q c) ∧
      (∃ L : (Fin 10 → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt q L c0) ∧
      (∀ c ∈ Metric.ball c0 rq, DifferentiableAt ℂ q c) := by
  let ψ : Fin 10 → ℂ → ℂ := fun k t => divDiff (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) 0 t
  let Ψ : (Fin 10 → ℂ) × ℂ → ℂ := fun p => ∑ k : Fin 10, p.1 k * ψ k p.2
  have hΨ_eq : ∀ c : Fin 10 → ℂ, ∀ t ∈ Metric.ball 0 C.r₀,
      Ψ (c, t) = divDiff (fun u => evalV3 c (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) 0 t := by
    intro c t ht
    have heq : (fun u => evalV3 c (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) =
        fun u => ∑ k : Fin 10, c k * mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2) :=
      funext fun u => evalV3_eq_sum_mon3 c _ _ _
    rw [heq, divDiff_finset_sum Finset.univ c _ (fun k _ => C.mon3_γ_smooth k j) (Metric.mem_ball_self C.hr₀) ht]
  have hψ_strict : ∀ (k : Fin 10) (t : ℂ), t ∈ Metric.ball 0 C.r₀ →
      HasStrictDerivAt (ψ k) (∫ s in (0 : ℝ)..1, (s : ℂ) *
        deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t)) t := by
    intro k t ht
    have hpair := divDiff_hasStrictFDerivAt (p := ((0 : ℂ), t)) (C.mon3_γ_smooth k j) (Metric.mem_ball_self C.hr₀) ht
    have hline : HasStrictFDerivAt (fun w : ℂ => ((0 : ℂ), w))
        ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) t :=
      (hasStrictFDerivAt_const (0 : ℂ) t).prodMk (hasStrictFDerivAt_id t)
    refine (hpair.comp t hline).hasStrictDerivAt.congr_deriv ?_
    change divDiffFDeriv _ (0, t) (0, 1) = _
    simp [divDiffFDeriv]
  let Lc : ℂ → ((Fin 10 → ℂ) →L[ℂ] ℂ) := fun t =>
    ∑ k : Fin 10, ψ k t • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k
  let dtΨ : (Fin 10 → ℂ) → ℂ → ℂ := fun c t =>
    ∑ k : Fin 10, c k * ∫ s in (0 : ℝ)..1, (s : ℂ) *
      deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t)
  have hΨ_strict : ∀ p : (Fin 10 → ℂ) × ℂ, p.2 ∈ Metric.ball 0 C.r₀ →
      HasStrictFDerivAt Ψ ((Lc p.2).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ) +
        dtΨ p.1 p.2 • ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) p := by
    intro ⟨c, t⟩ ht
    have hterm : ∀ k : Fin 10,
        HasStrictFDerivAt (fun q : (Fin 10 → ℂ) × ℂ => q.1 k * ψ k q.2)
          (ψ k t • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)) +
            (c k * ∫ s in (0 : ℝ)..1, (s : ℂ) *
              deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t)) •
              ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ) (c, t) := by
      intro k
      have h1 : HasStrictFDerivAt (fun q : (Fin 10 → ℂ) × ℂ => q.1 k)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)) (c, t) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).hasStrictFDerivAt.comp (c, t) hasStrictFDerivAt_fst
      have h2 := (hψ_strict k t ht).hasStrictFDerivAt.comp (c, t)
        (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := Fin 10 → ℂ) (F := ℂ))
      have hm := h1.mul h2
      have heq : c k • ((ContinuousLinearMap.toSpanSingleton ℂ (∫ s in (0 : ℝ)..1, (s : ℂ) *
            deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t))).comp
          (ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ)) +
          ψ k t • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp
            (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)) =
          ψ k t • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp
            (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)) +
          (c k * ∫ s in (0 : ℝ)..1, (s : ℂ) *
            deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t)) •
            ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ := by
        apply ContinuousLinearMap.ext; rintro ⟨dc, dt⟩; simp; ring
      rwa [heq] at hm
    have hsum := HasStrictFDerivAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun k (q : (Fin 10 → ℂ) × ℂ) => q.1 k * ψ k q.2) fun k _ => hterm k
    have heq_sum : (∑ k : Fin 10,
        (ψ k t • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) k).comp
          (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ)) +
        (c k * ∫ s in (0 : ℝ)..1, (s : ℂ) *
          deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t)) •
          ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ)) =
        (Lc t).comp (ContinuousLinearMap.fst ℂ (Fin 10 → ℂ) ℂ) +
        dtΨ c t • ContinuousLinearMap.snd ℂ (Fin 10 → ℂ) ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨dc, dt⟩
      simp only [Lc, dtΨ, add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
    rwa [heq_sum] at hsum
  have hΨ0 : Ψ (c0, 0) = 0 := by
    rw [hΨ_eq c0 0 (Metric.mem_ball_self C.hr₀), divDiff_self]; exact (C.F0_γ_derivs j).2.1
  have hdt0_eq : dtΨ c0 0 =
      (1 / 2 : ℂ) * deriv (deriv (fun u => evalV3 c0 (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) 0 := by
    have h1 := (hΨ_strict (c0, 0) (Metric.mem_ball_self C.hr₀)).hasFDerivAt
    have hline : HasFDerivAt (fun t : ℂ => (c0, t)) ((0 : ℂ →L[ℂ] (Fin 10 → ℂ)).prod (ContinuousLinearMap.id ℂ ℂ)) 0 :=
      (hasFDerivAt_const c0 0).prodMk (hasFDerivAt_id 0)
    have hd1 : HasDerivAt (fun t => Ψ (c0, t)) (dtΨ c0 0) 0 := by
      refine (h1.comp 0 hline).hasDerivAt.congr_deriv ?_; simp
    have hsm : ContDiffOn ℂ (⊤ : ℕ∞) (fun u => evalV3 c0 (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) (Metric.ball 0 C.r₀) := by
      have heq : (fun u => evalV3 c0 (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) =
          fun u => ∑ k : Fin 10, c0 k * mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2) :=
        funext fun u => evalV3_eq_sum_mon3 _ _ _ _
      rw [heq]; exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (C.mon3_γ_smooth k j)
    have hd2 := divDiff_hasDerivAt_right hsm (Metric.mem_ball_self C.hr₀) (Metric.mem_ball_self C.hr₀)
    have hev : (fun t => Ψ (c0, t)) =ᶠ[𝓝 0]
        (fun t => divDiff (fun u => evalV3 c0 (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) 0 t) := by
      filter_upwards [Metric.ball_mem_nhds 0 C.hr₀] with t ht; exact hΨ_eq c0 t ht
    have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    rw [heq]; simp only [sub_self, mul_zero, add_zero]
    rw [intervalIntegral.integral_mul_const]
    have hi : ∫ s in (0 : ℝ)..1, (s : ℂ) = 1 / 2 := by
      have hf : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 / 2) (s : ℂ) s := by
        intro s _
        have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).div_const 2
        exact h.congr_deriv (by simp [Complex.ofRealCLM_apply])
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hf
        (Complex.continuous_ofReal.continuousOn.intervalIntegrable)
      simpa using h2
    rw [hi]
  have hdt0_ne : dtΨ c0 0 ≠ 0 := by
    rw [hdt0_eq, (C.F0_γ_derivs j).2.2]; fin_cases j <;> norm_num
  obtain ⟨r1, δ1, q, hr1, hδ1, hq0, hq_p, hq_uniq, hq_strict, hq_fd⟩ :=
    holo_implicit_param Ψ c0 0 (Lc 0) (dtΨ c0 0) (hΨ_strict (c0, 0) (Metric.mem_ball_self C.hr₀)) hΨ0 hdt0_ne
  let δq : ℝ := min δ1 C.r₀
  have hδq : 0 < δq := lt_min hδ1 C.hr₀
  have hq_cont : ContinuousAt q c0 := hq_strict.continuousAt
  have hdt_cont : ContinuousAt (fun c => dtΨ c (q c)) c0 := by
    have hcont_k : ∀ k : Fin 10, ContinuousAt (fun c =>
        ∫ s in (0 : ℝ)..1, (s : ℂ) *
          deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * q c)) c0 := by
      intro k
      have hsm := C.mon3_γ_smooth k j
      have hφ' : ContDiffOn ℂ ((0 : ℕ∞) + 1) (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) (Metric.ball 0 C.r₀) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen (n := ((0 : ℕ∞) + 1 : WithTop ℕ∞)) Metric.isOpen_ball).mp
          (hsm.of_le (by norm_cast))).2.2
      have hφ'' : ContinuousOn (deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)))) (Metric.ball 0 C.r₀) :=
        (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp hφ').2.2).continuousOn
      have hψ_diff : DifferentiableOn ℂ (ψ k) (Metric.ball 0 C.r₀) := fun t ht =>
        (hψ_strict k t ht).hasDerivAt.differentiableAt.differentiableWithinAt
      have hψ_an : AnalyticOnNhd ℂ (deriv (ψ k)) (Metric.ball 0 C.r₀) :=
        (hψ_diff.analyticOnNhd Metric.isOpen_ball).deriv
      have hc0_t : ContinuousAt (deriv (ψ k)) 0 :=
        (hψ_an 0 (Metric.mem_ball_self C.hr₀)).continuousAt
      have hev : (fun t => ∫ s in (0 : ℝ)..1, (s : ℂ) *
          deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((s : ℂ) * t)) =ᶠ[𝓝 0] deriv (ψ k) := by
        filter_upwards [Metric.ball_mem_nhds 0 C.hr₀] with t ht; exact (hψ_strict k t ht).hasDerivAt.deriv.symm
      exact ContinuousAt.comp (f := q) (by rw [hq0]; exact hc0_t.congr hev.symm) hq_cont
    dsimp only [dtΨ]
    refine Finset.induction_on Finset.univ continuousAt_const fun k s hk ih => ?_
    have hrew' : (fun c : Fin 10 → ℂ => ∑ i ∈ insert k s, c i * ∫ r in (0 : ℝ)..1, (r : ℂ) *
          deriv (deriv (fun u => mon3 i (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((r : ℂ) * q c)) =
        fun c => c k * (∫ r in (0 : ℝ)..1, (r : ℂ) *
          deriv (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((r : ℂ) * q c)) +
        ∑ i ∈ s, c i * ∫ r in (0 : ℝ)..1, (r : ℂ) *
          deriv (deriv (fun u => mon3 i (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))) ((r : ℂ) * q c) :=
      funext fun c => Finset.sum_insert hk
    rw [hrew']
    exact ((continuousAt_apply k c0).mul (hcont_k k)).add ih
  have hnhds : ({ c : Fin 10 → ℂ | ‖q c‖ < δq } ∩ { c : Fin 10 → ℂ | dtΨ c (q c) ≠ 0 } ∩
      Metric.ball c0 r1) ∈ 𝓝 c0 :=
    Filter.inter_mem (Filter.inter_mem
      ((hq_cont.norm).preimage_mem_nhds (Iio_mem_nhds (show ‖q c0‖ < δq by rw [hq0, norm_zero]; exact hδq)))
      (hdt_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hq0]; exact hdt0_ne))))
      (Metric.ball_mem_nhds c0 hr1)
  obtain ⟨rq, hrq, hrq_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨rq, δq, q, hrq, hδq, min_le_right _ _, hq0, fun c hc => ?_, fun c hc t' ht' hdiv => ?_,
    ⟨_, hq_strict⟩, fun c hc => ?_⟩
  · have hm := hrq_sub hc
    have hqb : q c ∈ Metric.ball 0 C.r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hm.1.1 (min_le_right _ _)
    rw [← hΨ_eq c (q c) hqb]; exact ⟨(hq_p c hm.2).1, hm.1.1⟩
  · have hm := hrq_sub hc
    have ht'b : t' ∈ Metric.ball 0 C.r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le ht' (min_le_right _ _)
    exact hq_uniq c hm.2 t' (by simpa using lt_of_lt_of_le ht' (min_le_left _ _)) (by rw [hΨ_eq c t' ht'b]; exact hdiv)
  · have hm := hrq_sub hc
    have hqb : q c ∈ Metric.ball 0 C.r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hm.1.1 (min_le_right _ _)
    exact (hq_fd c hm.2 (Lc (q c)) (dtΨ c (q c)) hm.1.2 (hΨ_strict (c, q c) hqb).hasFDerivAt).differentiableAt

/-- Packaged branch setup for `F_add`, `G_add`, `S_pt`, `tQ`, and `GoodB2` on `ball 0 (2 * δ)`. -/
structure AbelBranchSetup (C : CanonicalCharts) where
  δ : ℝ
  hδ_pos : 0 < δ
  h2δ_le_r0 : 2 * δ ≤ C.r₀
  S_pt : (Fin 3 → ℂ) → (Fin 3 → ℂ) → Fin 3 → ℂ × ℂ
  G_add : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 10 → ℂ)
  tQ : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  hG_eq : ∀ tA tB, G_add tA tB = G_of_S (S_pt tA tB)
  hF_det_ne : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    (MFMat C tA tB).det ≠ 0
  hG_det_ne : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    (MGMat (S_pt tA tB)).det ≠ 0
  hDF_ne : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    (cubicDetPoly (F_add C tA tB)).eval 2 ≠ 0
  hDG_ne : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    (cubicDetPoly (G_add tA tB)).eval 2 ≠ 0
  hS_props : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    ∀ s : Fin 3,
      qfPoly (S_pt tA tB s).1 (S_pt tA tB s).2 1 = 0 ∧
      evalV3 (F_add C tA tB) (S_pt tA tB s).1 (S_pt tA tB s).2 1 = 0 ∧
      ‖(S_pt tA tB s).2 - (S0Pt s).2‖ < 1 / 20 ∧
      qfDiscY (S_pt tA tB s).2 ≠ 0
  htQ_ball : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    ∀ j : Fin 3, tQ tA tB j ∈ Metric.ball 0 C.r₀
  htQ_divDiff : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    ∀ j : Fin 3, divDiff (fun t => evalV3 (G_add tA tB) (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 (tQ tA tB j) = 0
  htQ_zero_right : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), tQ tA 0 = tA
  hF_diff : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB)
  hS_diff : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    ∀ s : Fin 3,
      DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (S_pt p.1 p.2 s).1) (tA, tB) ∧
      DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (S_pt p.1 p.2 s).2) (tA, tB)
  hG_diff : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2) (tA, tB)
  htQ_diff : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => tQ p.1 p.2) (tA, tB)
  hGoodB2_open : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
    IsOpen { tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ) |
      tB 0 ≠ 0 ∧ tB 1 ≠ 0 ∧
      (tB 0 / C.w₀ (tB 0)) ≠ (1 / tB 1) ∧
      (tA 0 ≠ 0 → (tB 0 / C.w₀ (tB 0)) ≠ (tA 0 / C.w₀ (tA 0)) ∧ (1 / tB 1) ≠ (tA 0 / C.w₀ (tA 0))) ∧
      (tA 1 ≠ 0 → (tB 0 / C.w₀ (tB 0)) ≠ (1 / tA 1) ∧ (1 / tB 1) ≠ (1 / tA 1)) ∧
      ((1 + tB 2) / C.w₂ (tB 2)) ≠ ((1 + tA 2) / C.w₂ (tA 2)) ∧
      tQ tA tB 0 ≠ 0 ∧ tQ tA tB 1 ≠ 0 ∧ tQ tA tB 2 ≠ 0 ∧
      (tQ tA tB 0 / C.w₀ (tQ tA tB 0)) ≠ (1 / tQ tA tB 1) }
  hGoodB_dense : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ,
    ∀ W : Set (Fin 3 → ℂ), IsOpen W → (W ∩ Metric.ball (0 : Fin 3 → ℂ) δ).Nonempty →
      (W ∩ ({ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ) |
        tB 0 ≠ 0 ∧ tB 1 ≠ 0 ∧
        (tB 0 / C.w₀ (tB 0)) ≠ (1 / tB 1) ∧
        (tA 0 ≠ 0 → (tB 0 / C.w₀ (tB 0)) ≠ (tA 0 / C.w₀ (tA 0)) ∧ (1 / tB 1) ≠ (tA 0 / C.w₀ (tA 0))) ∧
        (tA 1 ≠ 0 → (tB 0 / C.w₀ (tB 0)) ≠ (1 / tA 1) ∧ (1 / tB 1) ≠ (1 / tA 1)) ∧
        ((1 + tB 2) / C.w₂ (tB 2)) ≠ ((1 + tA 2) / C.w₂ (tA 2)) ∧
        tQ tA tB 0 ≠ 0 ∧ tQ tA tB 1 ≠ 0 ∧ tQ tA tB 2 ≠ 0 ∧
        (tQ tA tB 0 / C.w₀ (tQ tA tB 0)) ≠ (1 / tQ tA tB 1) } ∩ Metric.ball (0 : Fin 3 → ℂ) δ)).Nonempty

noncomputable def AbelBranchSetup.GoodB2 {C : CanonicalCharts} (B : AbelBranchSetup C) (tA : Fin 3 → ℂ) : Set (Fin 3 → ℂ) :=
  { tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * B.δ) |
    tB 0 ≠ 0 ∧ tB 1 ≠ 0 ∧
    (tB 0 / C.w₀ (tB 0)) ≠ (1 / tB 1) ∧
    (tA 0 ≠ 0 → (tB 0 / C.w₀ (tB 0)) ≠ (tA 0 / C.w₀ (tA 0)) ∧ (1 / tB 1) ≠ (tA 0 / C.w₀ (tA 0))) ∧
    (tA 1 ≠ 0 → (tB 0 / C.w₀ (tB 0)) ≠ (1 / tA 1) ∧ (1 / tB 1) ≠ (1 / tA 1)) ∧
    ((1 + tB 2) / C.w₂ (tB 2)) ≠ ((1 + tA 2) / C.w₂ (tA 2)) ∧
    B.tQ tA tB 0 ≠ 0 ∧ B.tQ tA tB 1 ≠ 0 ∧ B.tQ tA tB 2 ≠ 0 ∧
    (B.tQ tA tB 0 / C.w₀ (B.tQ tA tB 0)) ≠ (1 / B.tQ tA tB 1) }

noncomputable def AbelBranchSetup.GoodB {C : CanonicalCharts} (B : AbelBranchSetup C) (tA : Fin 3 → ℂ) : Set (Fin 3 → ℂ) :=
  B.GoodB2 tA ∩ Metric.ball (0 : Fin 3 → ℂ) B.δ

lemma AbelBranchSetup.hδ_le_r0 {C : CanonicalCharts} (B : AbelBranchSetup C) : B.δ ≤ C.r₀ := by
  linarith [B.hδ_pos, B.h2δ_le_r0]

lemma AbelBranchSetup.hGoodB_open {C : CanonicalCharts} (B : AbelBranchSetup C)
    {tA : Fin 3 → ℂ} (htA : tA ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ) : IsOpen (B.GoodB tA) :=
  (B.hGoodB2_open tA (Metric.ball_subset_ball (by linarith [B.hδ_pos]) htA)).inter Metric.isOpen_ball

set_option maxHeartbeats 1200000 in
theorem exists_abelBranchSetup (C : CanonicalCharts) : Nonempty (AbelBranchSetup C) := by
  -- 1. Build the 3 residual branches S_of_c and 3 residual root branches q_of_G near c0
  obtain ⟨rS0, xS0, yS0, hrS0, hyS0_0, hxS0_0, hS0_p, hS0_yst, hS0_xst, hS0_d⟩ := exists_residual_branch 0
  obtain ⟨rS1, xS1, yS1, hrS1, hyS1_0, hxS1_0, hS1_p, hS1_yst, hS1_xst, hS1_d⟩ := exists_residual_branch 1
  obtain ⟨rS2, xS2, yS2, hrS2, hyS2_0, hxS2_0, hS2_p, hS2_yst, hS2_xst, hS2_d⟩ := exists_residual_branch 2
  let S_of_c : (Fin 10 → ℂ) → Fin 3 → ℂ × ℂ := fun c s =>
    match s with
    | 0 => (xS0 (yS0 c), yS0 c)
    | 1 => (xS1 (yS1 c), yS1 c)
    | 2 => (xS2 (yS2 c), yS2 c)
  have hS_c0 : S_of_c c0 = S0Pt := by
    funext s; fin_cases s
    · exact Prod.ext (by change xS0 (yS0 c0) = (S0Pt 0).1; rw [hyS0_0, hxS0_0]) hyS0_0
    · exact Prod.ext (by change xS1 (yS1 c0) = (S0Pt 1).1; rw [hyS1_0, hxS1_0]) hyS1_0
    · exact Prod.ext (by change xS2 (yS2 c0) = (S0Pt 2).1; rw [hyS2_0, hxS2_0]) hyS2_0
  obtain ⟨rq0, δq0, q0, hrq0, hδq0, hδq0_le, hq0_0, hq0_p, hq0_u, hq0_st, hq0_d⟩ := exists_q_branch C 0
  obtain ⟨rq1, δq1, q1, hrq1, hδq1, hδq1_le, hq1_0, hq1_p, hq1_u, hq1_st, hq1_d⟩ := exists_q_branch C 1
  obtain ⟨rq2, δq2, q2, hrq2, hδq2, hδq2_le, hq2_0, hq2_p, hq2_u, hq2_st, hq2_d⟩ := exists_q_branch C 2
  let q_of_G : (Fin 10 → ℂ) → Fin 3 → ℂ := fun c j =>
    match j with | 0 => q0 c | 1 => q1 c | 2 => q2 c
  -- 2. Smoothness of F_add at (0, 0) and G_of_S ∘ S_of_c at c0
  have hMF_st0 : ∀ i j : Fin 9, ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun p => MFMat C p.1 p.2 i j) L (0, 0) := by
    intro i j
    have hmon : ∀ k : Fin 3, ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ℂ,
        HasStrictFDerivAt (fun p => mon3 j.succ (C.γ k (p.1 k) 0) (C.γ k (p.1 k) 1) (C.γ k (p.1 k) 2)) L (0, 0) := by
      intro k
      have hcd := ((C.mon3_γ_smooth j.succ k).of_le (by simp : ((0 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
        (Metric.ball_mem_nhds 0 C.hr₀)
      have hs1 := hcd.hasStrictDerivAt ((C.mon3_γ_smooth j.succ k).differentiableOn (by simp) |>.differentiableAt
        (Metric.ball_mem_nhds 0 C.hr₀) |>.hasDerivAt) (by simp)
      have hpr := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasStrictFDerivAt (x := ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)))
      exact ⟨_, hs1.hasStrictFDerivAt.comp (0, 0) hpr⟩
    have hdd : ∀ k : Fin 3, ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ℂ,
        HasStrictFDerivAt (fun p => divDiff (fun t => mon3 j.succ (C.γ k t 0) (C.γ k t 1) (C.γ k t 2)) (p.1 k) (p.2 k)) L (0, 0) := by
      intro k
      have hd := divDiff_hasStrictFDerivAt (p := ((0 : ℂ), (0 : ℂ))) (C.mon3_γ_smooth j.succ k)
        (Metric.mem_ball_self C.hr₀) (Metric.mem_ball_self C.hr₀)
      have hp1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasStrictFDerivAt (x := ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)))
      have hp2 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasStrictFDerivAt (x := ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)))
      exact ⟨_, hd.comp (0, 0) (hp1.prodMk hp2)⟩
    fin_cases i
    · exact hmon 0
    · exact hdd 0
    · exact hmon 1
    · exact hdd 1
    · exact hmon 2
    · exact hdd 2
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
  have hRHS_st0 : ∀ i : Fin 9, ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun p => MFRhs C p.1 p.2 i) L (0, 0) := by
    intro i
    have hmon : ∀ k : Fin 3, ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ℂ,
        HasStrictFDerivAt (fun p => 2 * mon3 0 (C.γ k (p.1 k) 0) (C.γ k (p.1 k) 1) (C.γ k (p.1 k) 2)) L (0, 0) := by
      intro k
      have hcd := ((C.mon3_γ_smooth 0 k).of_le (by simp : ((0 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
        (Metric.ball_mem_nhds 0 C.hr₀)
      have hs1 := hcd.hasStrictDerivAt ((C.mon3_γ_smooth 0 k).differentiableOn (by simp) |>.differentiableAt
        (Metric.ball_mem_nhds 0 C.hr₀) |>.hasDerivAt) (by simp)
      have hpr := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasStrictFDerivAt (x := ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)))
      exact ⟨_, (hs1.hasStrictFDerivAt.comp (0, 0) hpr).const_mul 2⟩
    have hdd : ∀ k : Fin 3, ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ℂ,
        HasStrictFDerivAt (fun p => 2 * divDiff (fun t => mon3 0 (C.γ k t 0) (C.γ k t 1) (C.γ k t 2)) (p.1 k) (p.2 k)) L (0, 0) := by
      intro k
      have hd := divDiff_hasStrictFDerivAt (p := ((0 : ℂ), (0 : ℂ))) (C.mon3_γ_smooth 0 k)
        (Metric.mem_ball_self C.hr₀) (Metric.mem_ball_self C.hr₀)
      have hp1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasStrictFDerivAt (x := ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)))
      have hp2 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasStrictFDerivAt (x := ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)))
      exact ⟨_, (hd.comp (0, 0) (hp1.prodMk hp2)).const_mul 2⟩
    fin_cases i
    · exact hmon 0
    · exact hdd 0
    · exact hmon 1
    · exact hdd 1
    · exact hmon 2
    · exact hdd 2
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
  obtain ⟨LF, hLF_st⟩ := solveLinear9_hasStrictFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MFMat C p.1 p.2)
    (fun p => MFRhs C p.1 p.2) (0, 0) hMF_st0 hRHS_st0 (MFMat_zero_det_ne C)
  have hF_add_st0 : ∃ L : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] (Fin 10 → ℂ),
      HasStrictFDerivAt (fun p => F_add C p.1 p.2) L (0, 0) := by
    refine ⟨ContinuousLinearMap.pi (Fin.cases 0 fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 9 => ℂ) k).comp LF),
      hasStrictFDerivAt_pi.mpr (Fin.cases ?_ fun k => ?_)⟩
    · have h0 : (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2 0) = fun _ => (-2 : ℂ) := by
        ext p; unfold F_add; rw [Fin.cons_zero]
      rw [h0]; exact hasStrictFDerivAt_const (-2 : ℂ) ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ))
    · have hk : (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2 k.succ) =
          fun p => solveLinear9 (MFMat C p.1 p.2) (MFRhs C p.1 p.2) k := by
        ext p; unfold F_add; rw [Fin.cons_succ]
      rw [hk]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 9 => ℂ) k).hasStrictFDerivAt.comp (0, 0) hLF_st
  have hMG_st0 : ∀ i j : Fin 9, ∃ L : (Fin 10 → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun c => MGMat (S_of_c c) i j) L c0 := by
    intro i j
    have hmon_S : ∀ s : Fin 3, ∃ L : (Fin 10 → ℂ) →L[ℂ] ℂ,
        HasStrictFDerivAt (fun c => mon3 j.succ (S_of_c c s).1 (S_of_c c s).2 1) L c0 := by
      intro s
      obtain ⟨Lx, hLx⟩ : ∃ L, HasStrictFDerivAt (fun c => (S_of_c c s).1) L c0 := by
        fin_cases s; exact hS0_xst; exact hS1_xst; exact hS2_xst
      obtain ⟨Ly, hLy⟩ : ∃ L, HasStrictFDerivAt (fun c => (S_of_c c s).2) L c0 := by
        fin_cases s; exact hS0_yst; exact hS1_yst; exact hS2_yst
      fin_cases j <;> dsimp [mon3]
      · exact ⟨_, hLy.mul (hasStrictFDerivAt_const _ _)⟩
      · exact ⟨_, (hLy.pow 2).mul (hasStrictFDerivAt_const _ _)⟩
      · exact ⟨_, hLy.pow 3⟩
      · exact ⟨_, hLx.mul (hasStrictFDerivAt_const _ _)⟩
      · exact ⟨_, (hLx.mul hLy).mul (hasStrictFDerivAt_const _ _)⟩
      · exact ⟨_, hLx.mul (hLy.pow 2)⟩
      · exact ⟨_, (hLx.pow 2).mul (hasStrictFDerivAt_const _ _)⟩
      · exact ⟨_, (hLx.pow 2).mul hLy⟩
      · exact ⟨_, hLx.pow 3⟩
    fin_cases i
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact ⟨0, hasStrictFDerivAt_const _ _⟩
    · exact hmon_S 0
    · exact hmon_S 1
    · exact hmon_S 2
  have hMGRhs_st0 : ∀ i : Fin 9, ∃ L : (Fin 10 → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun c => MGRhs (S_of_c c) i) L c0 := by
    intro i; fin_cases i <;> dsimp [MGRhs, mon3] <;> exact ⟨0, hasStrictFDerivAt_const _ _⟩
  obtain ⟨LG, hLG_st⟩ := solveLinear9_hasStrictFDerivAt (fun c => MGMat (S_of_c c))
    (fun c => MGRhs (S_of_c c)) c0 hMG_st0 hMGRhs_st0 (by rw [hS_c0]; exact MGMat_S0Pt_det_ne)
  have hG_of_c_st0 : ∃ L : (Fin 10 → ℂ) →L[ℂ] (Fin 10 → ℂ),
      HasStrictFDerivAt (fun c => G_of_S (S_of_c c)) L c0 := by
    refine ⟨ContinuousLinearMap.pi (Fin.cases 0 fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 9 => ℂ) k).comp LG),
      hasStrictFDerivAt_pi.mpr (Fin.cases ?_ fun k => ?_)⟩
    · have h0 : (fun c : Fin 10 → ℂ => G_of_S (S_of_c c) 0) = fun _ => (-2 : ℂ) := by
        ext c; unfold G_of_S; rw [Fin.cons_zero]
      rw [h0]; exact hasStrictFDerivAt_const (-2 : ℂ) c0
    · have hk : (fun c : Fin 10 → ℂ => G_of_S (S_of_c c) k.succ) =
          fun c => solveLinear9 (MGMat (S_of_c c)) (MGRhs (S_of_c c)) k := by
        ext c; unfold G_of_S; rw [Fin.cons_succ]
      rw [hk]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 9 => ℂ) k).hasStrictFDerivAt.comp c0 hLG_st
  -- 3. Define S_pt, G_add, tQ and prove strict differentiability + symmetry + identity!
  let S_pt : (Fin 3 → ℂ) → (Fin 3 → ℂ) → Fin 3 → ℂ × ℂ := fun tA tB => S_of_c (F_add C tA tB)
  let G_add : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 10 → ℂ) := fun tA tB => G_of_S (S_pt tA tB)
  let tQ : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun tA tB => q_of_G (G_add tA tB)
  have hG_add_0 : G_add 0 0 = c0 := by dsimp [G_add, S_pt]; rw [F_add_zero, hS_c0, G_of_S_S0Pt]
  obtain ⟨LF10, hLF10⟩ := hF_add_st0
  obtain ⟨LG10, hLG10⟩ := hG_of_c_st0
  have hG_add_st0 : HasStrictFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2)
      (LG10.comp LF10) (0, 0) :=
    HasStrictFDerivAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2)
      (g := fun c => G_of_S (S_of_c c)) ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ))
      (by change HasStrictFDerivAt _ _ (F_add C 0 0); rw [F_add_zero]; exact hLG10) hLF10
  obtain ⟨Lq0, hLq0⟩ := hq0_st
  obtain ⟨Lq1, hLq1⟩ := hq1_st
  obtain ⟨Lq2, hLq2⟩ := hq2_st
  have hq_st0 : HasStrictFDerivAt q_of_G (ContinuousLinearMap.pi ![Lq0, Lq1, Lq2]) c0 := by
    rw [hasStrictFDerivAt_pi]; intro j; fin_cases j <;> [exact hLq0; exact hLq1; exact hLq2]
  have htQ_st0_raw : HasStrictFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => tQ p.1 p.2)
      ((ContinuousLinearMap.pi ![Lq0, Lq1, Lq2]).comp (LG10.comp LF10)) (0, 0) :=
    HasStrictFDerivAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2)
      (g := q_of_G) ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ))
      (by change HasStrictFDerivAt _ _ (G_add 0 0); rw [hG_add_0]; exact hq_st0) hG_add_st0
  have hMF_det_cont0 : ContinuousAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (MFMat C p.1 p.2).det) (0, 0) :=
    (matrix_det_hasStrictFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MFMat C p.1 p.2) (0, 0) hMF_st0).choose_spec.continuousAt
  have hMG_det_cont0 : ContinuousAt (fun c => (MGMat (S_of_c c)).det) c0 :=
    (matrix_det_hasStrictFDerivAt (fun c => MGMat (S_of_c c)) c0 hMG_st0).choose_spec.continuousAt
  have hF_cont0 : ContinuousAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (0, 0) := hLF10.continuousAt
  have hG_cont0 : ContinuousAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2) (0, 0) := hG_add_st0.continuousAt
  have hD_c0_ne : (cubicDetPoly c0).eval 2 ≠ 0 := by rw [cubicDetPoly_c0_eval_two]; norm_num
  let rS : ℝ := min (min rS0 rS1) rS2
  let rq : ℝ := min (min rq0 rq1) rq2
  let δq : ℝ := min (min δq0 δq1) δq2
  have hrS : 0 < rS := by dsimp [rS]; positivity
  have hrq : 0 < rq := by dsimp [rq]; positivity
  have hδq : 0 < δq := by dsimp [δq]; positivity
  have hnhds_pair : ({ p : (Fin 3 → ℂ) × (Fin 3 → ℂ) | (MFMat C p.1 p.2).det ≠ 0 } ∩
      { p | F_add C p.1 p.2 ∈ Metric.ball c0 rS } ∩
      { p | (MGMat (S_pt p.1 p.2)).det ≠ 0 } ∩
      { p | G_add p.1 p.2 ∈ Metric.ball c0 rq } ∩
      { p | (cubicDetPoly (F_add C p.1 p.2)).eval 2 ≠ 0 } ∩
      { p | (cubicDetPoly (G_add p.1 p.2)).eval 2 ≠ 0 } ∩
      (Metric.ball (0 : Fin 3 → ℂ) (min C.r₀ δq) ×ˢ Metric.ball (0 : Fin 3 → ℂ) (min C.r₀ δq))) ∈ 𝓝 ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)) := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact hMF_det_cont0.preimage_mem_nhds (isOpen_ne.mem_nhds (MFMat_zero_det_ne C))
    · exact hF_cont0.preimage_mem_nhds (by rw [F_add_zero]; exact Metric.ball_mem_nhds c0 hrS)
    · have hMG_nhds_c0 : { c : Fin 10 → ℂ | (MGMat (S_of_c c)).det ≠ 0 } ∈ 𝓝 c0 :=
        hMG_det_cont0.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hS_c0]; exact MGMat_S0Pt_det_ne))
      exact hF_cont0.preimage_mem_nhds (by rw [F_add_zero]; exact hMG_nhds_c0)
    · exact hG_cont0.preimage_mem_nhds (by rw [hG_add_0]; exact Metric.ball_mem_nhds c0 hrq)
    · have hDF_cont : ContinuousAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (cubicDetPoly (F_add C p.1 p.2)).eval 2) (0, 0) := by
        rw [show (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (cubicDetPoly (F_add C p.1 p.2)).eval 2) =
            (fun c => (cubicDetPoly c).eval 2) ∘ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) from
          funext fun _ => rfl]
        exact (cubicDetPoly_eval_continuous 2).continuousAt.comp hF_cont0
      exact hDF_cont.preimage_mem_nhds
        (isOpen_ne.mem_nhds (by rw [F_add_zero]; exact hD_c0_ne))
    · have hDG_cont : ContinuousAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (cubicDetPoly (G_add p.1 p.2)).eval 2) (0, 0) := by
        rw [show (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (cubicDetPoly (G_add p.1 p.2)).eval 2) =
            (fun c => (cubicDetPoly c).eval 2) ∘ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2) from
          funext fun _ => rfl]
        exact (cubicDetPoly_eval_continuous 2).continuousAt.comp hG_cont0
      exact hDG_cont.preimage_mem_nhds
        (isOpen_ne.mem_nhds (by rw [hG_add_0]; exact hD_c0_ne))
    · exact (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (lt_min C.hr₀ hδq), Metric.mem_ball_self (lt_min C.hr₀ hδq)⟩
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds_pair
  have hmem_pair : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ₀, ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) δ₀,
      (tA, tB) ∈ Metric.ball ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)) δ₀ := fun tA htA tB htB => by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp htA) (Metric.mem_ball.mp htB)
  have hF_symm_δ0 : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ₀, ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) δ₀,
      F_add C tA tB = F_add C tB tA := by
    intro tA htA tB htB
    have h1 := hδ₀_sub (hmem_pair tA htA tB htB)
    have h2 := hδ₀_sub (hmem_pair tB htB tA htA)
    have htA_r : ∀ j, tA j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tA j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using h1.2.1) (min_le_left _ _))
    have htB_r : ∀ j, tB j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using h1.2.2) (min_le_left _ _))
    exact F_add_symm C htA_r htB_r h1.1.1.1.1.1.1 h2.1.1.1.1.1.1
  have htQ_zero_left : ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) δ₀, tQ 0 tB = tB := by
    intro tB htB
    have h1 := hδ₀_sub (hmem_pair 0 (Metric.mem_ball_self hδ₀) tB htB)
    have htB_r : ∀ j, tB j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using h1.2.2) (min_le_left _ _))
    have htB_q : ∀ j, ‖tB j‖ < δq := fun j =>
      lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using h1.2.2) (min_le_right _ _))
    obtain ⟨hc0, hA, hD, _, h2, h3, h6⟩ := F_add_props C (tA := 0) (fun _ => Metric.mem_ball_self C.hr₀) htB_r h1.1.1.1.1.1.1
    have hF_in_S : F_add C 0 tB ∈ Metric.ball c0 rS := h1.1.1.1.1.1.2
    have hS_F : ∀ s : Fin 3, evalV3 (F_add C 0 tB) (S_pt 0 tB s).1 (S_pt 0 tB s).2 1 = 0 := by
      intro s; fin_cases s
      · exact (hS0_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hF_in_S)).2.1
      · exact (hS1_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hF_in_S)).2.1
      · exact (hS2_p _ (Metric.ball_subset_ball (min_le_right _ _) hF_in_S)).2.1
    have hG_eq_F : G_add 0 tB = F_add C 0 tB := by
      have hsol : (MGMat (S_pt 0 tB)).mulVec (fun k => F_add C 0 tB k.succ) = MGRhs (S_pt 0 tB) := by
        rw [MGMat_mulVec_iff _ _ hc0]
        refine ⟨?_, ?_, ?_, h2, h3, h6, hS_F⟩
        · simpa [CanonicalCharts.γ, C.hw0_0] using hA 0
        · simpa [CanonicalCharts.γ, C.hw1_0] using hA 1
        · simpa [CanonicalCharts.γ, C.hw2_0] using hA 2
      have hu := solveLinear9_unique h1.1.1.1.1.2 hsol
      ext k; dsimp only [G_add]; unfold G_of_S F_add
      exact Fin.cases (by rw [Fin.cons_zero, Fin.cons_zero])
        (fun i => by rw [Fin.cons_succ, Fin.cons_succ]; exact (congrFun hu i).symm) k
    have hG_in_rq : G_add 0 tB ∈ Metric.ball c0 rq := h1.1.1.1.2
    ext j; dsimp [tQ, q_of_G]
    fin_cases j
    · exact (hq0_u (G_add 0 tB) (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hG_in_rq)
        (tB 0) (lt_of_lt_of_le (htB_q 0) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (by rw [hG_eq_F]; exact hD 0)).symm
    · exact (hq1_u (G_add 0 tB) (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hG_in_rq)
        (tB 1) (lt_of_lt_of_le (htB_q 1) (le_trans (min_le_left _ _) (min_le_right _ _)))
        (by rw [hG_eq_F]; exact hD 1)).symm
    · exact (hq2_u (G_add 0 tB) (Metric.ball_subset_ball (min_le_right _ _) hG_in_rq)
        (tB 2) (lt_of_lt_of_le (htB_q 2) (min_le_right _ _))
        (by rw [hG_eq_F]; exact hD 2)).symm
  have htQ_zero_right : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ₀, tQ tA 0 = tA := by
    intro tA htA
    have hsym : tQ tA 0 = tQ 0 tA := by
      dsimp [tQ, G_add, S_pt]; rw [hF_symm_δ0 tA htA 0 (Metric.mem_ball_self hδ₀)]
    rw [hsym, htQ_zero_left tA htA]
  have htQ_st0 : HasStrictFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => tQ p.1 p.2)
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) +
        ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)) (0, 0) := by
    set L := (ContinuousLinearMap.pi ![Lq0, Lq1, Lq2]).comp (LG10.comp LF10)
    suffices hL : L = ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) +
        ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) by rwa [← hL]
    have hL1 : ∀ v : Fin 3 → ℂ, L (v, 0) = v := by
      have hcomp := HasFDerivAt.comp (f := fun tA : Fin 3 → ℂ => (tA, (0 : Fin 3 → ℂ)))
        (g := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => tQ p.1 p.2) (0 : Fin 3 → ℂ) htQ_st0_raw.hasFDerivAt
        ((hasFDerivAt_id (0 : Fin 3 → ℂ)).prodMk (hasFDerivAt_const (0 : Fin 3 → ℂ) 0))
      have hev : (fun tA => tQ tA 0) =ᶠ[𝓝 (0 : Fin 3 → ℂ)] id := by
        filter_upwards [Metric.ball_mem_nhds 0 hδ₀] with tA htA; exact htQ_zero_right tA htA
      have hu := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id 0)
      intro v; simpa using congrArg (fun f : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => f v) hu
    have hL2 : ∀ w : Fin 3 → ℂ, L (0, w) = w := by
      have hcomp := HasFDerivAt.comp (f := fun tB : Fin 3 → ℂ => ((0 : Fin 3 → ℂ), tB))
        (g := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => tQ p.1 p.2) (0 : Fin 3 → ℂ) htQ_st0_raw.hasFDerivAt
        ((hasFDerivAt_const (0 : Fin 3 → ℂ) 0).prodMk (hasFDerivAt_id (0 : Fin 3 → ℂ)))
      have hev : (fun tB => tQ 0 tB) =ᶠ[𝓝 (0 : Fin 3 → ℂ)] id := by
        filter_upwards [Metric.ball_mem_nhds 0 hδ₀] with tB htB; exact htQ_zero_left tB htB
      have hu := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id 0)
      intro w; simpa using congrArg (fun f : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => f w) hu
    apply ContinuousLinearMap.ext; rintro ⟨v, w⟩
    have hsp : (v, w) = (v, (0 : Fin 3 → ℂ)) + ((0 : Fin 3 → ℂ), w) := by ext <;> simp
    rw [hsp, map_add, hL1 v, hL2 w]; simp
  let shearEquiv : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) ≃L[ℂ] ((Fin 3 → ℂ) × (Fin 3 → ℂ)) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) + ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)))
      ((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).prod
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) - ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)))
      (fun ⟨v, w⟩ => by ext <;> simp) (fun ⟨v, w⟩ => by ext <;> simp)
  let Φ : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ) := fun p => (p.1, tQ p.1 p.2)
  have hΦ_st : HasStrictFDerivAt Φ (shearEquiv : _ →L[ℂ] _) (0, 0) :=
    hasStrictFDerivAt_fst.prodMk htQ_st0
  let hΦ := hΦ_st.toOpenPartialHomeomorph Φ
  obtain ⟨rΦ, hrΦ, hrΦ_sub⟩ := Metric.isOpen_iff.mp hΦ.open_source (0, 0)
    hΦ_st.mem_toOpenPartialHomeomorph_source
  -- Choose δ so that 2 * δ ≤ min(min(δ₀, rΦ), min(C.r₀, δq))!
  let δ : ℝ := (min (min δ₀ rΦ) (min C.r₀ δq)) / 2
  have hδ_pos : 0 < δ := div_pos (lt_min (lt_min hδ₀ hrΦ) (lt_min C.hr₀ hδq)) two_pos
  have h2δ_le_δ0 : 2 * δ ≤ δ₀ := by dsimp [δ]; linarith [min_le_left δ₀ rΦ, min_le_left (min δ₀ rΦ) (min C.r₀ δq)]
  have h2δ_le_rΦ : 2 * δ ≤ rΦ := by dsimp [δ]; linarith [min_le_right δ₀ rΦ, min_le_left (min δ₀ rΦ) (min C.r₀ δq)]
  have hδ_le_r0 : δ ≤ C.r₀ := by dsimp [δ]; linarith [min_le_left C.r₀ δq, min_le_right (min δ₀ rΦ) (min C.r₀ δq)]
  have h2δ_le_r0 : 2 * δ ≤ C.r₀ := by dsimp [δ]; linarith [min_le_left C.r₀ δq, min_le_right (min δ₀ rΦ) (min C.r₀ δq)]
  have hball_2δ : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
      (tA, tB) ∈ Metric.ball ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)) δ₀ := fun tA htA tB htB =>
    hmem_pair tA (Metric.ball_subset_ball h2δ_le_δ0 htA) tB (Metric.ball_subset_ball h2δ_le_δ0 htB)
  have htQ_ball_2δ : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
      ∀ j : Fin 3, tQ tA tB j ∈ Metric.ball 0 C.r₀ := by
    intro tA htA tB htB j
    have hm := hδ₀_sub (hball_2δ tA htA tB htB)
    have hG_in : G_add tA tB ∈ Metric.ball c0 rq := hm.1.1.1.2
    rw [Metric.mem_ball, dist_zero_right]; dsimp [tQ, q_of_G]
    fin_cases j
    · exact lt_of_lt_of_le (hq0_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hG_in)).2 hδq0_le
    · exact lt_of_lt_of_le (hq1_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hG_in)).2 hδq1_le
    · exact lt_of_lt_of_le (hq2_p _ (Metric.ball_subset_ball (min_le_right _ _) hG_in)).2 hδq2_le
  -- 4. Differentiability on ball 0 (2*δ) × ball 0 (2*δ)
  have hF_diff_2δ : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
      DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) := by
    intro tA htA tB htB
    have hm := hδ₀_sub (hball_2δ tA htA tB htB)
    have htA_r : ∀ j, tA j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tA j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA) h2δ_le_r0)
    have htB_r : ∀ j, tB j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htB) h2δ_le_r0)
    have hM_d : ∀ i j : Fin 9, DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MFMat C p.1 p.2 i j) (tA, tB) := by
      intro i j
      have hmon : ∀ k : Fin 3, DifferentiableAt ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => mon3 j.succ (C.γ k (p.1 k) 0) (C.γ k (p.1 k) 1) (C.γ k (p.1 k) 2)) (tA, tB) := fun k =>
        DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 k) (tA, tB)
          ((C.mon3_γ_smooth j.succ k).differentiableOn (by simp) |>.differentiableAt (Metric.isOpen_ball.mem_nhds (htA_r k)))
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).differentiableAt
      have hdd : ∀ k : Fin 3, DifferentiableAt ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => divDiff (fun t => mon3 j.succ (C.γ k t 0) (C.γ k t 1) (C.γ k t 2)) (p.1 k) (p.2 k)) (tA, tB) := fun k =>
        DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (p.1 k, p.2 k)) (tA, tB)
          (divDiff_hasFDerivAt (p := (tA k, tB k)) (C.mon3_γ_smooth j.succ k) (htA_r k) (htB_r k)).differentiableAt
          ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).differentiableAt).prodMk
           (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).differentiableAt))
      fin_cases i
      · exact hmon 0
      · exact hdd 0
      · exact hmon 1
      · exact hdd 1
      · exact hmon 2
      · exact hdd 2
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have hR_d : ∀ i : Fin 9, DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MFRhs C p.1 p.2 i) (tA, tB) := by
      intro i
      have hmon : ∀ k : Fin 3, DifferentiableAt ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => 2 * mon3 0 (C.γ k (p.1 k) 0) (C.γ k (p.1 k) 1) (C.γ k (p.1 k) 2)) (tA, tB) := fun k =>
        (DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 k) (tA, tB)
          ((C.mon3_γ_smooth 0 k).differentiableOn (by simp) |>.differentiableAt (Metric.isOpen_ball.mem_nhds (htA_r k)))
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).differentiableAt).const_mul 2
      have hdd : ∀ k : Fin 3, DifferentiableAt ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => 2 * divDiff (fun t => mon3 0 (C.γ k t 0) (C.γ k t 1) (C.γ k t 2)) (p.1 k) (p.2 k)) (tA, tB) := fun k =>
        (DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (p.1 k, p.2 k)) (tA, tB)
          (divDiff_hasFDerivAt (p := (tA k, tB k)) (C.mon3_γ_smooth 0 k) (htA_r k) (htB_r k)).differentiableAt
          ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).differentiableAt).prodMk
           (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).differentiableAt))).const_mul 2
      fin_cases i
      · exact hmon 0
      · exact hdd 0
      · exact hmon 1
      · exact hdd 1
      · exact hmon 2
      · exact hdd 2
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have hsol := solveLinear9_differentiableAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MFMat C p.1 p.2)
      (fun p => MFRhs C p.1 p.2) (tA, tB) hM_d hR_d hm.1.1.1.1.1.1
    rw [differentiableAt_pi]; refine Fin.cases ?_ fun k => ?_
    · have h0 : (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2 0) = fun _ => (-2 : ℂ) := by
        ext p; unfold F_add; rw [Fin.cons_zero]
      rw [h0]; exact differentiableAt_const (-2 : ℂ)
    · have hk : (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2 k.succ) =
          fun p => solveLinear9 (MFMat C p.1 p.2) (MFRhs C p.1 p.2) k := by
        ext p; unfold F_add; rw [Fin.cons_succ]
      rw [hk]; exact differentiableAt_pi.mp hsol k
  have hS_diff_2δ : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
      ∀ s : Fin 3, DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (S_pt p.1 p.2 s).1) (tA, tB) ∧
        DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (S_pt p.1 p.2 s).2) (tA, tB) := by
    intro tA htA tB htB s
    have hm := hδ₀_sub (hball_2δ tA htA tB htB)
    have hF_in := hm.1.1.1.1.1.2
    have hFd := hF_diff_2δ tA htA tB htB
    fin_cases s
    · have h := hS0_d _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hF_in)
      dsimp only [S_pt, S_of_c]
      exact ⟨DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) h.2 hFd,
        DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) h.1 hFd⟩
    · have h := hS1_d _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hF_in)
      dsimp only [S_pt, S_of_c]
      exact ⟨DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) h.2 hFd,
        DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) h.1 hFd⟩
    · have h := hS2_d _ (Metric.ball_subset_ball (min_le_right _ _) hF_in)
      dsimp only [S_pt, S_of_c]
      exact ⟨DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) h.2 hFd,
        DifferentiableAt.comp (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => F_add C p.1 p.2) (tA, tB) h.1 hFd⟩
  have hG_diff_2δ : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
      DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2) (tA, tB) := by
    intro tA htA tB htB
    have hm := hδ₀_sub (hball_2δ tA htA tB htB)
    have hM_d : ∀ i j : Fin 9, DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MGMat (S_pt p.1 p.2) i j) (tA, tB) := by
      intro i j
      have hmon_S : ∀ s : Fin 3, DifferentiableAt ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => mon3 j.succ (S_pt p.1 p.2 s).1 (S_pt p.1 p.2 s).2 1) (tA, tB) := fun s => by
        obtain ⟨hx, hy⟩ := hS_diff_2δ tA htA tB htB s
        fin_cases j <;> dsimp [mon3] <;> fun_prop
      fin_cases i
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact hmon_S 0
      · exact hmon_S 1
      · exact hmon_S 2
    have hR_d : ∀ i : Fin 9, DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MGRhs (S_pt p.1 p.2) i) (tA, tB) :=
      fun i => by fin_cases i <;> dsimp [MGRhs, mon3] <;> exact differentiableAt_const _
    have hsol := solveLinear9_differentiableAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => MGMat (S_pt p.1 p.2))
      (fun p => MGRhs (S_pt p.1 p.2)) (tA, tB) hM_d hR_d hm.1.1.1.1.2
    rw [differentiableAt_pi]; refine Fin.cases ?_ fun k => ?_
    · have h0 : (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2 0) = fun _ => (-2 : ℂ) := by
        ext p; dsimp only [G_add]; unfold G_of_S; rw [Fin.cons_zero]
      rw [h0]; exact differentiableAt_const (-2 : ℂ)
    · have hk : (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => G_add p.1 p.2 k.succ) =
          fun p => solveLinear9 (MGMat (S_pt p.1 p.2)) (MGRhs (S_pt p.1 p.2)) k := by
        ext p; dsimp only [G_add]; unfold G_of_S; rw [Fin.cons_succ]
      rw [hk]; exact differentiableAt_pi.mp hsol k
  have htQ_diff_2δ : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ),
      DifferentiableAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => tQ p.1 p.2) (tA, tB) := by
    intro tA htA tB htB
    have hm := hδ₀_sub (hball_2δ tA htA tB htB)
    have hG_in := hm.1.1.1.2
    have hGd := hG_diff_2δ tA htA tB htB
    rw [differentiableAt_pi]; intro j; dsimp [tQ, q_of_G]
    fin_cases j
    · exact (hq0_d _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hG_in)).comp (tA, tB) hGd
    · exact (hq1_d _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hG_in)).comp (tA, tB) hGd
    · exact (hq2_d _ (Metric.ball_subset_ball (min_le_right _ _) hG_in)).comp (tA, tB) hGd
  -- 5. Define GoodB tA ⊆ ball 0 (2*δ) (we'll restrict to ball 0 δ at the end so 2*δ covers radial line u • tB!)
  let y0f : ℂ → ℂ := fun t => t / C.w₀ t
  let y1f : ℂ → ℂ := fun t => 1 / t
  let y2f : ℂ → ℂ := fun t => (1 + t) / C.w₂ t
  let GoodB2 : (Fin 3 → ℂ) → Set (Fin 3 → ℂ) := fun tA =>
    { tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ) |
      tB 0 ≠ 0 ∧ tB 1 ≠ 0 ∧
      y0f (tB 0) ≠ y1f (tB 1) ∧
      (tA 0 ≠ 0 → y0f (tB 0) ≠ y0f (tA 0) ∧ y1f (tB 1) ≠ y0f (tA 0)) ∧
      (tA 1 ≠ 0 → y0f (tB 0) ≠ y1f (tA 1) ∧ y1f (tB 1) ≠ y1f (tA 1)) ∧
      y2f (tB 2) ≠ y2f (tA 2) ∧
      tQ tA tB 0 ≠ 0 ∧ tQ tA tB 1 ≠ 0 ∧ tQ tA tB 2 ≠ 0 ∧
      y0f (tQ tA tB 0) ≠ y1f (tQ tA tB 1) }
  let GoodB : (Fin 3 → ℂ) → Set (Fin 3 → ℂ) := fun tA => GoodB2 tA ∩ Metric.ball (0 : Fin 3 → ℂ) δ
  have hGoodB2_open : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * δ), IsOpen (GoodB2 tA) := by
    intro tA htA
    have hy0_c : ContinuousOn y0f (Metric.ball 0 C.r₀ \ {0}) :=
      continuousOn_id.div (C.hw0_sm.continuousOn.mono Set.sdiff_subset) fun t ht => (C.hw0_nz t ht.1 ht.2).1
    have hy1_c : ContinuousOn y1f ({0}ᶜ) := continuousOn_const.div continuousOn_id fun _ ht => ht
    have hy2_c : ContinuousOn y2f (Metric.ball 0 C.r₀) :=
      (continuousOn_const.add continuousOn_id).div C.hw2_sm.continuousOn fun t ht => (C.hw2_nz t ht).1
    rw [Metric.isOpen_iff]
    intro tB htB
    have htB_m := htB.1
    have htB_r : ∀ j, tB j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htB_m) h2δ_le_r0)
    have htQ_r : ∀ j, tQ tA tB j ∈ Metric.ball 0 C.r₀ := htQ_ball_2δ tA htA tB htB_m
    have htB_c0 : ContinuousAt (fun x : Fin 3 → ℂ => x 0) tB := continuousAt_apply 0 tB
    have htB_c1 : ContinuousAt (fun x : Fin 3 → ℂ => x 1) tB := continuousAt_apply 1 tB
    have htB_c2 : ContinuousAt (fun x : Fin 3 → ℂ => x 2) tB := continuousAt_apply 2 tB
    have htQ_at : ContinuousAt (fun x => tQ tA x) tB :=
      ContinuousAt.comp (f := fun x => (tA, x)) (htQ_diff_2δ tA htA tB htB_m).continuousAt (continuousAt_const.prodMk continuousAt_id)
    have hy0_b0 : ContinuousAt (fun x : Fin 3 → ℂ => y0f (x 0)) tB :=
      ContinuousAt.comp (f := fun x : Fin 3 → ℂ => x 0)
        (hy0_c.continuousAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨htB_r 0, htB.2.1⟩)) htB_c0
    have hy1_b1 : ContinuousAt (fun x : Fin 3 → ℂ => y1f (x 1)) tB :=
      ContinuousAt.comp (f := fun x : Fin 3 → ℂ => x 1)
        (hy1_c.continuousAt (isOpen_ne.mem_nhds htB.2.2.1)) htB_c1
    have hy2_b2 : ContinuousAt (fun x : Fin 3 → ℂ => y2f (x 2)) tB :=
      ContinuousAt.comp (f := fun x : Fin 3 → ℂ => x 2)
        (hy2_c.continuousAt (Metric.isOpen_ball.mem_nhds (htB_r 2))) htB_c2
    have htQ0_at : ContinuousAt (fun x => tQ tA x 0) tB := continuousAt_pi.mp htQ_at 0
    have htQ1_at : ContinuousAt (fun x => tQ tA x 1) tB := continuousAt_pi.mp htQ_at 1
    have htQ2_at : ContinuousAt (fun x => tQ tA x 2) tB := continuousAt_pi.mp htQ_at 2
    have hy0_q0 : ContinuousAt (fun x => y0f (tQ tA x 0)) tB :=
      ContinuousAt.comp (f := fun x => tQ tA x 0)
        (hy0_c.continuousAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨htQ_r 0, htB.2.2.2.2.2.2.2.1⟩)) htQ0_at
    have hy1_q1 : ContinuousAt (fun x => y1f (tQ tA x 1)) tB :=
      ContinuousAt.comp (f := fun x => tQ tA x 1)
        (hy1_c.continuousAt (isOpen_ne.mem_nhds htB.2.2.2.2.2.2.2.2.1)) htQ1_at
    have h_ev : GoodB2 tA ∈ 𝓝 tB := by
      have h1 : Metric.ball (0 : Fin 3 → ℂ) (2 * δ) ∈ 𝓝 tB := Metric.isOpen_ball.mem_nhds htB_m
      have h2 : { x : Fin 3 → ℂ | x 0 ≠ 0 } ∈ 𝓝 tB := htB_c0.preimage_mem_nhds (isOpen_ne.mem_nhds htB.2.1)
      have h3 : { x : Fin 3 → ℂ | x 1 ≠ 0 } ∈ 𝓝 tB := htB_c1.preimage_mem_nhds (isOpen_ne.mem_nhds htB.2.2.1)
      have h4 : { x : Fin 3 → ℂ | y0f (x 0) ≠ y1f (x 1) } ∈ 𝓝 tB :=
        Filter.mem_of_superset ((hy0_b0.sub hy1_b1).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr htB.2.2.2.1)))
          fun _ hx => sub_ne_zero.mp hx
      have h5 : { x : Fin 3 → ℂ | tA 0 ≠ 0 → y0f (x 0) ≠ y0f (tA 0) ∧ y1f (x 1) ≠ y0f (tA 0) } ∈ 𝓝 tB := by
        by_cases h0 : tA 0 ≠ 0
        · filter_upwards [hy0_b0.preimage_mem_nhds (isOpen_ne.mem_nhds (htB.2.2.2.2.1 h0).1),
            hy1_b1.preimage_mem_nhds (isOpen_ne.mem_nhds (htB.2.2.2.2.1 h0).2)] with x hx1 hx2 _
          exact ⟨hx1, hx2⟩
        · exact Filter.Eventually.of_forall fun _ h => absurd h h0
      have h6 : { x : Fin 3 → ℂ | tA 1 ≠ 0 → y0f (x 0) ≠ y1f (tA 1) ∧ y1f (x 1) ≠ y1f (tA 1) } ∈ 𝓝 tB := by
        by_cases h1' : tA 1 ≠ 0
        · filter_upwards [hy0_b0.preimage_mem_nhds (isOpen_ne.mem_nhds (htB.2.2.2.2.2.1 h1').1),
            hy1_b1.preimage_mem_nhds (isOpen_ne.mem_nhds (htB.2.2.2.2.2.1 h1').2)] with x hx1 hx2 _
          exact ⟨hx1, hx2⟩
        · exact Filter.Eventually.of_forall fun _ h => absurd h h1'
      have h7 : { x : Fin 3 → ℂ | y2f (x 2) ≠ y2f (tA 2) } ∈ 𝓝 tB :=
        hy2_b2.preimage_mem_nhds (isOpen_ne.mem_nhds htB.2.2.2.2.2.2.1)
      have h8 : { x : Fin 3 → ℂ | tQ tA x 0 ≠ 0 } ∈ 𝓝 tB :=
        htQ0_at.preimage_mem_nhds (isOpen_ne.mem_nhds htB.2.2.2.2.2.2.2.1)
      have h9 : { x : Fin 3 → ℂ | tQ tA x 1 ≠ 0 } ∈ 𝓝 tB :=
        htQ1_at.preimage_mem_nhds (isOpen_ne.mem_nhds htB.2.2.2.2.2.2.2.2.1)
      have h10 : { x : Fin 3 → ℂ | tQ tA x 2 ≠ 0 } ∈ 𝓝 tB :=
        htQ2_at.preimage_mem_nhds (isOpen_ne.mem_nhds htB.2.2.2.2.2.2.2.2.2.1)
      have h11 : { x : Fin 3 → ℂ | y0f (tQ tA x 0) ≠ y1f (tQ tA x 1) } ∈ 𝓝 tB :=
        Filter.mem_of_superset ((hy0_q0.sub hy1_q1).preimage_mem_nhds
          (isOpen_ne.mem_nhds (sub_ne_zero.mpr htB.2.2.2.2.2.2.2.2.2.2))) fun _ hx => sub_ne_zero.mp hx
      filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11
      exact ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩
    exact Metric.mem_nhds_iff.mp h_ev
  have hδ_le_2δ : δ ≤ 2 * δ := by linarith only [hδ_pos]
  have hGoodB_dense : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) δ,
      ∀ W : Set (Fin 3 → ℂ), IsOpen W → (W ∩ Metric.ball (0 : Fin 3 → ℂ) δ).Nonempty →
        (W ∩ GoodB tA).Nonempty := by
    intro tA htA W hW ⟨w₀, hw₀W, hw₀B⟩
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp (hW.inter Metric.isOpen_ball) w₀ ⟨hw₀W, hw₀B⟩
    have hsrc : Metric.ball (0 : Fin 3 → ℂ) δ ×ˢ Metric.ball w₀ ρ ⊆ hΦ.source := fun p hp => by
      apply hrΦ_sub; rw [Metric.mem_ball, Prod.dist_eq]
      have h1 : dist p.1 0 < δ := Metric.mem_ball.mp hp.1
      have h2 : dist p.2 0 < δ := Metric.mem_ball.mp (hρ_sub hp.2).2
      exact max_lt (by linarith only [h1, hδ_pos, h2δ_le_rΦ]) (by linarith only [h2, hδ_pos, h2δ_le_rΦ])
    have himg_open : IsOpen (hΦ '' (Metric.ball (0 : Fin 3 → ℂ) δ ×ˢ Metric.ball w₀ ρ)) :=
      hΦ.isOpen_image_of_subset_source (Metric.isOpen_ball.prod Metric.isOpen_ball) hsrc
    have hmem_img : (tA, tQ tA w₀) ∈ hΦ '' (Metric.ball (0 : Fin 3 → ℂ) δ ×ˢ Metric.ball w₀ ρ) :=
      ⟨(tA, w₀), ⟨htA, Metric.mem_ball_self hρ⟩, rfl⟩
    obtain ⟨ρQ, hρQ, hρQ_sub⟩ := Metric.isOpen_iff.mp himg_open (tA, tQ tA w₀) hmem_img
    obtain ⟨q0', hq0'_b, hq0'_ne⟩ := complex_abel_pick_ne (tQ tA w₀ 0) ρQ hρQ {0}
    have hq0'_nz : q0' ≠ 0 := by simpa using hq0'_ne
    obtain ⟨q1', hq1'_b, hq1'_ne⟩ := complex_abel_pick_ne (tQ tA w₀ 1) ρQ hρQ {0, (y0f q0')⁻¹}
    have hq1'_nz : q1' ≠ 0 := fun h => hq1'_ne (by simp [h])
    have hq01_ne : y0f q0' ≠ y1f q1' := fun h => hq1'_ne (by
      have h1 : q1' = (y0f q0')⁻¹ := by dsimp [y1f] at h; rw [h]; field_simp [hq1'_nz]
      simp [h1])
    obtain ⟨q2', hq2'_b, hq2'_ne⟩ := complex_abel_pick_ne (tQ tA w₀ 2) ρQ hρQ {0}
    have hq2'_nz : q2' ≠ 0 := by simpa using hq2'_ne
    let q' : Fin 3 → ℂ := ![q0', q1', q2']
    have hq'_mem : (tA, q') ∈ hΦ '' (Metric.ball (0 : Fin 3 → ℂ) δ ×ˢ Metric.ball w₀ ρ) := by
      apply hρQ_sub; rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      refine max_lt hρQ ?_; rw [dist_pi_lt_iff hρQ]
      intro j; fin_cases j <;> [exact Metric.mem_ball.mp hq0'_b; exact Metric.mem_ball.mp hq1'_b; exact Metric.mem_ball.mp hq2'_b]
    obtain ⟨⟨tA', tB₁⟩, ⟨_, htB₁_b⟩, hEqΦ⟩ := hq'_mem
    have htA'_eq : tA' = tA := congrArg Prod.fst hEqΦ
    rw [htA'_eq] at hEqΦ
    have htQ_tB1 : tQ tA tB₁ = q' := congrArg Prod.snd hEqΦ
    have htQ1_r : ∀ j, tQ tA tB₁ j ∈ Metric.ball 0 C.r₀ :=
      htQ_ball_2δ tA (Metric.ball_subset_ball hδ_le_2δ htA) tB₁ (Metric.ball_subset_ball hδ_le_2δ (hρ_sub htB₁_b).2)
    have htQ_at : ContinuousAt (fun x => tQ tA x) tB₁ :=
      ContinuousAt.comp (f := fun x => (tA, x))
        (htQ_diff_2δ tA (Metric.ball_subset_ball hδ_le_2δ htA) tB₁ (Metric.ball_subset_ball hδ_le_2δ (hρ_sub htB₁_b).2)).continuousAt
        (continuousAt_const.prodMk continuousAt_id)
    have hy0_c : ContinuousOn y0f (Metric.ball 0 C.r₀ \ {0}) :=
      continuousOn_id.div (C.hw0_sm.continuousOn.mono Set.sdiff_subset) fun t ht => (C.hw0_nz t ht.1 ht.2).1
    have hy1_c : ContinuousOn y1f ({0}ᶜ) := continuousOn_const.div continuousOn_id fun _ ht => ht
    have hQ_open_nhds : ({ x : Fin 3 → ℂ | tQ tA x 0 ≠ 0 ∧ tQ tA x 1 ≠ 0 ∧ tQ tA x 2 ≠ 0 ∧
        y0f (tQ tA x 0) ≠ y1f (tQ tA x 1) } ∩ Metric.ball w₀ ρ) ∈ 𝓝 tB₁ := by
      have htQ0_at : ContinuousAt (fun x => tQ tA x 0) tB₁ := continuousAt_pi.mp htQ_at 0
      have htQ1_at : ContinuousAt (fun x => tQ tA x 1) tB₁ := continuousAt_pi.mp htQ_at 1
      have htQ2_at : ContinuousAt (fun x => tQ tA x 2) tB₁ := continuousAt_pi.mp htQ_at 2
      have h0 := htQ0_at.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [htQ_tB1]; exact hq0'_nz))
      have h1 := htQ1_at.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [htQ_tB1]; exact hq1'_nz))
      have h2 := htQ2_at.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [htQ_tB1]; exact hq2'_nz))
      have hy0_at : ContinuousAt (fun x => y0f (tQ tA x 0)) tB₁ :=
        ContinuousAt.comp (f := fun x => tQ tA x 0)
          (hy0_c.continuousAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨htQ1_r 0, by rw [htQ_tB1]; exact hq0'_nz⟩))
          htQ0_at
      have hy1_at : ContinuousAt (fun x => y1f (tQ tA x 1)) tB₁ :=
        ContinuousAt.comp (f := fun x => tQ tA x 1)
          (hy1_c.continuousAt (isOpen_ne.mem_nhds (by rw [htQ_tB1]; exact hq1'_nz)))
          htQ1_at
      have h01 : { x | y0f (tQ tA x 0) ≠ y1f (tQ tA x 1) } ∈ 𝓝 tB₁ :=
        Filter.mem_of_superset ((hy0_at.sub hy1_at).preimage_mem_nhds
          (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [htQ_tB1]; exact hq01_ne)))) fun _ hx => sub_ne_zero.mp hx
      filter_upwards [h0, h1, h2, h01, Metric.isOpen_ball.mem_nhds htB₁_b] with x hx0 hx1 hx2 hx01 hxb
      exact ⟨⟨hx0, hx1, hx2, hx01⟩, hxb⟩
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hQ_open_nhds
    have hy0_pre : ∀ c : ℂ, ∃ S : Finset ℂ, ∀ z ∈ Metric.ball 0 C.r₀, z ≠ 0 → y0f z = c → z ∈ S := fun c => by
      by_cases h : ∃ z₀ ∈ Metric.ball 0 C.r₀, z₀ ≠ 0 ∧ y0f z₀ = c
      · obtain ⟨z₀, hz0b, hz0nz, hz0eq⟩ := h
        exact ⟨{z₀}, fun z hzb hznz hzeq => Finset.mem_singleton.mpr (C.hy0_inj z hzb z₀ hz0b hznz hz0nz (hzeq.trans hz0eq.symm))⟩
      · push Not at h; exact ⟨∅, fun z hzb hznz hzeq => absurd hzeq (h z hzb hznz)⟩
    obtain ⟨S_b0_a1, hS_b0_a1⟩ := hy0_pre (y1f (tA 1))
    obtain ⟨b0, hb0_b, hb0_ne⟩ := complex_abel_pick_ne (tB₁ 0) ρ₁ hρ₁ ({0, tA 0} ∪ S_b0_a1)
    have hb0_nz : b0 ≠ 0 := fun h => hb0_ne (by simp [h])
    have hb0_ne_a0 : b0 ≠ tA 0 := fun h => hb0_ne (by simp [h])
    have hb0_notS : b0 ∉ S_b0_a1 := fun h => hb0_ne (by simp [h])
    obtain ⟨b1, hb1_b, hb1_ne⟩ := complex_abel_pick_ne (tB₁ 1) ρ₁ hρ₁ {0, tA 1, (y0f b0)⁻¹, (y0f (tA 0))⁻¹}
    have hb1_nz : b1 ≠ 0 := fun h => hb1_ne (by simp [h])
    have hb1_ne_a1 : b1 ≠ tA 1 := fun h => hb1_ne (by simp [h])
    have hb1_ne_b0 : y0f b0 ≠ y1f b1 := fun h => hb1_ne (by
      have h1 : b1 = (y0f b0)⁻¹ := by dsimp [y1f] at h; rw [h]; field_simp [hb1_nz]
      simp [h1])
    have hb1_ne_a0 : y1f b1 ≠ y0f (tA 0) := fun h => hb1_ne (by
      have h1 : b1 = (y0f (tA 0))⁻¹ := by dsimp [y1f] at h; rw [← h]; field_simp [hb1_nz]
      simp [h1])
    obtain ⟨b2, hb2_b, hb2_ne⟩ := complex_abel_pick_ne (tB₁ 2) ρ₁ hρ₁ {tA 2}
    have hb2_ne_a2 : b2 ≠ tA 2 := by simpa using hb2_ne
    let tB : Fin 3 → ℂ := ![b0, b1, b2]
    have htB_in_ρ1 : tB ∈ Metric.ball tB₁ ρ₁ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hρ₁]
      intro j; fin_cases j <;> [exact Metric.mem_ball.mp hb0_b; exact Metric.mem_ball.mp hb1_b; exact Metric.mem_ball.mp hb2_b]
    have htB_m := hρ₁_sub htB_in_ρ1
    have htB_W := hρ_sub htB_m.2
    have htA_r : ∀ j, tA j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tA j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA) hδ_le_r0)
    have htB_r : ∀ j, tB j ∈ Metric.ball 0 C.r₀ := fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htB_W.2) hδ_le_r0)
    refine ⟨tB, htB_W.1, ⟨Metric.ball_subset_ball hδ_le_2δ htB_W.2, hb0_nz, hb1_nz, hb1_ne_b0, ?_, ?_, ?_,
      htB_m.1.1, htB_m.1.2.1, htB_m.1.2.2.1, htB_m.1.2.2.2⟩, htB_W.2⟩
    · intro ha0; exact ⟨fun h => hb0_ne_a0 (C.hy0_inj b0 (htB_r 0) (tA 0) (htA_r 0) hb0_nz ha0 h), hb1_ne_a0⟩
    · intro ha1; exact ⟨fun h => hb0_notS (hS_b0_a1 b0 (htB_r 0) hb0_nz h), fun h => hb1_ne_a1 (by
        dsimp only [tB, y1f] at h; exact inv_injective (by simpa using h))⟩
    · intro h; exact hb2_ne_a2 (C.hy2_inj b2 (htB_r 2) (tA 2) (htA_r 2) h)
  refine ⟨⟨δ, hδ_pos, h2δ_le_r0, S_pt, G_add, tQ, fun _ _ => rfl,
    fun tA htA tB htB => (hδ₀_sub (hball_2δ tA htA tB htB)).1.1.1.1.1.1,
    fun tA htA tB htB => (hδ₀_sub (hball_2δ tA htA tB htB)).1.1.1.1.2,
    fun tA htA tB htB => (hδ₀_sub (hball_2δ tA htA tB htB)).1.1.2,
    fun tA htA tB htB => (hδ₀_sub (hball_2δ tA htA tB htB)).1.2,
    ?_, htQ_ball_2δ, ?_,
    fun tA htA => htQ_zero_right tA (Metric.ball_subset_ball h2δ_le_δ0 htA),
    hF_diff_2δ, hS_diff_2δ, hG_diff_2δ, htQ_diff_2δ, hGoodB2_open, hGoodB_dense⟩⟩
  · intro tA htA tB htB s
    have hF_in : F_add C tA tB ∈ Metric.ball c0 rS := (hδ₀_sub (hball_2δ tA htA tB htB)).1.1.1.1.1.2
    fin_cases s
    · exact hS0_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hF_in)
    · exact hS1_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hF_in)
    · exact hS2_p _ (Metric.ball_subset_ball (min_le_right _ _) hF_in)
  · intro tA htA tB htB j
    have hG_in : G_add tA tB ∈ Metric.ball c0 rq := (hδ₀_sub (hball_2δ tA htA tB htB)).1.1.1.2
    fin_cases j
    · exact (hq0_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hG_in)).1
    · exact (hq1_p _ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hG_in)).1
    · exact (hq2_p _ (Metric.ball_subset_ball (min_le_right _ _) hG_in)).1

end BdmtvSplitCartan13.Stage3
