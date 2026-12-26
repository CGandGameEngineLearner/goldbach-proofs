import Mathlib
import Conjectures.Bsd.ClosureStage3AxisFoundation
import Conjectures.Bsd.ClosureC05CouplingInputTheory.Coupling

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.RectProof

open CategoryTheory Filter
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.Mix Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.C05Coupling.Kernel

variable {E : Curve} {a : ℕ}

def axesSet (a : ℕ) := Finset.univ.image (@z a)
def slot (i : Fin a) : HMat ℕ := HMat.diagId {z i}
def mt (m : Fin a → ℕ) (D : ℕ) := D ^ 2 • diagonal z m
def wtest (D : ℕ) (i : Fin a) (c : Coord) := D ^ 2 • dec z (i, c)
def wt (D : ℕ) (i : Fin a) (n : ℕ) := (n * (2 * D ^ 2)) • slot i
def pointAxis (E : Curve) (i : Fin a) := Ec.projE E (z i)
def wallL (i : Fin a) (P : E.Point KB) (r : ℕ) :=
  r • ((E.thetaAt P.toProj).pull (pointAxis E i))
def testL (E : Curve) (D : ℕ) (i : Fin a) (c : Coord) :=
  E.width kbI color (wtest D i c)

theorem distinct : Function.Injective (@z a) := by
  intro i j h
  change 8 * i.val = 8 * j.val at h
  exact Fin.ext (by omega)

theorem mem_axis (i : Fin a) : z i ∈ axesSet a :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem diag_sum : HMat.diagId (axesSet a) = ∑ i : Fin a, slot i := by
  rw [HMat.diagId_eq_sum, axesSet, Finset.sum_image distinct.injOn]
  exact Finset.sum_congr rfl fun i _ => QMat.cov_unitCol _

theorem slot_le (i : Fin a) : slot i ≤ HMat.diagId (axesSet a) :=
  HMat.diagId_mono (Finset.singleton_subset_iff.mpr (mem_axis i))

theorem slot_nonneg (i : Fin a) : 0 ≤ slot i := HMat.diagId_nonneg _

theorem slot_std (i : Fin a) : (slot i).Standard True color :=
  HMat.Standard.diagId _

theorem slot_width (i : Fin a) : (slot i).Width (axesSet a) :=
  (HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr (mem_axis i))

theorem mt_eq (m : Fin a → ℕ) (D : ℕ) :
    mt m D = ∑ i, (D ^ 2 * m i) • slot i := by
  simp only [mt, diagonal, Nat.cast_smul_eq_nsmul, QMat.sq_unitRow,
    Finset.smul_sum, smul_smul, slot]

theorem wt_eq (D : ℕ) (i : Fin a) (c : Coord) : wtest D i c = wt D i c.deg := by
  change D ^ 2 • (((c.deg : ℚ) * 2) • (QMat.unitRow (z i)).sq) = _
  rw [show ((c.deg : ℚ) * 2) = ((c.deg * 2 : ℕ) : ℚ) by simp,
    Nat.cast_smul_eq_nsmul, QMat.sq_unitRow, smul_smul]
  rw [show D ^ 2 * (c.deg * 2) = c.deg * (2 * D ^ 2) by ring] <;> rfl

theorem wtest_std (D : ℕ) (i : Fin a) (c : Coord) :
    (wtest D i c).Standard True color := by
  rw [wt_eq]
  exact (slot_std i).nsmul _

theorem support_mt [CubeLaw] (E : Curve) (m : Fin a → ℕ) (D : ℕ) :
    Conjectures.Bsd.C05Coupling.Kernel.Supported (E := E) (c := color) kbI (axesSet a) (E.width kbI color (mt m D)) (mt m D) := by
  rw [mt_eq]
  have hw : (∑ i, (D ^ 2 * m i) • slot i).Width (axesSet a) :=
    HMat.Width.sum fun i _ => (slot_width i).nsmul (D ^ 2 * m i)
  exact Conjectures.Bsd.C05Coupling.Kernel.Supported.standard (I := kbI) (E := E) (c := color)
    (HMat.Standard.sum fun i _ => (slot_std i).nsmul (D ^ 2 * m i)) hw.on

theorem support_test [CubeLaw] (E : Curve) (D : ℕ) (i : Fin a) (c : Coord) :
    Conjectures.Bsd.C05Coupling.Kernel.Supported (E := E) (c := color) kbI (axesSet a) (testL E D i c) (wtest D i c) := by
  refine Conjectures.Bsd.C05Coupling.Kernel.Supported.standard (I := kbI) (E := E) (c := color) (wtest_std D i c) ?_
  rw [wt_eq]
  exact ((slot_width i).nsmul (c.deg * (2 * D ^ 2))).on

theorem pull_theta (E : Curve) (i : Fin a) :
    (E.theta KB).pull (pointAxis E i) = E.axisLine KB color (z i) := by
  have h (c : Color) (hc : c = color (z i)) :
      ((c.curve E).theta KB).pull (E.axisAt KB c color (z i)) =
        E.axisLine KB color (z i) := by
    subst c
    rw [Curve.axisAt_self] <;> rfl
  exact h .E (colorZ i).symm

theorem test_eq (E : Curve) (D : ℕ) (i : Fin a) (c : Coord) :
    testL E D i c = (2 * D ^ 2) • (c.deg • (E.theta KB).pull (pointAxis E i)) := by
  rw [testL, wt_eq, wt, E.width_nsmul kbI (slot_std i), pull_theta, smul_smul,
    mul_comm (2 * D ^ 2) c.deg, slot, Curve.width_diagId_singleton]

theorem support_wall (i : Fin a) (P : E.Point KB) (r : ℕ) :
    Conjectures.Bsd.C05Coupling.Kernel.Supported (E := E) (c := color) kbI (axesSet a) (wallL i P r) (r • slot i) := by
  constructor
  · apply Curve.HasWidth.nsmul
    change E.HasWidth kbI color
      (((Color.E.curve E).theta KB).pull
        (E.axisAt KB .E color (z i) ≫ Space.translate (-(ofValue (X := E.X KB) P.toProj)))) _
    rw [← E.row_unitRow_any kbI, slot, ← QMat.sq_unitRow]
    exact Curve.HasWidth.theta_affine (E := E) (I := kbI) (a := .E) (markerInt i) (-(ofValue (X := E.X KB) P.toProj))
  · let S := axesSet a
    let j : S := ⟨z i, mem_axis i⟩
    let f : S → ℕ := Subtype.val
    have proj : (E.axes KB color f ≫ E.pad KB color f) ≫ pointAxis E i =
        pointAxis E i := by
      change (E.axes KB color f ≫ E.pad KB color f) ≫
          (E.axis KB color (f j) ≫ E.colorId KB .E (color (f j))) =
        E.axis KB color (f j) ≫ E.colorId KB .E (color (f j))
      rw [← Category.assoc, Category.assoc (E.axes KB color f),
        E.pad_axis KB color (show Function.Injective f from Subtype.val_injective) j] <;> rfl
    rw [wallL, Line.pull_nsmul, ← Line.pull_comp, proj]

theorem mt_large (m : Fin a → ℕ) (D : ℕ) (hm : ∀ i, 10 < m i) :
    (11 * D ^ 2) • HMat.diagId (axesSet a) ≤ mt m D := by
  rw [diag_sum, Finset.smul_sum, mt_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm 11]
  exact nsmul_le_nsmul_left (slot_nonneg i) (Nat.mul_le_mul_left _ (hm i))

theorem pos_cut (m n : Fin a → ℕ) {D : ℕ}
    (hd : 0 < D) (hm : ∀ i, 10 < m i) (hn : ∀ i, n i ≤ 2) :
    (mt m D - ∑ i, wt D i (n i)).PosDefOn (axesSet a) := by
  apply (HMat.posDefOn_diagId (axesSet a)).of_le
  apply le_sub_iff_add_le.mpr
  refine le_trans ?_ (mt_large m D hm)
  rw [diag_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [wt, ← succ_nsmul']
  apply nsmul_le_nsmul_left (slot_nonneg i)
  have hi := Nat.mul_le_mul_right (2 * D ^ 2) (hn i)
  have hD : 0 < D ^ 2 := pow_pos hd _
  omega

theorem pos_pair (m : Fin a → ℕ) {D : ℕ} (hd : 0 < D) (hm : ∀ i, 10 < m i)
    (i : Fin a) (n : ℕ) :
    (mt m D - wt D i n - (wtest D i .X - wt D i n) -
      (wtest D i .Y - wt D i n)).PosDefOn (axesSet a) := by
  apply (HMat.posDefOn_diagId (axesSet a)).of_le
  rw [show mt m D - wt D i n - (wtest D i .X - wt D i n) -
      (wtest D i .Y - wt D i n) =
      mt m D - (wtest D i .X + wtest D i .Y) + wt D i n by abel]
  apply le_add_of_le_of_nonneg _ (nsmul_nonneg (slot_nonneg i) _)
  apply le_sub_iff_add_le.mpr
  refine le_trans ?_ (mt_large m D hm)
  rw [wt_eq, wt_eq, wt, wt, ← add_smul]
  refine le_trans (add_le_add le_rfl (nsmul_le_nsmul_right (slot_le i) _)) ?_
  rw [← succ_nsmul']
  apply nsmul_le_nsmul_left (HMat.diagId_nonneg _)
  have hD : 0 < D ^ 2 := pow_pos hd _
  simp only [Coord.deg]
  omega

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.RectProof
end
