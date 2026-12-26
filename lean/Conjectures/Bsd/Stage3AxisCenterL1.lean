import Mathlib
import Conjectures.Bsd.Stage3AxisCenterL1.Origin

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof

open Filter CategoryTheory
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC03 (RP NF Abs)
open Curve
open scoped Classical

variable (E : Curve)

lemma test_mem (d : LitMult.Coord) (x : Option KB) :
    d.un E (origin E) x ∈ (d.deg • E.theta KB).sects := by
  rw [LitMult.Coord.un]
  refine Submodule.smul_of_tower_mem _ (d.factor E (origin E) x) ?_
  have hd : d.den E KB ∈ (d.deg • E.theta KB).sects :=
    Line.pow_mem (E.sz_mem KB) _
  have hn : d.num E KB ∈ (d.deg • E.theta KB).sects := by
    cases d
    · exact E.sx_mem KB
    · exact E.sy_mem KB
  cases x with
  | none => exact hd
  | some x => exact Submodule.sub_mem _ hn (Submodule.smul_of_tower_mem _ x hd)

lemma testO (d : LitMult.Coord) (i : ℕ) (x : Option KB) :
    Bit (atO (d.form E (origin E) i x)) := by
  rw [atO, LitMult.Coord.form, Hom.comap_apply, Ec.projE,
    (E.axisAt_additive KB .E color i).map_zero]
  have hf : d.factor E (origin E) x = 1 := by
    change ((1 : ℕ) : KB) ^ d.deg * ((1 : ℕ) : KB) = 1
    rw [Nat.cast_one, one_pow, mul_one]
  rw [LitMult.Coord.un, hf, one_smul]
  have hd : d.den E KB (R := LR.self KB) 0 = 0 := by
    have hn : d.deg ≠ 0 := by cases d <;> decide
    exact (Fn.pow_apply (X := E.X KB) (R := LR.self KB)
      (E.sz KB) 0 d.deg).trans (zero_pow hn)
  cases x with
  | none => exact Or.inl hd
  | some x =>
    right
    change d.num E KB (R := LR.self KB) 0 - x • d.den E KB (R := LR.self KB) 0 = 1
    rw [hd, smul_zero, sub_zero]
    cases d <;> rfl

lemma width_eq (d : LitMult.Coord) (i : ℕ) :
    d.width i 2 = (d.deg * 2) • HMat.diagId {i} := by
  rw [LitMult.Coord.width, QMat.sq_unitRow, ← Nat.cast_smul_eq_nsmul ℚ,
    Nat.cast_mul, Nat.cast_ofNat]

lemma k_eq (D : ℕ) (hD : 2 ∣ D) : LitMult.k 2 D = 2 * D^2 := by
  obtain ⟨n,rfl⟩ := hD
  unfold LitMult.k Conjectures.Bsd.RadcomC14C15A.usize
  have e : ((2 : ℚ) : ℝ) * (((2*n : ℕ) : ℝ)) ^ 2 / 8 = ((n^2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Nat.floor_natCast]
  ring

lemma testLine (d : LitMult.Coord) (i : ℕ) (hi : color i = .E)
    (D : ℕ) (hD : 2 ∣ D) :
    Ec.dLine E D (d.width i 2) =
      LitMult.k 2 D • ((d.deg • E.theta KB).pull (Ec.projE E i)) := by
  rw [Ec.dLine, Ec.wLine, width_eq, ← mul_nsmul, line_diag,
    axis_line E i hi, Line.pull_nsmul, ← mul_nsmul, k_eq D hD]
  congr 1
  ring

lemma tests (a : ℕ) : TestAdmissible a (origin E) := by
  intro i d x _
  apply bit_adm
  · rw [width_eq]
    exact (HMat.Graded.diagId _).nsmul _
  · filter_upwards [divFilter.eventually_dvd (show 0 < (2:ℕ) by decide)] with D hd
    rw [testLine E d _ (colorZ i) D hd]
    exact Line.pow_mem (Line.comap_mem _ (Ec.projE E (z i)) (test_mem E d x)) _
  · refine Eventually.of_forall fun D => ?_
    change Bit ((d.form E (origin E) (z i) x ^ LitMult.k 2 D : (Ec.world E).Fn)
      (R := LR.self KB) 0)
    rw [Fn.pow_apply]
    exact bit_pow (testO E d (z i) x) _

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof
end

open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof

theorem Conjectures.Bsd.Stage3AxisCenterL1 : (Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.AxisTask) := by
  intro T _ _ _ a ha
  exact ⟨bounds T a ha, unit_adm T.E, tests T.E a, fun gs h => build a T gs h⟩

