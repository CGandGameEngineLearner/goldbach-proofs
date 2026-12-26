import Mathlib
import Conjectures.Bsd.Stage3AxisCenterL1.Truncate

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

variable (E : Curve) (a D : ℕ)

lemma retraction : embed0 E ≫ proj0 E = 𝟙 _ := by
  apply Hom.ext
  intro R x
  exact vary_same (F := fun i => ((color i).curve E).X KB) 0 0 x

lemma projE_zero : Ec.projE E 0 = proj0 E :=
  E.axisAt_self KB color 0

lemma centerLine : Ec.dLine E D (center a) =
    ((2 * halfIndex a D) • E.theta KB).pull (proj0 E) := by
  rw [Ec.dLine, Ec.wLine, center, ← mul_nsmul, line_diag,
    axis_line E 0 (by rfl), projE_zero, Line.pull_nsmul]
  congr 1
  unfold halfIndex depth
  ring

lemma fullLine : Ec.dLine E D (dbl (center a)) =
    ((4 * halfIndex a D) • E.theta KB).pull (proj0 E) := by
  rw [Ec.dLine, Ec.wLine, dbl, center, ← add_nsmul, ← mul_nsmul,
    line_diag, axis_line E 0 (by rfl), projE_zero, Line.pull_nsmul]
  congr 1
  unfold halfIndex depth
  ring

lemma fullOn : (dbl (center a)).On {0} := by
  have h : (center a).On {0} := by
    rw [center, ← Nat.cast_smul_eq_nsmul ℝ]
    exact (HMat.on_diagId _).smul _
  exact h.add h

variable (T : Tower) [T.Bridge] [T.Levels] [T.Laws]

lemma dbl_eq : dbl (center a) = depth a • ((2 : ℕ) • HMat.diagId {0}) := by
  rw [dbl, center, ← add_nsmul, ← mul_nsmul, two_mul]

lemma pen : T.Pencil (dbl (center a)) (pencil T a false) (pencil T a true) := by
  rw [dbl_eq]
  have h : T.Pencil ((2 : ℕ) • HMat.diagId {0}) (T.sx 0) (T.sz 0 ^ 2) :=
    ⟨T.sx_mem 0, T.pow_mem (T.sz_mem 0) 2, (T.sx_bpf 0).pow_right 2⟩
  exact h.pow _

lemma rep_mem (i : Bool) :
    (embed0 T.E).comap (rep (canonical T) (center a) (pencil T a i) D) ∈
      ((4 * halfIndex a D) • T.E.theta KB).sects := by
  have h : rep (canonical T) (center a) (pencil T a i) D ∈
      (Ec.dLine T.E D (dbl (center a))).sects :=
    T.levelSection_mem D (dbl (center a)) _
  rw [fullLine] at h
  have q := Line.comap_mem _ (embed0 T.E) h
  rw [← Line.pull_comp, retraction, Line.pull_id] at q
  exact q

lemma rep_axis {s : T.A} (hs : s ∈ T.level D (dbl (center a))) :
    (proj0 T.E).comap ((embed0 T.E).comap (T.levelSection D (dbl (center a)) s)) =
      T.levelSection D (dbl (center a)) s := by
  rw [← Space.comp_comap]
  have h : ∀ j ∈ ({0} : Finset ℕ),
      (proj0 T.E ≫ embed0 T.E) ≫ T.E.axis KB color j =
      (𝟙 T.X) ≫ T.E.axis KB color j := by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    change (proj0 T.E ≫ embed0 T.E) ≫ proj0 T.E = (𝟙 T.X) ≫ proj0 T.E
    rw [Category.assoc, retraction, Category.comp_id, Category.id_comp]
  exact T.levelSection_congr (fullOn a) h hs

variable (gs : GaugeSpec T.E)

lemma half_mem (i : Bool) :
    halves T a gs i D ∈ (Ec.dLine T.E D (center a)).sects := by
  rw [centerLine]
  exact Line.comap_mem _ _ (trunc_mem _ _ _ _)

def commonFactor : (Ec.world T.E).Fn :=
  (proj0 T.E).comap (divisor T.E gs (halfIndex a D))

lemma common_mem : commonFactor a D T gs ∈ (Ec.dLine T.E D (center a)).sects := by
  rw [centerLine]
  exact Line.comap_mem _ _ (divisor_mem ..)

lemma pen_level (hD : 0 < D) (i : Bool) :
    pencil T a i ∈ T.level D (dbl (center a)) := by
  rw [dbl_eq]
  cases i
  · exact T.pow_level hD (T.sx_level hD 0) _
  · exact T.pow_level hD (T.pow_level hD (T.sz_level hD 0) 2) _

lemma split_axis (hD : 0 < D) (i : Bool)
    {R : LR KB} (x : Ec.world T.E R) (hx : Tube T.E a D x) :
    rep (canonical T) (center a) (pencil T a i) D x =
      halves T a gs i D x * commonFactor a D T gs x := by
  rw [Tube, projE_zero] at hx
  have he : (proj0 T.E).comap ((embed0 T.E).comap
      (rep (canonical T) (center a) (pencil T a i) D)) =
      rep (canonical T) (center a) (pencil T a i) D :=
    rep_axis a D T (pen_level a D T hD i)
  exact (congrArg (Fn.eval x) he.symm).trans
    (trunc_apply T.E gs _ _ (rep_mem a D T i) (proj0 T.E x) hx)

lemma build (h : CenterBounds T a gs) : AxisAt (T := T) a gs := by
  obtain ⟨C,hC⟩ := h.cost
  have good (i : Bool) : LitMult.Good gs (center a) (halves T a gs i) C :=
    ⟨(HMat.Graded.diagId _).nsmul _, Eventually.of_forall fun D =>
      half_mem a D T gs i, h.definedOver i, hC i⟩
  exact ⟨C, ⟨pencil T a, pen a T, halves T a gs, good,
    divFilter.eventually_pos.mono fun D hD =>
      ⟨commonFactor a D T gs, common_mem a D T gs, split_axis a D T gs hD⟩⟩,
    h.stable⟩

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof
end

