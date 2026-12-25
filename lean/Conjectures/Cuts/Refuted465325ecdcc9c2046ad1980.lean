import Mathlib
import Conjectures.Bsd.ClosureLowerWaveDV1
import Conjectures.Bsd.WavebC14BackRules
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.CohInst

/- The diagonal obstruction in LowerP317GlueEncApi needs a genuine
rank-one object to refute the universal statement. We use the graded
module model from CohInst with its charge replaced by zero. This keeps
its strict structure and makes its slopes multiplicative. -/

noncomputable section

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.LowerWaveDV1
open Conjectures.Bsd.MegaC14C15.Sheet
open Conjectures.Cuts.Refutea63b9703b11a217a31427206

private def flatCharge : G.Charge where
  eval _ := 0
  zero := rfl
  val _ _ := rfl
  map _ _ _ := zero_add _

private abbrev flatModel : Coh := Coh.Over.coh (G := G) {
  Counterexample.ov with
  charge := flatCharge
  pos := fun _ hr hne =>
    (ne_of_lt (Ranked.strict (bot_lt_iff_ne_bot.mpr hne)) (Cut.len_bot.trans hr.symm)).elim
  d_mul := by simp [Charge.obj, flatCharge]
}

-- For zero charge the score is maximized at the full cut or the bottom cut.
private theorem flatSlope (A : G.Ob) :
    flatModel.slope A = (1 : SLaw).scale A.rk := by
  refine Deg.slope_eq fun t => ?_
  rw [SLaw.call_scale _ A.rk_nonneg, SLaw.call_one]
  apply IsGreatest.csSup_eq
  change IsGreatest ((fun X : G.Cut => 0 - t * len X) '' {X | flatModel.Reg A X})
    (A.rk * max (-t) 0)
  have reg {X : G.Cut} (h : X ≤ A.full) : flatModel.Reg A X :=
    ⟨⟨trivial, h⟩, X, h, rfl⟩
  constructor
  · rcases le_total 0 (-t) with h | h
    · exact ⟨A.full, reg le_rfl, by simp [max_eq_left h, mul_comm]⟩
    · exact ⟨⊥, reg bot_le, by simp [max_eq_right h]⟩
  rintro _ ⟨X, hX, rfl⟩
  have hx : X ≤ A.full := (show flatModel.Reg A X from hX).le
  simpa only [zero_sub, neg_mul, Ob.len_full, mul_comm (max (-t) 0)] using
    mul_le_mul (le_max_left (-t) 0) (len_mono hx) X.len_nonneg (le_max_right _ _)

private abbrev flatStrict : flatModel.Strict := by
  let s : Counterexample.W.Strict := inferInstance
  exact { s with }

private theorem flatMetric : flatModel.Metric := by
  refine ⟨(inferInstance : G.Complete), ?_, ?_⟩
  · intro A _
    have hreg (X : G.Cut) : flatModel.Reg A X ↔ X ≤ (show G.Ob from A).full :=
      ⟨fun h => h.le, fun h => ⟨⟨trivial, h⟩, X, h, rfl⟩⟩
    change IsClosed {p : G.Cut × ℝ | flatModel.Reg A p.1 ∧ p.2 ≤ 0}
    simp_rw [hreg]
    exact isClosed_Iic.prod isClosed_Iic
  exact fun {_} _ => ⟨0, fun _ _ => le_rfl⟩

private theorem flatTensor : flatModel.TensorCompat := by
  refine ⟨fun {A B : G.Ob} _ _ => ?_⟩
  have hm : (A * B).rk = A.rk * B.rk := by
    rw [Ob.rk, Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl, Ob.len_full, Ob.len_full]
  erw [flatSlope (A * B), flatSlope A, flatSlope B, SLaw.scale_mul_scale _ _ A.rk_nonneg, one_mul, hm]

private theorem noFlip (W : Coh) [W.Metric] [W.Strict] [W.TensorCompat]
    (A : W.C.Ob) (hA : W.r A = 1) : ¬ RankOneFlipTheory := by
  let _ : BackAPI := ⟨Conjectures.Bsd.WavebC14BackRules.mirror_laws⟩
  -- The three host conditions leave d2 unrestricted.
  let ops : DualFlagOps (Back W.G) := {
    act := fun f _ => anchorFlag f.tgt 0
    add := fun x _ => x
    mul := fun x _ => x
    rr := fun x Y => anchorFlag (x.host * Y) 0
    ll := fun x Y => anchorFlag (Y * x.host) 0
    displ := fun _ _ => 0
    d2 := fun _ _ => 1
    host_act := fun _ _ => rfl
    host_rr := fun _ _ => rfl
    host_ll := fun _ _ => rfl
  }
  intro h
  obtain ⟨f, _, _, _, iso, _⟩ := h.exists_flip ops
  exact one_ne_zero ((iso hA 0 0).trans (dist_self _))

theorem Conjectures.Cuts.Refuted465325ecdcc9c2046ad1980 : ¬ (Conjectures.Bsd.LowerWaveDV1.RankOneFlipTheory) := by
  exact @noFlip flatModel flatMetric flatStrict flatTensor 1 (ProductLength.len_one (C := G))
