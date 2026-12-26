import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.RecordRays
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.ColdPrint
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TraceStage

/- A single sequence of finite-alphabet experiments serves all wires. -/

noncomputable section

namespace Conjectures.Bsd.BookModel

open Filter Stamp

def bareSites : Decor Empty where
  alpha _ := Unit
  site := Empty.elim
  dir := Print.Trapezoid.e₁
  unit := Print.Trapezoid.norm_e₁

theorem source_exists : Nonempty PositiveGeo.Source := by
  let u := (hyperfilter ℕ).map (ULift.up : ℕ → ULift.{1} ℕ)
  have h : Tendsto (ULift.down : ULift.{1} ℕ → ℕ) (u : Filter _) atTop := by
    change Filter.map (ULift.down : ULift.{1} ℕ → ℕ) (Filter.map ULift.up (hyperfilter ℕ)) ≤ atTop
    rw [Filter.map_map]
    exact (show Filter.map id (hyperfilter ℕ) ≤ atTop by
      rw [Filter.map_id]
      exact Nat.hyperfilter_le_atTop)
  obtain ⟨F, works, test⟩ := Cold.exists_printer u bareSites
  exact ⟨(F.rays test rfl h).viaSky⟩

theorem paged_exists : ∃ T : LowerWaveDV1.BookStage, LowerWaveDV1.Paged T := by
  obtain ⟨S⟩ := source_exists
  exact ⟨S.stage, S.paged⟩

end Conjectures.Bsd.BookModel
