import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- Audit of the universal quantification over GaugeSpec in the exported
endpoint statement. The field isOver has no accompanying existence law.
All other fields of the input gauge are left intact. -/
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.SeedEcTower
open Filter

namespace AxisFailure

private theorem divisor_witness {p : ℕ → Prop}
    (h : ∀ᶠ D in Conjectures.Bsd.RadcomC14C15A.divFilter, p D) :
    ∃ D, 0 < D ∧ p D := by
  change ∃ n : ℕ, 0 < n ∧ ∀ D : ℕ, 0 < D → n ∣ D → p D at h
  obtain ⟨n, hp, hn⟩ := h
  exact ⟨n, hp, hn n hp (dvd_refl n)⟩

private def excluded {E : Curve} (gs : GaugeSpec E) : GaugeSpec E :=
  { gs with isOver := fun _ _ => False }

private theorem no_good {E : Curve} (gs : GaugeSpec E) {W m c}
    (h : LitMult.Good (excluded gs) W m c) : False := by
  obtain ⟨F, hf⟩ := h.isOver
  obtain ⟨_, _, ha⟩ := divisor_witness hf
  exact ha

private noncomputable def emptyGauge (E : Curve) : GaugeSpec E where
  size := fun {_} _ _ _ {_} _ => 0
  isOver := fun _ _ => False
  deck := fun _ _ => 0
  thetaDeck := fun _ _ _ s => s
  normScale := fun _ => 1
  normScale_pos := fun _ => Nat.zero_lt_one
  wallCost := 0
  wallCost_nonneg := le_rfl
  denom := fun _ => 1
  denom_pos := fun _ => Nat.zero_lt_one

private noncomputable def emptyBase (T : Tower) [T.CoreBridge] : BaseMultSpec T where
  baseMult := fun _ _ _ => 0
  baseMult_mem := fun _ _ _ => Submodule.zero_mem _

end AxisFailure

open AxisFailure

theorem Conjectures.Cuts.Refute025e106123ddd336fc99381a : ¬ (∀ [Conjectures.Bsd.MegaC14C15.Arithmetic], Conjectures.Bsd.MegaC14C15.Endpoint.AxisPatch) := by
  intro h
  letI : Arithmetic := ⟨fun E => ⟨emptyGauge E⟩⟩
  have ax : Endpoint.AxisPatch := h
  obtain ⟨T, _, hl, hn, ⟨hb⟩⟩ :=
    Conjectures.Bsd.ClosureP03TowerExistence.exists_tower Conjectures.Bsd.SeedEC.Curve.aux
  letI : T.Laws := hl
  letI : T.Levels := hn
  letI : T.Bridge := hb
  let gs := emptyGauge T.E
  obtain ⟨_, ⟨w⟩⟩ := ax.axis T (excluded gs) (emptyBase T) Nat.zero_lt_one
  exact no_good gs (w.good false)
