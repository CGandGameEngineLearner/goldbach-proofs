import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- Audit of the universal quantification over GaugeSpec in the exported
endpoint statement. The field isOver has no accompanying existence law.
All other fields of the input gauge are left intact. -/
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.SeedEcTower
open Filter

namespace EndpointFilterAudit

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

end EndpointFilterAudit

open EndpointFilterAudit

theorem Conjectures.Bsd.ClosureMegaEndpointSplitting : (∀ [Conjectures.Bsd.MegaC14C15.Endpoint.AxisPatch] [Conjectures.Bsd.MegaC14C15.Endpoint.Rectangle] [Conjectures.Bsd.SeedEcTower.CubeLaw] [Conjectures.Bsd.MegaC14C15.Arithmetic], Conjectures.Bsd.MegaC14C15.Endpoint.Splitting) := by
  intro axis _ _ _
  constructor
  intro T _ _ _ gs bm a ha
  obtain ⟨_, ⟨patch⟩⟩ := axis.axis T (excluded gs) bm ha
  exact (no_good gs (patch.good false)).elim
