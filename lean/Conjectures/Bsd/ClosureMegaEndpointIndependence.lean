import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- Audit of the universal quantification over GaugeSpec in the exported
endpoint statement. The field isOver has no accompanying existence law.
All other fields of the input gauge are left intact. -/
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.SeedEcTower
open Filter

namespace EndpointLabelAudit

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

private theorem infinity_site (E : Curve) :
    Endpoint.Site (E := E) (fun _ => none) (0 : E.Point KB) := by
  intro Q h
  cases Q with
  | zero => rfl
  | some x y _ =>
    have hx := h LitMult.Coord.X
    change some x = none at hx
    contradiction

end EndpointLabelAudit

open EndpointLabelAudit

theorem Conjectures.Bsd.ClosureMegaEndpointIndependence : (∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI] [Conjectures.Bsd.MegaC14C15.Arithmetic] [Conjectures.Bsd.MegaC14C15.Endpoint.Splitting] [Conjectures.Bsd.MegaC14C15.Endpoint.Descent], Conjectures.Bsd.MegaC14C15.Mix.Independence) := by
  intro _ _ split _
  constructor
  intro T W a _ _ _ _ gs hd bm M _ _ _ ha _
  obtain ⟨_, choosePair⟩ := split.split T (excluded gs) bm ha
  obtain ⟨pair⟩ := choosePair (fun _ => 0) (fun _ => 11) (fun _ _ => none)
    (fun _ => 0) (fun _ => by decide) (fun _ => infinity_site T.E) (by simp)
  exact (no_good gs (pair.good false)).elim
