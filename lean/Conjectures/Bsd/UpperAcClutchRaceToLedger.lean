import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1

theorem Conjectures.Bsd.UpperAcClutchRaceToLedger : (Conjectures.Bsd.UpperAirClutchV1.TourRace.AcClutchRaceToLedger) := by
  intro I E _ _ L r S θ G R χ K scores hnet hbank htour
  exact ⟨hnet, fun i => (hbank i).wins, fun j => (htour j).wins⟩
