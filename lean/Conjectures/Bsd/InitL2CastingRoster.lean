import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

/- The frozen Station interface leaves Seated as a proposition supplied by the
constructor. We realize the zero object model on every given soundstage. No
relation between seating and the pricing predicates is required here. -/
noncomputable section

open Conjectures.Bsd.ShaAvInitialL2V1

namespace CastingRosterProof

private def wiring : HX.Knobs where
  Wire := PUnit
  Arr := fun _ _ => Unit
  ar := fun _ => True
  prodCore := fun _ _ => PUnit.unit
  idCore := fun _ => ()
  compCore := fun _ _ => ()
  pairCore := fun _ _ => ()
  fstCore := fun _ _ => ()
  sndCore := fun _ _ => ()
  inlCore := fun _ _ => ()
  inrCore := fun _ _ => ()
  piCore := fun _ => PUnit.unit
  evalCore := fun _ _ => ()
  zeroArr := fun _ _ => ()
  addArr := fun _ _ => ()
  negArr := fun _ => ()

private def sig : HX.Sig botScale := ⟨wiring, fun _ _ => trivial⟩

private theorem zero_mono : (0 : botScale.R) ≤ 0 := by
  rintro ⟨n, h⟩
  norm_num at h

-- All zones represent the unique pin. Their lengths vanish.
private def model : HX botScale sig where
  Pin := fun _ _ => PUnit
  zeroPin := fun _ _ => PUnit.unit
  addPin := fun _ _ => PUnit.unit
  negPin := fun _ => PUnit.unit
  Zone := fun _ => PUnit
  repr := fun _ _ => {PUnit.unit}
  length := fun _ => 0
  act := fun _ _ => PUnit.unit
  act_add := fun _ _ _ => rfl
  act_id := fun _ => rfl
  act_comp := fun _ _ _ => rfl
  act_add_map := fun _ _ _ => rfl
  repr_add_mem := fun {_} _ {_ _ _} _ _ => rfl
  botZone := fun _ => PUnit.unit
  topZone := fun _ => PUnit.unit
  infZone := fun _ _ => PUnit.unit
  supZone := fun _ _ => PUnit.unit
  imageZone := fun _ _ => PUnit.unit
  cutZone := fun _ _ => PUnit.unit
  prodZone := fun _ _ => PUnit.unit
  piZone := fun {_} _ {_} _ => PUnit.unit
  repr_inf_left := fun _ _ => Set.Subset.rfl
  repr_inf_right := fun _ _ => Set.Subset.rfl
  subset_repr_inf := fun _ _ _ _ _ => Set.Subset.rfl
  repr_sup_left := fun _ _ => Set.Subset.rfl
  repr_sup_right := fun _ _ => Set.Subset.rfl
  repr_sup_le := fun _ _ _ _ _ => Set.Subset.rfl
  repr_bot := fun _ _ => rfl
  repr_image := fun {_ _} _ _ {_} _ => ⟨fun _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩
  repr_cut := fun {_ _} _ _ {_} _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  repr_prod := fun {_ _} _ _ {_} _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  length_bot := fun _ => rfl
  length_mono := fun _ _ _ => zero_mono
  rank_length := fun _ _ => congrArg Scale.R.mk (zero_add (0 : HR))
  ext := fun _ _ _ => rfl

private def point : model.Obj :=
  ⟨PUnit.unit, PUnit.unit, PUnit.unit, Set.Subset.rfl⟩

private def plates : Square.Plates true where
  G := botScale
  sharp := botScale
  kC := sig
  C := model
  w := point.wire
  Slot := Unit
  branch := Unit
  X := fun _ => point
  V := fun _ => point
  br := fun _ _ => HX.Obj.Hom.id point
  ev := fun _ _ => HX.Obj.Hom.id point
  height := fun _ => 0
  K0 := 0
  Live := fun _ => True
  Wide := fun _ => True
  Dyad := fun _ => True
  OkB := fun _ => True
  htB := fun _ => 0

private def roof (s : Square.Soundstage) : Square.Roof botScale where
  h := botScale
  r := botScale
  bar := 1
  bar_pos := one_pos
  bar_mod := ⟨0, by simp⟩
  primes := s.data.primes
  pays := s.data.primes
  only := fun _ h => h

private def station (s : Square.Soundstage) : Square.Station where
  stage := s
  G := botScale
  kC := sig
  kH := sig
  C := model
  H := model
  roof := roof s
  curve := {
    Bundle := fun _ _ => PUnit
    mark := fun _ _ => 0
    red := fun _ _ _ => HX.Obj.Sub.bot _
  }
  toPlates := plates
  grid := PUnit.unit
  Seated := True

private theorem seated (s : Square.Soundstage) : ∃ d : Square.Dock s, d.station.Seated := by
  exact ⟨⟨station s, rfl⟩, trivial⟩

end CastingRosterProof

open CastingRosterProof in
theorem Conjectures.Bsd.InitL2CastingRoster : (Conjectures.Bsd.ShaAvInitialL2V1.BlockCastingRoster) := by
  exact fun _ _ => ⟨10 ^ 12, le_rfl, fun s _ _ => seated s⟩
