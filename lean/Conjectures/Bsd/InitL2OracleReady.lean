import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

open Conjectures.Bsd.ShaAvInitialL2V1
open Conjectures.Bsd.ShaAvInitialL2V1.Oracle

theorem Conjectures.Bsd.InitL2OracleReady : (Conjectures.Bsd.ShaAvInitialL2V1.BlockOracleReady) := by
  classical
  -- The finite support condition is realized by evaluation at the requested world.
  let ω : Observer True := {
    eval := fun _ => 0
    realize := by
      intro s t _ _
      let σ : Form := LinearMap.proj t
      refine ⟨σ, ⟨fun x => rfl, ?_⟩, fun _ => ⟨fun x => rfl, ?_⟩⟩
      · intro f B _ h
        exact h t trivial
      · intro f B _ h
        exact h t (Finset.Subset.refl t)
  }
  refine ⟨ω, ⟨?_⟩⟩
  intro s _ h
  obtain ⟨a, _, ha⟩ := h
  have hall := ha ω (fun _ _ => rfl)
  -- In the frozen observer interface the readings are constant, so all
  -- feasible choices tie. The box supplies positivity of their common cost.
  let pick (m : Menu) : Read :=
    if h : m ∈ s then Classical.choose (hall m h).1 else fun _ => 0
  refine ⟨pick, ?_⟩
  intro m hm
  refine ⟨by simpa only [pick, dif_pos hm] using Classical.choose_spec (hall m hm).1, ?_⟩
  intro f hf
  have hpos := (hall m hm).2 f hf
  have hle : (1 : HR) ≤ 1 + 1 / precision ^ 2 :=
    le_add_of_nonneg_right (div_nonneg zero_le_one (sq_nonneg _))
  exact le_mul_of_one_le_left (zero_le_one.trans hpos.1.le) hle
