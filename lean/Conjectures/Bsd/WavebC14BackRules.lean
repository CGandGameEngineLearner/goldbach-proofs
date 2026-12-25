import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
import Conjectures.Bsd.ClosureMegaBackApi
import Conjectures.Bsd.WavebC14BackRules.H

/-!
Back rules for the dual sheet category.
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/BSD/RADCOM/Cat/{Hom,Builder/Opposite,Builder/Mirror}.lean.
The helper module builds the opposite sheet from the reversed seed by the Barr
simulation; the merged ClosureMegaBackApi turns the mirror into the lawful back kit.
The other three fields hold by definition.
-/

theorem Conjectures.Bsd.WavebC14BackRules : (Conjectures.Bsd.LowerWaveBV1.C14BackGenericTheory) := by
  have hm : Conjectures.Bsd.MegaC14C15.Sheet.MirrorExists := by
    constructor
    intro C
    obtain ⟨D, ob, arr, perp, orth, h⟩ := WavebC14BackRulesAux.mirrorBase C
    exact ⟨⟨D, ob, arr, perp, orth⟩,
      { arr_on := h.arr_on
        ob_zero := h.ob_zero
        ob_plus := h.ob_plus
        arr_id := h.arr_id
        arr_comp := h.arr_comp
        arr_add := h.arr_add
        arr_fst := h.arr_fst
        arr_snd := h.arr_snd
        perp_le := h.perp_le
        orth_le := h.orth_le
        perp_orth := h.perp_orth
        orth_perp := h.orth_perp
        perp_anti := h.perp_anti
        orth_anti := h.orth_anti
        perp_comap := h.perp_comap }⟩
  have api := @Conjectures.Bsd.ClosureMegaBackApi hm
  refine ⟨fun C => api.laws C, ?_, ?_, ?_⟩
  · intro W A X hx
    exact hx.le
  · intro W _ A X _
    rfl
  · intro W _ A X hx
    exact hx.zero_cost
