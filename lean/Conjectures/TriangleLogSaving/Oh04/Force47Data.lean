import Conjectures.TriangleLogSaving.Oh04.WideData
import Conjectures.TriangleLogSaving.Oh04.Queries

namespace OI.Pins
open Finset OE Search

abbrev pick (u x : ℕ) := x < 171 ∧ u.testBit x = true
abbrev can (i : ℕ) (t : Triple) :=
  pick (B i) t.1 ∨ (pick (B i) t.2.1 ∧ pick (B i) t.2.2)

abbrev start : Triple := (46,1,8)
abbrev anchor : Triple := (164,1,99)

lemma six : roots.card = 6 := by decide +kernel
lemma start_root : start ∈ roots := by decide +kernel
lemma anchor_pin : anchor ∈ pins := by decide +kernel

/- None of the wide candidates separates any of the six root triples. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma wide_block : ∀ u ∈ wideMasks, ∀ t ∈ roots,
    ¬ ((pick u t.1 ↔ ¬pick u t.2.1) ∧ (pick u t.1 ↔ ¬pick u t.2.2)) := by
  decide +kernel

lemma apart : ∀ i ∈ P, ∀ t ∈ roots, ¬ (pick (B i) t.2.1 ∧ pick (B i) t.2.2) := by
  decide +kernel

lemma unique : ∀ i ∈ P, ∀ t ∈ roots, pick (B i) t.1 →
    ∀ s ∈ roots, pick (B i) s.1 → t = s := by
  decide +kernel

lemma first : ∀ i ∈ P, ∀ r ∈ roots, pick (B i) r.1 →
    ∀ t ∈ pins, can i t → r = start := by
  decide +kernel

lemma parent : ∀ i ∈ P, pick (B i) 46 → can i anchor → i = 19 := by
  decide +kernel

lemma avoids : ¬pick (B 19) 99 := by decide +kernel

lemma targets : ∀ x ∈ D, pick (B 19) x → ¬pick (B 47) x →
    ∃ t ∈ pins, (t.1 = 46 ∨ t.1 = 164) ∧ t.2.1 = x := by
  decide +kernel

lemma desired : ∀ x ∈ D, pick (B 47) x → x = 46 ∨ x = 164 := by
  decide +kernel

end OI.Pins

