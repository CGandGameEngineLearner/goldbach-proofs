import Conjectures.TriangleLogSaving.Oj02.SepMask
namespace OJ.Nec
open Finset Verify
structure Rule where
  d : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ

def rules : List Rule := [
  ⟨30,9,169,9,169,81⟩, ⟨30,45,169,45,169,81⟩, ⟨30,51,169,51,169,81⟩,
  ⟨30,67,169,67,169,81⟩, ⟨30,96,169,96,169,166⟩, ⟨30,124,169,81,169,124⟩,
  ⟨37,40,148,40,148,100⟩, ⟨37,44,55,44,55,116⟩, ⟨37,51,55,51,55,116⟩,
  ⟨37,77,55,77,55,165⟩, ⟨37,78,55,78,55,116⟩, ⟨37,124,148,100,148,124⟩,
  ⟨37,154,148,154,148,164⟩, ⟨37,170,148,135,148,170⟩, ⟨47,44,164,44,164,99⟩,
  ⟨47,77,46,77,46,113⟩, ⟨47,78,99,164,20,78⟩, ⟨47,79,164,79,164,99⟩,
  ⟨47,95,164,95,164,99⟩, ⟨47,105,164,99,164,105⟩, ⟨103,10,158,10,158,155⟩,
  ⟨103,34,158,34,158,155⟩, ⟨103,67,158,67,158,155⟩, ⟨103,78,158,78,158,155⟩,
  ⟨103,112,158,112,158,160⟩, ⟨103,154,158,112,158,154⟩, ⟨121,34,63,34,63,150⟩,
  ⟨121,61,30,43,61,81⟩, ⟨121,67,63,67,63,150⟩, ⟨121,95,63,85,63,95⟩,
  ⟨173,7,119,7,119,160⟩, ⟨173,9,12,9,12,118⟩, ⟨173,10,83,10,83,135⟩,
  ⟨173,40,90,140,40,142⟩, ⟨173,51,12,51,12,75⟩, ⟨173,77,12,77,12,126⟩,
  ⟨173,112,119,112,119,160⟩]

def bit (w : Rule) (i : ℕ) (b : Bool) (x : ℕ) : Prop :=
  (M i).testBit x = true ∨ (if x = w.v then i = w.d else x = 112 ∧ b = true)

instance (w : Rule) (i : ℕ) (b : Bool) (x : ℕ) : Decidable (bit w i b x) := by
  unfold bit
  infer_instance

def hit (w : Rule) (i : ℕ) (b : Bool) : Prop :=
  (bit w i b w.x ↔ ¬bit w i b w.y) ∧
    (if w.x = w.z then (bit w i b w.x ↔ ¬bit w i b w.t)
     else ¬(bit w i b w.z ↔ ¬bit w i b w.t))

instance (w : Rule) (i : ℕ) (b : Bool) : Decidable (hit w i b) := by
  unfold hit
  infer_instance

def coord (w : Rule) (x : ℕ) : Prop := x ∈ D ∧ (x ∈ X → x = w.v ∨ x = 112)

instance (w : Rule) (x : ℕ) : Decidable (coord w x) := by
  unfold coord
  infer_instance

def sound (w : Rule) : Prop :=
  coord w w.x ∧ coord w w.y ∧ coord w w.z ∧ coord w w.t ∧
    w.x ≠ w.y ∧ w.x ≠ w.t ∧ w.y ≠ w.t ∧
    (w.x ≠ w.z → w.y ≠ w.z ∧ w.t ≠ w.z) ∧
    (N.filter fun i => hit w i false ∨ i ∈ G ∧ hit w i true).card < 2

instance (w : Rule) : Decidable (sound w) := by
  unfold sound
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem checked : ∀ w ∈ rules, sound w := by
  have h : rules.all (fun w => decide (sound w)) = true := by decide +kernel
  exact fun w hw => of_decide_eq_true (List.all_eq_true.mp h w hw)

local instance (i x : ℕ) : Decidable (ban i x) := by
  unfold ban
  infer_instance

set_option maxRecDepth 4096 in
theorem coverage : ∀ d ∈ G, ∀ v ∈ X, ban d v → ∃ w ∈ rules, w.d = d ∧ w.v = v := by
  decide +kernel
end OJ.Nec
