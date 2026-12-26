import Conjectures.TriangleLogSaving.Ol04.Test
namespace OL.Bans
open Finset

structure Rule where
  d : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def rules : List Rule := [
  ⟨21,17,80,17,152⟩, ⟨21,28,13,28,108⟩, ⟨21,49,27,49,97⟩,
  ⟨21,95,4,95,125⟩, ⟨21,105,7,26,105⟩, ⟨21,120,86,120,159⟩,
  ⟨21,130,142,74,130⟩, ⟨22,0,124,0,64⟩, ⟨22,17,136,17,88⟩,
  ⟨22,28,136,28,88⟩, ⟨22,49,124,49,64⟩, ⟨22,95,140,90,95⟩,
  ⟨22,120,59,103,120⟩, ⟨22,130,140,90,130⟩, ⟨44,120,165,69,120⟩,
  ⟨44,130,165,65,130⟩, ⟨44,151,165,69,151⟩,
  ⟨96,17,137,17,147⟩, ⟨96,28,137,28,147⟩, ⟨96,120,101,94,120⟩,
  ⟨102,120,158,120,155⟩, ⟨102,151,158,91,151⟩,
  ⟨122,0,73,0,163⟩, ⟨122,17,8,17,129⟩, ⟨122,95,11,34,95⟩,
  ⟨175,0,165,114,151⟩, ⟨176,0,134,92,105⟩]

def guard (d v i u : ℕ) : Prop :=
  (d ≠ 21 → i = 21 → u ∈ allowed 21) ∧
    if d = 175 then (i = 22 → u = 151) ∧ (i = 21 → u ≠ 151)
    else if d = 176 then (i = 22 → u = 105) ∧ (i ≠ 21 → i ≠ 22 → u ≠ 134)
    else (i = d → u = v)

instance (d v i u : ℕ) : Decidable (guard d v i u) := by
  unfold guard
  infer_instance

def hits (w : Rule) (m : ℕ) :=
  (m.testBit w.x != m.testBit w.y) && (m.testBit w.x != m.testBit w.z)

def possible (w : Rule) (i : ℕ) :=
  if i ∈ L then (opts i).any fun u => decide (guard w.d w.v i u) && hits w (RR i u)
  else hits w (R i)

def valid (w : Rule) : Prop :=
  w.x ∈ D ∧ w.y ∈ D ∧ w.z ∈ D ∧ w.x ≠ w.y ∧ w.x ≠ w.z ∧ w.y ≠ w.z ∧
  (I.filter fun i => possible w i).card < 2

instance (w : Rule) : Decidable (valid w) := by
  unfold valid
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : ∀ w ∈ rules, valid w := by
  have h : rules.all (fun w => decide (valid w)) = true := by decide +kernel
  exact fun w hw => of_decide_eq_true (List.all_eq_true.mp h w hw)

def hasRule (d v : ℕ) : Prop := ∃ w ∈ rules, w.d = d ∧ w.v = v

instance (d v : ℕ) : Decidable (hasRule d v) := by
  unfold hasRule
  infer_instance

set_option maxRecDepth 4096 in
theorem coverage : (∀ i ∈ L, ∀ u ∈ opts i, u ∉ allowed i → hasRule i u) ∧
    hasRule 175 0 ∧ hasRule 176 0 := by decide +kernel

end OL.Bans
