import Conjectures.TriangleLogSaving.Ov03.Extras

namespace OV03
open Finset

def extraCount (b : ℕ) : ℕ :=
  ([1,1,2,1,2,1,2,0,2,2,1,1,1,1,1,0,2,2,1,1,2,
    2,1,0,2,1,2,2,1,2,0,2,0,1,0,1,0,2,2,1,2,0] : List ℕ).getD b 0

def inspected (b : ℕ) : Prop :=
  (fresh (OU02.winner b)).length = extraCount b ∧
  ∀ p ∈ fresh (OU02.winner b), balanced (OU02.winner b) p = true

instance (b : ℕ) : Decidable (inspected b) := by unfold inspected; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem start : ∀ b ∈ range 10, inspected b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem middle : ∀ b ∈ Ico 10 21, inspected b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem more : ∀ b ∈ Ico 21 32, inspected b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem last : ∀ b ∈ Ico 32 42, inspected b := by decide +kernel

theorem inspected_all {b : ℕ} (hb : b ∈ range 42) : inspected b := by
  rw [mem_range] at hb
  by_cases h₁ : b < 10
  · exact start b (mem_range.mpr h₁)
  by_cases h₂ : b < 21
  · exact middle b (mem_Ico.mpr ⟨by omega,h₂⟩)
  by_cases h₃ : b < 32
  · exact more b (mem_Ico.mpr ⟨by omega,h₃⟩)
  exact last b (mem_Ico.mpr ⟨by omega,hb⟩)

def frequency (n : ℕ) : ℕ :=
  ((range 42).filter fun b => 30 + extraCount b = n).card

theorem frequency_table : frequency 30 = 8 ∧ frequency 31 = 17 ∧ frequency 32 = 17 :=
  by decide +kernel

end OV03
