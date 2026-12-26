import Conjectures.TriangleLogSaving.Ow02.Search

namespace OW02
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem pass0 : ∀ b ∈ Ico 0 6, ∀ c ∈ Ico (b+1) 42, passed b c :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem pass1 : ∀ b ∈ Ico 6 12, ∀ c ∈ Ico (b+1) 42, passed b c :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem pass2 : ∀ b ∈ Ico 12 19, ∀ c ∈ Ico (b+1) 42, passed b c :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem pass3 : ∀ b ∈ Ico 19 26, ∀ c ∈ Ico (b+1) 42, passed b c :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem pass4 : ∀ b ∈ Ico 26 34, ∀ c ∈ Ico (b+1) 42, passed b c :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem pass5 : ∀ b ∈ Ico 34 42, ∀ c ∈ Ico (b+1) 42, passed b c :=
  by decide +kernel

theorem certificates {b c : ℕ} (hc : c < 42) (hlt : b < c) : passed b c := by
  have m : c ∈ Ico (b+1) 42 := mem_Ico.mpr ⟨hlt,hc⟩
  by_cases h0 : b < 6
  · exact pass0 b (mem_Ico.mpr ⟨by omega,h0⟩) c m
  by_cases h1 : b < 12
  · exact pass1 b (mem_Ico.mpr ⟨by omega,h1⟩) c m
  by_cases h2 : b < 19
  · exact pass2 b (mem_Ico.mpr ⟨by omega,h2⟩) c m
  by_cases h3 : b < 26
  · exact pass3 b (mem_Ico.mpr ⟨by omega,h3⟩) c m
  by_cases h4 : b < 34
  · exact pass4 b (mem_Ico.mpr ⟨by omega,h4⟩) c m
  exact pass5 b (mem_Ico.mpr ⟨by omega,hlt.trans hc⟩) c m

end OW02
