import Conjectures.TriangleLogSaving.Ov04.Slack

namespace OV04
open PairErasure Finset OV01 OV03

/- When three signals share the given squared readings, their variable
   rows form a triangle. At most one repair can be ambiguous inside
   that fiber. The sum of its three row indices suffices to specify a
   possible exception. In particular the argument need not decide
   whether the exceptional configurations really occur. -/
def exception (n : ℕ) : ℕ :=
  if n = 343 then 26 else if n = 355 then 24 else if n = 389 ∨ n = 418 then 6 else 0

def probes : List ℕ := [6,12,13,26,29,36,42,44,50,52,59,64,87,98,114,117]

def screen (b i j k : ℕ) : Prop :=
  edge i k = true → edge j k = true →
    b = exception (i+j+k) ∨
    (OU02.mark (OU02.winner b) &&& code k) = OU02.mark (OU02.winner b) ∧
    ∃ x ∈ probes, x ∈ row k ∧ x ∉ OU02.winner b ∧
      (0 < slack (OU02.winner b) i j k x ∨ 0 < slack (OU02.winner b) j i k x)

instance (b i j k : ℕ) : Decidable (screen b i j k) := by unfold screen; infer_instance

def reviewed (b : ℕ) : Prop :=
  ∀ p ∈ fresh (OU02.winner b), ∀ k ∈ fam, screen b p.1 p.2 k
instance (b : ℕ) : Decidable (reviewed b) := by unfold reviewed; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem block0 : ∀ b ∈ Ico 0 7, reviewed b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem block1 : ∀ b ∈ Ico 7 14, reviewed b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem block2 : ∀ b ∈ Ico 14 21, reviewed b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem block3 : ∀ b ∈ Ico 21 28, reviewed b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem block4 : ∀ b ∈ Ico 28 35, reviewed b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem block5 : ∀ b ∈ Ico 35 42, reviewed b := by decide +kernel

theorem review {b : ℕ} (hb : b ∈ range 42) : reviewed b := by
  rw [mem_range] at hb
  by_cases h0 : b < 7
  · exact block0 b (mem_Ico.mpr ⟨by omega,h0⟩)
  by_cases h1 : b < 14
  · exact block1 b (mem_Ico.mpr ⟨by omega,h1⟩)
  by_cases h2 : b < 21
  · exact block2 b (mem_Ico.mpr ⟨by omega,h2⟩)
  by_cases h3 : b < 28
  · exact block3 b (mem_Ico.mpr ⟨by omega,h3⟩)
  by_cases h4 : b < 35
  · exact block4 b (mem_Ico.mpr ⟨by omega,h4⟩)
  exact block5 b (mem_Ico.mpr ⟨by omega,hb⟩)

theorem subset_of_mark {C : Finset ℕ} (hc : C ⊆ D) {k : ℕ}
    (h : (OU02.mark C &&& code k) = OU02.mark C) : C ⊆ row k := by
  intro x hx
  have e := congrArg (fun s : ℕ => s.testBit x) h
  simp only [Nat.testBit_and, (OU02.mem_mark C x).mpr hx,Bool.true_and] at e
  exact mem_row.mpr ⟨hc hx,e⟩

end OV04
