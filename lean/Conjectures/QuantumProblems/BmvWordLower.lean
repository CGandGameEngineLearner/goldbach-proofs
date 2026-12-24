import Mathlib
import Conjectures.QuantumProblems.BmvWordLower.Defs
import Conjectures.QuantumProblems.BmvWordLower.PinchingMeasure
import Conjectures.QuantumProblems.BmvWordLower.RaneyMoments
import Conjectures.QuantumProblems.BmvWordLower.GoldenThompsonDoubling
import Conjectures.QuantumProblems.BmvWordLower.ThresholdMonotonicity

/-!
Proof of `Conjectures.QuantumProblems.BmvWordLower` (Open Quantum Problems M14 /
IQOQI Open Quantum Problem 40, lower bound in the refined Bessis--Moussa--Villani
conjecture).

Follows Saturnboots (2026), *The lower bound in the refined Bessis--Moussa--Villani
conjecture*, building on the spectral pinching measure of Dinh--Le--Vuong
(arXiv:2610.31851) and Raney moment distributions of Mlotkowski--Penson--Zyczkowski
(arXiv:1211.7259).
-/

theorem Conjectures.QuantumProblems.BmvWordLower : (by
  classical
  exact
    letI : PartialOrder ℂ := Complex.partialOrder
    ∀ d : ℕ, ∀ A B : Matrix (Fin d) (Fin d) ℂ, A.PosDef → B.PosDef →
      ∀ n m : ℕ,
        let W := (Finset.univ : Finset (Fin (n+m) → Bool)).filter
          (fun w => (Finset.univ.filter (fun i => w i = true)).card = n)
        let p := (∑ w ∈ W, (List.ofFn (fun i => if w i then A else B)).prod.trace) /
          ((Nat.choose (n+m) n : ℕ) : ℂ)
        let H := (n:ℝ) • cfc Real.log A + (m:ℝ) • cfc Real.log B
        (cfc Real.exp H).trace.re ≤ p.re) := by
  intro d A B hA hB n m
  dsimp only
  have hword :
      ((∑ w ∈ (Finset.univ : Finset (Fin (n + m) → Bool)).filter
          (fun w => (Finset.univ.filter (fun i => w i = true)).card = n),
          (List.ofFn (fun i => if w i then A else B)).prod.trace) /
        ((Nat.choose (n + m) n : ℕ) : ℂ)) =
      Conjectures.QuantumProblems.BmvWordLower.wordAvg n m A B := by
    unfold Conjectures.QuantumProblems.BmvWordLower.wordAvg
    congr 1
  rw [hword]
  by_cases hedge : d = 0 ∨ n = 0 ∨ m = 0 ∨ m = 1
  · exact Conjectures.QuantumProblems.BmvWordLower.bmv_word_lower_edge_cases A B hA hB n m hedge
  · push Not at hedge
    rcases hedge with ⟨hd0, hn0, hm0, hm1⟩
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hm2 : 2 ≤ m := by omega
    have hm : 0 < m := by omega
    have h1 := Conjectures.QuantumProblems.BmvWordLower.exp_trace_le_evenly_spread A B hA hB n m hn hm
    have h2 := Conjectures.QuantumProblems.BmvWordLower.evenly_spread_le_wordAvg hd A B hA hB n m hn hm2
      (fun M₁ M₂ h₁ h₂ => Conjectures.QuantumProblems.BmvWordLower.exists_pinching_data hd M₁ M₂ h₁ h₂)
      (Conjectures.QuantumProblems.BmvWordLower.exists_raney_measure n m hn hm)
      (fun h₁ h₂ hle => Conjectures.QuantumProblems.BmvWordLower.sortedEigenvalues_mono_of_le h₁ h₂ hle)
    exact le_trans h1 h2
