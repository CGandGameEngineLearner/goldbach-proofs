import ActiveSlabs
import VariableMinor

open Real TernaryGoldbach GoldbachEnergy GoldbachBoxes
namespace GoldbachFinite

/-- Choose the finite cutoff after timing. Only slabs whose upper endpoint can still be
reached above that cutoff require scalar certificates. -/
theorem ternary_of_slab_suffix (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {H B : ℕ} (hlo : 2*10^19 ≤ H) (ht : H ≤ 10^27) (hb : 100328530944 ≤ B)
    (he : Even B) (hw : 126.2 * Real.sqrt (H:ℝ) + 2 ≤ (B:ℝ)) (bg : BinaryGoldbachUpTo B)
    (k : ℕ) (edge : ℚ) (low : (edge:ℝ) < Real.log H)
    (skip : (Coarse.allSlabs.take k).all (fun s => decide (s.b ≤ edge)) = true)
    (rest : ∀ s ∈ Coarse.allSlabs.drop k, s.ScalarProof) : Statement := by
  apply ternary_of_variable_minor rh grh hlo ht hb he hw bg
  intro n _ hn hl
  have hN : 2*10^19 ≤ (n:ℝ) := by exact_mod_cast hlo.trans hn
  have pos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have lower : (edge:ℝ) < Real.log n := low.trans_le (Real.log_le_log pos (by exact_mod_cast hn))
  apply Coarse.bounded_minor_at_active_rows _ hN hl.le
  intro s hs endpt
  have mem : s ∈ Coarse.allSlabs.take k ++ Coarse.allSlabs.drop k := by simpa using hs
  rcases List.mem_append.mp mem with before | after
  · have cut : s.b ≤ edge := of_decide_eq_true ((List.all_eq_true.mp skip) s before)
    exact False.elim (lower.not_ge (endpt.trans (by exact_mod_cast cut)))
  · exact rest s after

#print axioms ternary_of_slab_suffix
end GoldbachFinite
