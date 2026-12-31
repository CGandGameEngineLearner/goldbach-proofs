import Conjectures.TriangleLogSaving.Lp08.Archive
import Conjectures.TriangleLogSaving.Lp08.Table
import Conjectures.TriangleLogSaving.Lp08.Seats

namespace LP08

abbrev Sweep := Passed Adata bag table seats

lemma one {s : ℕ} (h : inspect Adata bag table seats s = true) : Sweep s (s+1) := by
  intro j hj hl
  have : j = s := by omega
  subst j
  exact h

lemma pairSweep {lo mid hi : ℕ} (a : Sweep lo mid) (b : Sweep mid hi) :
    Sweep lo hi := glue a b

lemma skipped {lo hi : ℕ} (h : ∀ s, lo ≤ s → s < hi → ¬ s ≤ mate s) : Sweep lo hi := by
  intro s hl hh
  rw [inspect,ite_eq_right (h _ hl hh)]

lemma gapA : Sweep 551 1102 := skipped (by intro s hl hh; unfold mate; omega)
lemma gapB : Sweep 8059 15015 := skipped (by intro s hl hh; unfold mate; omega)

end LP08
