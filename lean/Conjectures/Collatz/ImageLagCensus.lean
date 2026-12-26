import Mathlib
import Conjectures.Collatz.ImageLagCensus.Forward
import Conjectures.Collatz.ImageLagCensus.Cycle
import Conjectures.Collatz.ImageLagCensus.Tree
import Conjectures.Collatz.ImageLagCensus.Count
import Conjectures.Collatz.ImageLagCensus.Growth

theorem Conjectures.Collatz.ImageLagCensus : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let Q : ℕ → ℕ → ℕ → Prop := fun N x d => V (N + d) x = V N (x + 1); let E : ℕ → ℕ → ℕ := fun N D => ∑ x ∈ Finset.Icc 1 N, ((Finset.range N).filter (fun d => ¬ (Q N x d ↔ Q N x (d + D)))).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M) ↔ (∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ E N D ^ 6 ≤ N ^ 7)))) := by
  classical
  intro T V Q E
  have hEq : E = CollatzCensus.E := by
    funext N D
    unfold E CollatzCensus.E
    apply Finset.sum_congr rfl
    intro x _
    unfold CollatzCensus.row
    apply congrArg Finset.card
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    exact Iff.rfl
  rw [hEq]
  change CollatzCensus.Bounded ↔ CollatzCensus.Sparse
  refine ⟨CollatzCensus.forward, ?_⟩
  rintro ⟨D,hD,hs⟩
  by_contra h
  obtain ⟨y,p,hy,hu,hp,hc,hd⟩ := CollatzCensus.bad_cycle h hD
  obtain ⟨M,hM⟩ := CollatzCensus.choose_scale y p (by omega)
  obtain ⟨N,hN,hsmall⟩ := hs M
  obtain ⟨k,ht,hz,hg⟩ := hM N hN
  obtain ⟨S,hS,htree⟩ := CollatzCensus.many_starts hy hu k
  have hlo := CollatzCensus.count_many hp hc hd ht hz S hS htree
  exact (not_lt_of_ge hsmall) (CollatzCensus.sixth_bound hp (by omega) hg hlo)
