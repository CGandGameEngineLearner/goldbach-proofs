import Conjectures.TriangleLogSaving.Da09.Bill

open Finset Real
open scoped Classical
namespace Lad

theorem pay {Y N : ℕ} (hy : 1024 ≤ Y) (hn : 4*N ≤ 5*Y) (h U V : ℝ) (S T : Set ℕ) :
    src Y N h U V S - src Y N h V U T ≤ cost Y N h U V S T * (2*log Y)^3 := by
  have swap : src Y N h V U T =
      ∑ e ∈ (arcs Y N h U V).filter (fun e => e.2 ∈ T), wt N e := by
    unfold src
    refine sum_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_ ?_
    · rintro ⟨p,q⟩ he
      simpa [arcs, mul_comm, and_comm, and_assoc, and_left_comm] using he
    · rintro ⟨p,q⟩ he
      exact ⟨(q,p),by simpa [arcs, mul_comm, and_comm, and_assoc, and_left_comm] using he,rfl⟩
    · rintro ⟨p,q⟩ _
      simp [wt, mul_comm, mul_left_comm]
  have bound (x : ℕ) (hl : 2 ≤ x) (hu : x ≤ Y^2) :
      0 ≤ log x ∧ log x ≤ 2 * log Y := by
    have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    refine ⟨log_nonneg hx, ?_⟩
    have H := log_le_log (by linarith : (0:ℝ) < x) (Nat.cast_le (α := ℝ) |>.mpr hu)
    simpa [log_pow] using H
  have hY : 2*Y ≤ Y^2 := by nlinarith
  rw [swap, src, cost, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter, sum_filter,
    ← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hab,hp⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp ha).1
  obtain ⟨c,d⟩ := mem_Icc.mp (mem_filter.mp hb).1
  obtain ⟨pa,qa⟩ := bound e.1 a (by omega)
  obtain ⟨pb,qb⟩ := bound e.2 c (by omega)
  obtain ⟨pc,qc⟩ := bound _ hp.two_le (by omega)
  have hw : 0 ≤ wt N e := mul_nonneg pa (mul_nonneg pb pc)
  have hu : wt N e ≤ (2*log Y)^3 := by
    rw [wt, pow_succ, pow_two, mul_assoc]
    exact mul_le_mul qa (mul_le_mul qb qc pc (pb.trans qb)) (mul_nonneg pb pc) (pa.trans qa)
  by_cases hs : e.1 ∈ S <;> by_cases ht : e.2 ∈ T <;> simp [hs,ht,hw,hu]

end Lad
