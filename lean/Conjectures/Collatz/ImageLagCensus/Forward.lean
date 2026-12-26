import Conjectures.Collatz.ImageLagCensus.Base

namespace CollatzCensus

private def Returns (y : ℕ) : Prop := ∃ p : ℕ, 0 < p ∧ V p y = y

private def CommonPeriod (D : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → Returns y → V D y = y

private theorem common_period (h : Bounded) : ∃ D : ℕ, 0 < D ∧ CommonPeriod D := by
  obtain ⟨M, hM⟩ := h
  have aux : ∀ y : ℕ, ∃ p : ℕ, 0 < p ∧ (Returns y → V p y = y) := by
    intro y
    by_cases hy : Returns y
    · obtain ⟨p, hp, he⟩ := hy
      exact ⟨p, hp, fun _ => he⟩
    · exact ⟨1, by decide, fun r => (hy r).elim⟩
  choose p hp he using aux
  refine ⟨∏ y ∈ Finset.range (M + 1), p y, Finset.prod_pos (fun y _ => hp y), ?_⟩
  intro y hy hr
  have hm : y ∈ Finset.range (M + 1) := by
    obtain ⟨q, hq, hret⟩ := hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM y q hy hq hret))
  obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem p hm
  rw [hj, Nat.mul_comm]
  exact v_mul (he y hr) j

private theorem second_hit {N x e t : ℕ} (he : Q N x e) (ht : Q N x t) (hlt : e < t) :
    Returns (V N (x + 1)) := by
  unfold Q at he ht
  refine ⟨t - e, by omega, ?_⟩
  calc
    _ = V (t - e) (V (N + e) x) := congrArg (V (t - e)) he.symm
    _ = V (N + t) x := by
      rw [← v_add, show t - e + (N + e) = N + t by omega]
    _ = _ := ht

private theorem after_hit {D N x e d : ℕ} (hD : CommonPeriod D)
    (he : Q N x e) (hed : e < d) (hit : Q N x d ∨ Q N x (d + D)) :
    Q N x d ↔ Q N x (d + D) := by
  have hr : Returns (V N (x + 1)) := by
    rcases hit with h | h
    · exact second_hit he h hed
    · exact second_hit he h (by omega)
  have ret := hD _ (v_pos N (Nat.succ_pos x)) hr
  unfold Q at he ⊢
  have eq : V (N + (d + D)) x = V (N + d) x := by
    rw [show N + (d + D) = (d - e) + (D + (N + e)) by omega,
      v_add, v_add D, he, ret, ← he, ← v_add, show d - e + (N + e) = N + d by omega]
  rw [eq]

/-- A discrepancy at lag d must have the first hit between d and d + D. -/
private theorem row_bound {D : ℕ} (hD : CommonPeriod D) (N x : ℕ) :
    row N D x ≤ D + 1 := by
  classical
  unfold row
  by_cases hits : ∃ e, Q N x e
  · let e := Nat.find hits
    have he : Q N x e := Nat.find_spec hits
    have first : ∀ t, Q N x t → e ≤ t := fun _ h => Nat.find_min' hits h
    refine (Finset.card_le_card (t := Finset.Icc (e - D) e) ?_).trans ?_
    · intro d hd
      have bad := (Finset.mem_filter.mp hd).2
      have hit : Q N x d ∨ Q N x (d + D) := by tauto
      refine Finset.mem_Icc.mpr ⟨?_, le_of_not_gt fun h => bad (after_hit hD he h hit)⟩
      rcases hit with h | h
      · have := first _ h
        omega
      · have := first _ h
        omega
    · rw [Nat.card_Icc]
      omega
  · push Not at hits
    simp [hits]

theorem forward : Bounded → Sparse := by
  intro h
  obtain ⟨D, hpos, hD⟩ := common_period h
  refine ⟨D, hpos, ?_⟩
  intro M
  let N := max M ((D + 1) ^ 6)
  refine ⟨N, le_max_left _ _, ?_⟩
  have hN : (D + 1) ^ 6 ≤ N := le_max_right _ _
  have total : E N D ≤ N * (D + 1) := by
    unfold E
    calc
      _ ≤ ∑ _x ∈ Finset.Icc 1 N, (D + 1) :=
        Finset.sum_le_sum (fun x _ => row_bound hD N x)
      _ = _ := by simp [Nat.card_Icc]
  calc
    _ ≤ (N * (D + 1)) ^ 6 := Nat.pow_le_pow_left total _
    _ = N ^ 6 * (D + 1) ^ 6 := mul_pow _ _ _
    _ ≤ N ^ 6 * N := Nat.mul_le_mul_left _ hN
    _ = N ^ 7 := (pow_succ N 6).symm

end CollatzCensus
