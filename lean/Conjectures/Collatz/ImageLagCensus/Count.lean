import Conjectures.Collatz.ImageLagCensus.Pairs

namespace CollatzCensus

/- Multiples of p in the lag interval all witness a change. -/
theorem row_many {N D p x : ℕ} (hN : 0 < N) (hp : 0 < p)
    (he : V N x = V N (x+1)) (hc : V p (V N x) = V N x)
    (hd : V D (V N x) ≠ V N x) :
    (N-1)/p + 1 ≤ row N D x := by
  classical
  let s := Finset.range ((N-1)/p + 1)
  have hs : s.card = (N-1)/p + 1 := Finset.card_range _
  rw [← hs, row]
  apply Finset.card_le_card_of_injOn (fun j => j*p)
  · intro j hj
    have hj' : j < (N-1)/p + 1 := Finset.mem_range.mp hj
    have hl : j*p ≤ N-1 := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ hj')
    have hq : Q N x (j*p) := by
      unfold Q
      rw [v_add', v_mul hc, he]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), ?_⟩
    intro h
    have hbad := h.mp hq
    unfold Q at hbad
    rw [v_add' N, v_add' (j*p), v_mul hc, ← he] at hbad
    exact hd hbad
  · exact fun _ _ _ _ h => Nat.mul_right_cancel hp h

private theorem pair_orbits {N p D y z i : ℕ} (hp : 0 < p)
    (hc : V p y = y) (hd : V D y ≠ y) (hu : z % 3 ≠ 0)
    (hi : i + 4 ≤ N) (hz : V i z = y) :
    V N (seed z) = V N (seed z + 1) ∧ V p (V N (seed z)) = V N (seed z) ∧
    V D (V N (seed z)) ≠ V N (seed z) := by
  obtain ⟨j,hj,hx,hw⟩ := seed_steps hu
  let n := N - (i+j)
  have hN : N = n + (i+j) := (Nat.sub_add_cancel (by omega : i+j ≤ N)).symm
  rw [hN, v_add n, v_add n, v_add i j, v_add i j, hx, hw, hz]
  exact ⟨rfl, cycle_late hp hc hd n⟩

theorem count_many {N p D y k : ℕ} (hp : 0 < p)
    (hc : V p y = y) (hd : V D y ≠ y)
    (ht : 6*k+4 ≤ N) (hs : 12*(22^k*y) ≤ N)
    (S : Finset ℕ) (hS : S.card = 2^k)
    (h : ∀ z ∈ S, z % 2 = 1 ∧ z % 3 ≠ 0 ∧ z ≤ 22^k * y ∧ ∃ i ≤ 6*k, V i z = y) :
    2^k * ((N-1)/p + 1) ≤ E N D := by
  have hi : Set.InjOn seed ↑S := by
    intro z hz w hw he
    exact seed_inj (h z hz).1 (h w hw).1 he
  have hsub : S.image seed ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have hsz := seed_bounds (h z hz).1
    have hzy := (h z hz).2.2.1
    exact Finset.mem_Icc.mpr ⟨hsz.1, by omega⟩
  unfold E
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [← hS, ← Finset.card_image_of_injOn hi, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_,hu,_,i,hi',hy⟩ := h z hz
  obtain ⟨ha,hb,hc'⟩ := pair_orbits hp hc hd hu (show i+4 ≤ N by omega) hy
  exact row_many (by omega) hp ha hb hc'

end CollatzCensus
