import Conjectures.TriangleLogSaving.Pa02.Defs

namespace PA2
open PairErasure Finset OV2

private def neighbours (p : ℕ × ℕ) : Finset ℕ :=
  fam.filter fun k =>
    crosses (PairErasure.code p.1) (PairErasure.code k) &&
    crosses (PairErasure.code p.2) (PairErasure.code k)

private def gate (i j k a : ℕ) : Prop :=
  OU02.winner a ⊂ row k ∧
    (passes i j k (OU02.winner a) → item i j k a ∈ target)

private instance (i j k a : ℕ) : Decidable (gate i j k a) := by
  unfold gate
  infer_instance

/- For each unordered edge, restrict the repairs to its losses and
   the third vertex to the common neighbours. Test both orientations. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private theorem checked :
    ∀ p ∈ edges, ∀ a ∈ losses p, ∀ k ∈ neighbours p,
      gate p.1 p.2 k a ∧ gate p.2 p.1 k a := by
  decide +kernel

private lemma link {i k : ℕ} (hi : i ∈ fam) (hk : k ∈ fam)
    (h : meet (row i) (row k)) :
    crosses (PairErasure.code i) (PairErasure.code k) = true := by
  rw [← (sizeMasks.1 _ (fam_sub hi)).2,← (sizeMasks.1 _ (fam_sub hk)).2,crosses_iff]
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private lemma ordered {i j k a : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ fam)
    (ha : a ∈ range 42) (lt : i < j) (ab : meet (row i) (row j))
    (ac : meet (row i) (row k)) (bc : meet (row j) (row k))
    (ia : meet (row i) (OU02.winner a)) (ja : meet (row j) (OU02.winner a)) :
    gate i j k a ∧ gate j i k a := by
  have e : (i,j) ∈ edges := edge_iff.mpr ⟨hi,hj,lt,ab⟩
  have n : k ∈ neighbours (i,j) := mem_filter.mpr ⟨hk,Bool.and_eq_true_iff.mpr
    ⟨link hi hk ac,link hj hk bc⟩⟩
  exact checked (i,j) e a ((loss_iff e).mpr ⟨ha,ia,ja⟩) k n

set_option maxRecDepth 16000 in
theorem screen {i j k a : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ fam)
    (ha : a ∈ range 42) (ab : meet (row i) (row j)) (ac : meet (row i) (row k))
    (bc : meet (row j) (row k)) (ia : meet (row i) (OU02.winner a))
    (ja : meet (row j) (OU02.winner a)) :
    OU02.winner a ⊂ row k ∧ (passes i j k (OU02.winner a) → item i j k a ∈ target) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (ordered hi hj hk ha h ab ac bc ia ja).1
  · obtain ⟨x,hx⟩ := ab.2.1
    exact ((mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1).elim
  · exact (ordered hj hi hk ha h (meets_comm ab) bc ac ja ia).2

end PA2
