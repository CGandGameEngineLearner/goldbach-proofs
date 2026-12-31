import Conjectures.TriangleLogSaving.Gv01.GCovers
import Conjectures.TriangleLogSaving.Gv01.VBase

namespace GV01

private def edgeBool (x : ℕ) : Bool :=
  decide ((32000000-x) % 2 = 1) &&
    wheel.all (fun p => decide ((32000000-x) % p ≠ 0))

private theorem edgeBool_spec {x : ℕ} (hx : 8000000 ≤ x ∧ x < 16000000) :
    x ∈ B ↔ edgeBool x = true := by
  rw [mem_B, and_iff_right hx, edgeBool, Bool.and_eq_true, decide_eq_true_eq]
  have ha : (32000000-x).Prime → (32000000-x) % 2 = 1 := by
    intro hp
    rcases hp.eq_two_or_odd with h|h <;> omega
  have he : (32000000-x).Prime ↔ (32000000-x) % 2 = 1 ∧ (32000000-x).Prime :=
    ⟨fun hp => ⟨ha hp,hp⟩, fun h => h.2⟩
  rw [he]
  apply and_congr_right
  intro ho
  rw [prime_iff_wheel (by omega) (by omega) ho, List.all_eq_true]
  simp [Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem edgeCheck :
    ((List.range 20).all fun i => decide (edgeBool (8000000+i) = true ↔
      i = 1 ∨ i = 19)) = true ∧
    ((List.range 79).all fun i => decide (edgeBool (15999921+i) = true ↔
      i = 0 ∨ i = 22)) = true ∧
    edgeBool 11999953 = true ∧ edgeBool 11999991 = false := by
  decide +kernel

theorem edge_left {x : ℕ} (hl : 8000000 ≤ x) (hu : x ≤ 8000019) :
    x ∈ B ↔ x = 8000001 ∨ x = 8000019 := by
  have h := List.all_eq_true.mp edgeCheck.1 (x-8000000) (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq, Nat.add_sub_of_le hl] at h
  rw [edgeBool_spec (by omega), h]
  omega

theorem edge_right {x : ℕ} (hl : 15999921 ≤ x) (hu : x < 16000000) :
    x ∈ B ↔ x = 15999921 ∨ x = 15999943 := by
  have h := List.all_eq_true.mp edgeCheck.2.1 (x-15999921) (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq, Nat.add_sub_of_le hl] at h
  rw [edgeBool_spec (by omega), h]
  omega

theorem edge_mid : 11999953 ∈ B ∧ 11999991 ∉ B := by
  refine ⟨(edgeBool_spec (by omega)).mpr edgeCheck.2.2.1, ?_⟩
  intro h
  have := (edgeBool_spec (by omega)).mp h
  rw [edgeCheck.2.2.2] at this
  exact Bool.false_ne_true this

theorem edge_bounds {x : ℕ} (hx : x ∈ B) :
    (x = 8000001 ∨ 8000019 ≤ x) ∧ (x = 15999943 ∨ x ≤ 15999921) := by
  obtain ⟨⟨hl,hu⟩,_⟩ := mem_B.mp hx
  constructor
  · by_cases h : x ≤ 8000019
    · have := (edge_left hl h).mp hx
      omega
    · omega
  · by_cases h : 15999921 ≤ x
    · have := (edge_right h hu).mp hx
      omega
    · omega

theorem endpoints : 8000001 ∈ B ∧ 15999943 ∈ B ∧ ∀ x ∈ B, 8000001 ≤ x ∧ x ≤ 15999943 := by
  refine ⟨(edge_left (by omega) (by omega)).mpr (.inl rfl),
    (edge_right (by omega) (by omega)).mpr (.inr rfl), ?_⟩
  intro x hx
  have := edge_bounds hx
  omega

end GV01
