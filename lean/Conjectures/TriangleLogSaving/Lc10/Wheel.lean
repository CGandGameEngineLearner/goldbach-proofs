import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Rows

namespace LCTen

open Finset


private theorem wheel_row {j i : ℕ} (hj : j ∈ A) (hi : i < 3) :
    2 * X j i < N ∧ (N - X j i).Prime ∧ N < (X j i).minFac^3 := by
  unfold A at hj
  simp only [unwrap] at hj
  have h := (mem_filter.mp hj).2 (X j i) (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem col_limit {j : ℕ} (hj : j ∈ A) : j < 3400249653 := by
  have h := (wheel_row hj (show 2 < 3 by decide)).1
  change 2 * (20747636911 + 2 * (j + 6973568802)) < 82990547640 at h
  omega

theorem left_avoid {j p i : ℕ} (hj : j ∈ A) (hi : i < 3) (hp : 2 ≤ p) (hu : p ≤ 4361) :
    ¬ p ∣ X j i := by
  intro hd
  have h := Nat.minFac_le_of_dvd hp hd
  exact (wheel_row hj hi).2.2.not_ge
    ((Nat.pow_le_pow_left (h.trans hu) 3).trans (show 4361^3 ≤ N by decide))

theorem right_avoid {j p i : ℕ} (hj : j ∈ A) (hi : i < 3) (hp : 2 ≤ p) (hu : p ≤ 262144) :
    ¬ p ∣ (N - X j i) := by
  intro hd
  obtain ⟨hx, hq, _⟩ := wheel_row hj hi
  have h := hq.eq_one_or_self_of_dvd p hd
  unfold N at hx h
  omega

/-- Modulo 1155 the three reflected tests are redundant since 1155 divides N. -/
def wheelTest (r : ℕ) : Bool :=
  (X r 0).gcd 1155 == 1 && (X r 1).gcd 1155 == 1 && (X r 2).gcd 1155 == 1

def slotList : List ℕ := (List.range 1155).filter wheelTest
def slots : Finset ℕ := slotList.toFinset

private theorem wheel_pass {j i : ℕ} (hj : j ∈ A) (hi : i < 3) :
    (X (j % 1155) i).gcd 1155 = 1 := by
  have hmod : X (j % 1155) i ≡ X j i [MOD 1155] :=
    (((Nat.mod_modEq j 1155).add_right (k*i)).mul_left 2).add_left (N/4+1)
  rw [hmod.gcd_eq]
  have hl := Nat.gcd_pos_of_pos_right (X j i) (show 0 < 1155 by decide)
  have hu := Nat.le_of_dvd (show 0 < 1155 by decide) (Nat.gcd_dvd_right (X j i) 1155)
  by_contra hn
  exact left_avoid hj hi (p := (X j i).gcd 1155) (by omega) (by omega) (Nat.gcd_dvd_left _ _)

theorem slots_ok {j : ℕ} (hj : j ∈ A) : j % 1155 ∈ slots := by
  unfold slots slotList
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  simp only [wheelTest, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨wheel_pass hj (by decide), wheel_pass hj (by decide)⟩, wheel_pass hj (by decide)⟩

theorem slots_card : slots.card = 128 := by
  unfold slots
  have hn : slotList.Nodup := List.nodup_range.filter wheelTest
  rw [List.toFinset_card_of_nodup hn]
  decide +kernel

end LCTen
