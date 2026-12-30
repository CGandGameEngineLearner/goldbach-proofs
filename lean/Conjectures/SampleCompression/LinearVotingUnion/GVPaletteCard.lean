import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVPaletteSparse
import Conjectures.SampleCompression.LinearVotingUnion.GVPaletteDefs

namespace GV.High

private theorem colBound {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ 300*k) :
    Fintype.card (Col k n) ≤ 2^(22*k) := by
  unfold Col
  rw [Fintype.card_prod, Fintype.card_bool]
  calc
    _ ≤ 2 * 2^(20*k) := Nat.mul_le_mul_left _ (GV.Palette.sparse hn)
    _ = 2^(20*k + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem col_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Col k (len k)) ≤ 2^(22*k) :=
  colBound hk (by unfold len; omega)

theorem event_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Event k) ≤ 2^(2^(48*k)) := by
  have hn : big k ≤ 300*k := by unfold big len; omega
  have hsmall : 300*k ≤ 2^(10*k) := calc
    _ ≤ 2^9 * 2^k := Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n := k)).le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmain : big k * Fintype.card (Col k (big k)) ≤ 2^(32*k) := calc
    _ ≤ 2^(10*k) * 2^(22*k) := Nat.mul_le_mul (hn.trans hsmall) (colBound hk hn)
    _ = _ := by rw [← pow_add, show 10*k + 22*k = 32*k by omega]
  have htail : 22*k + 20*k ≤ 2^(32*k) :=
    le_trans (by omega : 22*k + 20*k ≤ 300*k) (hsmall.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold Event Trace
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  calc
    _ ≤ 2^(2^(32*k)) * (2^(22*k) * 2^(20*k)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hmain)
        (Nat.mul_le_mul (col_card hk) (GV.Palette.sparse hn))
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ 2^(32*k) + 2^(32*k) := Nat.add_le_add_left htail _
        _ = 2^(32*k+1) := by rw [pow_succ, Nat.mul_two]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end GV.High
