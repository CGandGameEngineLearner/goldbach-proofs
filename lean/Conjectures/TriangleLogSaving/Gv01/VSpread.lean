import Conjectures.TriangleLogSaving.Gv01.VOps
import Mathlib.Algebra.BigOperators.Intervals

namespace GV01
open Finset

private def vnib (u i : ℕ) : ℕ := if u.testBit i then 1 else 0

private def expandSlow : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,u => u % 2 + 16 * expandSlow n (u / 2)

private lemma expand_slow_eq (n u : ℕ) : expandSlow n u = packOf n (vnib u) := by
  induction n generalizing u with
  | zero => simp [expandSlow,packOf]
  | succ n ih =>
    have he : (fun i => vnib u (i+1)) = vnib (u / 2) := by
      funext i
      simp only [vnib,Nat.testBit_succ]
    have hz : vnib u 0 = u % 2 := by
      rcases Nat.mod_two_eq_zero_or_one u with h|h <;> simp [vnib,Nat.testBit_zero,h]
    rw [expandSlow,pack_succ,he,hz,ih]

private lemma inject8_small : ∀ i : Fin 256, inject8 i.val = expandSlow 8 i.val := by
  decide +kernel

private lemma inject8_eq (u : ℕ) : inject8 u = packOf 8 (vnib u) := by
  have he : inject8 u = inject8 (u % 256) := by
    unfold inject8
    change Nat.mod (Nat.shiftRight lut8 (Nat.mul 32 (u % 256))) 4294967296 =
      Nat.mod (Nat.shiftRight lut8 (Nat.mul 32 ((u % 256) % 256))) 4294967296
    rw [Nat.mod_mod]
  have h := inject8_small ⟨u % 256, Nat.mod_lt _ (by decide)⟩
  change inject8 (u % 256) = expandSlow 8 (u % 256) at h
  rw [he,h,expand_slow_eq]
  apply sum_congr rfl
  intro i hi
  have hbit : (u % 256).testBit i = u.testBit i := by
    change (u % 2^8).testBit i = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hi),Bool.true_and]
  simp only [vnib,hbit]

private lemma pack_split (m n : ℕ) (f : ℕ → ℕ) :
    packOf (m+n) f = packOf m f + 16^m * packOf n (fun i => f (m+i)) := by
  unfold packOf
  rw [sum_range_add,mul_sum]
  simp only [pow_add,mul_assoc]

private lemma spread_eq (m u : ℕ) :
    spread m u = packOf (8*m) (vnib u) := by
  induction m generalizing u with
  | zero => simp [spread,packOf]
  | succ m ih =>
    have he : (fun i => vnib u (8+i)) = vnib (Nat.shiftRight u 8) := by
      funext i
      change vnib u (8+i) = vnib (u >>> 8) i
      simp only [vnib,Nat.testBit_shiftRight]
    rw [spread,show 8*(m+1) = 8 + 8*m by omega,pack_split,he,inject8_eq,ih]
    rfl

theorem packWord_eq {n d X : ℕ} {x : ℕ → ℕ} (hn : n ≤ 62) (hx : ∀ i, x i ≤ 1)
    (h : ∀ i < n, X.testBit i = true ↔ x (d+i) = 1) :
    packWord n X = packOf n (fun i => x (d+i)) := by
  have hbit : packOf n (vnib X) = packOf n (fun i => x (d+i)) := by
    apply sum_congr rfl
    intro i hi
    have ht := h i (mem_range.mp hi)
    have hu := hx (d+i)
    simp only [vnib,ht]
    congr 1
    split <;> omega
  have hmod := pack_mod (show n ≤ 8*8 by omega) (vnib X)
  have hlt := pack_bound (n := n) (f := fun i => x (d+i)) (fun i => hx (d+i))
  change spread 8 X % 16^n = _
  rw [spread_eq,show packOf (8*8) (vnib X) % 16^n = _ from hmod,hbit]
  apply Nat.mod_eq_of_lt
  omega

end GV01
