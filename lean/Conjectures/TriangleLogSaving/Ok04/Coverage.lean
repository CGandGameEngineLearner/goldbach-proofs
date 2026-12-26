import Mathlib
import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4
open Finset

def segment (l r : ℕ) : Prop := ∀ k, l ≤ k → k < r → inspect (k/176) (k % 176) = true

lemma segmentOf {l r : ℕ} (h : panel l r = true) : segment l r := by
  intro k hl hr
  unfold panel at h
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨k-l, by omega, by omega⟩

lemma join {l m r : ℕ} (x : segment l m) (y : segment m r) : segment l r := by
  intro k hl hr
  rcases lt_or_ge k m with h | h
  · exact x k hl h
  · exact y k h hr

lemma all_cross (all : segment 0 30976) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < 176)
    (mab : meets a b = true) (mac : meets a c = true) (mbc : meets b c = true) :
    cross a b c = true := by
  have h := all (176*c+b) (by omega) (by omega)
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (show b < 176 by omega),
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (show b < 176 by omega),
    inspect, ite_eq_left ⟨hbc,mbc⟩] at h
  have u := List.all_eq_true.mp h a (List.mem_range.mpr hab)
  simpa [mab,mac] using u

end Summit.OK4
