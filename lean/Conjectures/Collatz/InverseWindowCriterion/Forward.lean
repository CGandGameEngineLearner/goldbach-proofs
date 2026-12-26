import Conjectures.Collatz.InverseWindowCriterion.Base
import Conjectures.Collatz.ReturnShift
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnLayer

namespace InvWin
open Finset
open scoped Classical

/-- A bounded return in the high block has at most M odd steps, even when
only the first n entries of its parity word are inspected. -/
private lemma prefix_bound {M : ℕ}
    (h : ∀ x p : ℕ, 0 < x → 0 < p → R p x = x → x ≤ M)
    {n x : ℕ} (hx : x ∈ I (2^n)) (hp : P (2^n) (R (2^n) x)) : K n x ≤ M := by
  obtain ⟨hpos, p, hp, _, he⟩ := hp
  have hy := h _ p hpos hp he
  have hsub : B n x ⊆ B (2^n) x :=
    filter_subset_filter _ (range_mono Nat.lt_two_pow_self.le)
  refine (card_le_card hsub).trans ?_
  change K (2^n) x ≤ M
  rcases Conjectures.Collatz.ReturnBand (2^n) x hx with hz | ht
  · exact hz.1.le.trans (Nat.zero_le _)
  · exact (Nat.lt_pow_self (by decide : 1 < 3)).le.trans (ht.2.1.le.trans hy)

/-- Move to the canonical representative in the n-bit block. -/
private lemma prefix_rep (n x : ℕ) : K n (x % 2^n + 2^n) = K n x := by
  have shift (u v : ℕ) : B n (u + 2^n * v) = B n u :=
    (Conjectures.Collatz.ReturnShift n u v).1
  have h := shift (x % 2^n) (x / 2^n)
  rw [Nat.mod_add_div] at h
  have h' := shift (x % 2^n) 1
  rw [Nat.mul_one] at h'
  exact congrArg Finset.card (h'.trans h.symm)

private lemma count_prefixes {M : ℕ}
    (h : ∀ x p : ℕ, 0 < x → 0 < p → R p x = x → x ≤ M)
    {n : ℕ} (hn : 0 < n) (a : ℕ) : W (2^n) a ≤ (M+1) * n^M := by
  let layer (j : ℕ) := (I n).filter (fun y => K n y = j)
  calc
    W (2^n) a ≤ ((range (M+1)).biUnion layer).card := by
      unfold W
      apply card_le_card_of_injOn (fun x : ℕ => x % 2^n + 2^n)
      · intro x hx
        obtain ⟨hI, _, _, hp⟩ := mem_filter.mp hx
        refine mem_biUnion.mpr ⟨K n x, mem_range.mpr (Nat.lt_succ_of_le
          (prefix_bound h hI hp)), mem_filter.mpr ⟨?_, prefix_rep n x⟩⟩
        have hlt := Nat.mod_lt x (show 0 < 2^n by positivity)
        change x % 2^n + 2^n ∈ I n
        rw [I, mem_Ico, pow_succ]
        omega
      · intro x hx y hy he
        obtain ⟨_, hx₀, hx₁, _⟩ := mem_filter.mp hx
        obtain ⟨_, hy₀, hy₁, _⟩ := mem_filter.mp hy
        have hmod : x ≡ y [MOD 2^n] := Nat.add_right_cancel he
        have hsub := Nat.ModEq.sub_right hx₀ hy₀ hmod
        have := hsub.eq_of_lt_of_lt (by omega) (by omega)
        omega
    _ ≤ ∑ j ∈ range (M+1), (layer j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (M+1), n^M := by
      refine sum_le_sum fun j hj => ?_
      have he : (layer j).card = n.choose j := Conjectures.Collatz.ReturnLayer n j
      exact he.le.trans ((Nat.choose_le_pow n j).trans
        (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = (M+1) * n^M := by simp

theorem forward (hb : Bounded) :
    ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ∀ a : ℕ, W (2^(7*k)) a ^ 5 ≤ 2^(7*k) := by
  obtain ⟨M, hM⟩ := hb
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (M*5)
    (by norm_num : (1:ℝ) < 2)).const_mul (((M:ℝ)+1)^5)
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    (ht.eventually_lt_const (show ((M:ℝ)+1)^5 * 0 < 1 by simp))
  refine ⟨L+1, ?_⟩
  intro k hk a
  refine (Nat.pow_le_pow_left (count_prefixes hM (show 0 < 7*k by omega) a) 5).trans ?_
  have hu := hL (7*k) (by omega)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hu
  rw [mul_pow, ← pow_mul]
  exact_mod_cast hu.le

end InvWin
