import Conjectures.Oeis.A153330Goal3.Strata.Path
import Conjectures.Oeis.A153330Goal3.Strata.LowCheck

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-! Decoding the finite computation, with the bound at the input 993. -/
namespace Strata

theorem Segment.join {a b c xs ys e f u v}
    (s : Segment a b xs e u) (t : Segment b c ys f v) :
    Segment a c (xs ++ ys) (e + f) (u + v) := by
  induction s with
  | nil => simpa
  | cons hn hs _ ih =>
    rw [add_right_comm _ 1, add_right_comm _ _ v]
    exact .cons hn hs (ih t)

namespace Floor

theorem sound {k a : ℕ} (hk : k ≤ 8) (ha : 0 < a) :
    ∃ y xs e u, Segment a y xs e u ∧ e ≤ 2^k ∧ u ≤ 2^k ∧
      jump k a = y * (radix * radix) + e * radix + u := by
  induction k generalizing a with
  | zero =>
    by_cases h : a = 1
    · subst a
      exact ⟨1, [], 0, 0, .nil _, by decide, by decide, rfl⟩
    by_cases h₀ : a % 2 = 0
    · have he : ¬isOdd a := by unfold isOdd; omega
      refine ⟨a/2, [a], 1, 0, ?_, by decide, by decide, ?_⟩
      · have s := Segment.cons (x := a) (by omega) (show 2*(a/2) =
            if isOdd a then 3*a+1 else a by rw [ite_eq_right he]; omega) (.nil _)
        simpa [he] using s
      · simp [jump,step,h,h₀]
    · have ho : isOdd a := by unfold isOdd; omega
      refine ⟨(3*a+1)/2, [a], 1, 1, ?_, by decide, by decide, ?_⟩
      · have s := Segment.cons (x := a) (by omega) (show 2*((3*a+1)/2) =
            if isOdd a then 3*a+1 else a by rw [ite_eq_left ho]; omega) (.nil _)
        simpa [ho] using s
      · simp [jump,step,h,h₀]
  | succ k ih =>
    have hk' : k ≤ 8 := by omega
    obtain ⟨y,xs,e,u,s,he,hu,hy⟩ := ih hk' ha
    obtain ⟨z,ys,f,v,t,hf,hv,hz⟩ := ih hk' (s.endpoint_pos ha)
    rw [pow_succ]
    refine ⟨z,xs ++ ys,e+f,u+v,s.join t,by omega,by omega,?_⟩
    have hl : 2^k ≤ 256 := Nat.pow_le_pow_right (by decide) hk'
    have quot : jump k a / (radix * radix) = y := by
      unfold radix at *
      omega
    rw [jump]
    rw [quot]
    cases y <;> simp only [hz] <;> unfold radix at * <;> omega

theorem region_spec {k a n : ℕ} (h : region k a = true) (ha : a ≤ n) (hn : n < a+2^k) :
    check n = true := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hn
    have : n = a := by omega
    subst n
    exact h
  | succ k ih =>
    rw [region,Bool.and_eq_true] at h
    rw [pow_succ] at hn
    rcases lt_or_ge n (a+2^k) with hl|hl
    · exact ih h.1 ha hl
    · exact ih h.2 hl (by omega)

private theorem all_ok {n : ℕ} (hn : 0 < n) (hn' : n ≤ 65536) : check n = true := by
  by_cases h₀ : n < 8193
  · exact region_spec batch0 (by omega) (by omega)
  by_cases h₁ : n < 16385
  · exact region_spec batch1 (by omega) (by omega)
  by_cases h₂ : n < 24577
  · exact region_spec batch2 (by omega) (by omega)
  by_cases h₃ : n < 32769
  · exact region_spec batch3 (by omega) (by omega)
  by_cases h₄ : n < 40961
  · exact region_spec batch4 (by omega) (by omega)
  by_cases h₅ : n < 49153
  · exact region_spec batch5 (by omega) (by omega)
  by_cases h₆ : n < 57345
  · exact region_spec batch6 (by omega) (by omega)
  exact region_spec batch7 (by omega) (by omega)

theorem certified : Low := by
  intro n xs e u s hn
  have hc := all_ok s.start_pos hn
  obtain ⟨y,ys,f,v,t,hf,hv,hq⟩ := sound (k := 8) (by decide) s.start_pos
  have hy : jump 8 n / (radix * radix) = y := by unfold radix at *; omega
  have he : jump 8 n / radix % radix = f := by unfold radix at *; omega
  have hu : jump 8 n % radix = v := by unfold radix at *; omega
  simp only [check,hy,he,hu,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at hc
  obtain ⟨rfl,h⟩ := hc
  rw [s.residue_eq_product s.start_pos, s.unique_inputs t rfl, ← t.residue_eq_product s.start_pos]
  unfold residue
  have hn' := s.start_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

end Floor
end Strata

end A153330Goal3Proof
