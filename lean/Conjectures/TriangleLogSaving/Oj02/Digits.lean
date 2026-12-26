import Conjectures.TriangleLogSaving.Oj02.Defs
namespace OJ.Pack

theorem pack_add (B a : ℕ) (xs : List ℕ) :
    ((xs.map (fun n => a+n)).map (fun n => B^n)).sum =
      B^a * (xs.map (fun n => B^n)).sum := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      pow_add, mul_add]

/- Each exponent strictly below d contributes at most B^d after scaling by B.
   This also covers d = 0, where the low part is empty. -/
private theorem split_sum (B : ℕ) (hB : 1 < B) (xs : List ℕ) (d : ℕ) :
    ∃ r q : ℕ, r * B ≤ xs.length * B^d ∧
      (xs.map (fun n => B^n)).sum = r + B^d * (xs.count d + B * q) := by
  induction xs with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons n xs ih =>
    obtain ⟨r, q, hr, hq⟩ := ih
    rw [List.length_cons, List.map_cons, List.sum_cons, hq, List.count_cons,
      Nat.add_mul, Nat.one_mul]
    rcases lt_trichotomy n d with h | h | h
    · have hb : B^n * B ≤ B^d := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) h
      refine ⟨r + B^n, q, ?_, ?_⟩
      · rw [Nat.add_mul]
        exact Nat.add_le_add hr hb
      · simp only [beq_iff_eq, ite_eq_right h.ne]
        ring
    · subst n
      refine ⟨r, q, hr.trans (Nat.le_add_right _ _), ?_⟩
      simp only [beq_iff_eq, ite_true]
      ring
    · have hb : B^n = B^d * B * B^(n-(d+1)) := by
        rw [← pow_succ, ← pow_add, Nat.add_sub_of_le h]
      refine ⟨r, q + B^(n-(d+1)), hr.trans (Nat.le_add_right _ _), ?_⟩
      simp only [hb, beq_iff_eq, ite_eq_right h.ne']
      ring

theorem digit (B : ℕ) (hB : 1 < B) (xs : List ℕ) (hlen : xs.length < B) (d : ℕ) :
    ((xs.map (fun n => B^n)).sum / B^d) % B = xs.count d := by
  obtain ⟨r, q, hr, hq⟩ := split_sum B hB xs d
  have hp : 0 < B^d := Nat.pow_pos (by omega)
  have hl : r < B^d := by
    have ht := hr.trans_lt (Nat.mul_lt_mul_of_pos_right hlen hp)
    rw [Nat.mul_comm B] at ht
    exact Nat.lt_of_mul_lt_mul_right ht
  rw [hq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((List.count_le_length).trans_lt hlen)]

end OJ.Pack
