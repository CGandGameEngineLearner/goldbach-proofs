import Conjectures.TriangleLogSaving.Lc02.Perm

namespace LC02

private def seenTwice (d : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | a::l =>
    let z := seenTwice d l
    let t := 1 <<< (a % d)
    (z.1 ||| t, z.2 ||| (z.1 &&& t))

private lemma twice_bit (d a : ℕ) (l : List ℕ) :
    (a ∈ l → (seenTwice d l).1.testBit (a % d) = true) ∧
    (1 < l.count a → (seenTwice d l).2.testBit (a % d) = true) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have e : (1 <<< (a % d) : ℕ).testBit (a % d) = true := by
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_self]
    simp only [seenTwice,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr e
      · exact .inl (ih.1 h)
    · intro h
      by_cases hb : b = a
      · subst b
        rw [List.count_cons_self] at h
        exact .inr ⟨ih.1 (List.count_pos_iff.mp (by omega)),e⟩
      · rw [List.count_cons_of_ne hb] at h
        exact .inl (ih.2 h)

private def suspect (d : ℕ) (l : List ℕ) : List ℕ :=
  let bits := (seenTwice d l).2
  l.filter fun a => bits.testBit (a % d)

private lemma suspect_ok (d : ℕ) {l : List ℕ} (h : (suspect d l).Nodup) : l.Nodup := by
  rw [List.nodup_iff_count_le_one] at h ⊢
  intro a
  by_contra hi
  have bad := (twice_bit d a l).2 (Nat.lt_of_not_ge hi)
  have ha := h a
  dsimp only [suspect] at ha
  rw [List.count_filter (a := a) (p := fun y => (seenTwice d l).2.testBit (y % d)) bad] at ha
  exact hi ha

def fastNodupCheck (l : List ℕ) : Bool := nodupCheck (suspect 8191 (suspect 32749 l))

lemma fastNodup_ok {l : List ℕ} (h : fastNodupCheck l = true) : l.Nodup :=
  suspect_ok 32749 (suspect_ok 8191 (nodup_ok h))

end LC02
