import Mathlib.Data.Nat.Bitwise

/- A pair of masks records points already forced onto and off a cut.
For each obstruction there are five forbidden simultaneous contacts.
Four contacts therefore force every point of the remaining cell. -/
namespace OR01.Sweep

abbrev State := ℕ × ℕ

def Known (d : ℕ) (s : State) : Prop :=
  ∀ i < 171, (s.1.testBit i = true → d.testBit i = true) ∧
    (s.2.testBit i = true → d.testBit i = false)

def complement (d : ℕ) : ℕ := d ^^^ (2^171 - 1)

lemma flip_bit (d : ℕ) {i : ℕ} (h : i < 171) :
    (complement d).testBit i = !(d.testBit i) := by
  rw [complement,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.xor_true]

lemma swap_known {d : ℕ} {s : State} (h : Known d s) :
    Known (complement d) s.swap := by
  intro i hi
  rw [flip_bit d hi]
  exact ⟨fun e => by rw [(h i hi).2 e]; rfl, fun e => by rw [(h i hi).1 e]; rfl⟩

structure Cells where
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

def contact (c x : ℕ) : Bool := (c &&& x) != 0

def Small (m : ℕ) : Prop := ∀ i, m.testBit i = true → i < 171

def Limited (t : Cells) : Prop :=
  Small t.a ∧ Small t.b ∧ Small t.u ∧ Small t.v ∧ Small t.w

def Ban (t : Cells) (d : ℕ) : Prop :=
  contact t.a d = true → contact t.b d = true →
  contact t.u (complement d) = true → contact t.v (complement d) = true →
  contact t.w (complement d) = true → False

def extend (t : Cells) (s : State) : State :=
  let a := contact t.a s.1
  let b := contact t.b s.1
  let u := contact t.u s.2
  let v := contact t.v s.2
  let w := contact t.w s.2
  if b && u && v && w then (s.1,s.2 ||| t.a)
  else if a && u && v && w then (s.1,s.2 ||| t.b)
  else if a && b && v && w then (s.1 ||| t.u,s.2)
  else if a && b && u && w then (s.1 ||| t.v,s.2)
  else if a && b && u && v then (s.1 ||| t.w,s.2)
  else s

private lemma contact_of_bit {x c i : ℕ} (hc : c.testBit i = true)
    (hx : x.testBit i = true) : contact c x = true := by
  apply bne_iff_ne.mpr
  intro h
  have e := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and,hc,hx] at e

private lemma transfer {d : ℕ} {s : State} (h : Known d s)
    {m : ℕ} (sm : Small m) (hit : contact m s.1 = true) : contact m d = true := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp hit)
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  exact contact_of_bit hi.1 ((h i (sm i hi.1)).1 hi.2)

private lemma force_off {d : ℕ} {s : State} (h : Known d s) {m : ℕ}
    (no : contact m d = true → False) : Known d (s.1,s.2 ||| m) := by
  intro i hi
  refine ⟨(h i hi).1,fun e => ?_⟩
  rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans e) with e | e
  · exact (h i hi).2 e
  · exact Bool.eq_false_iff.mpr fun hit => no (contact_of_bit e hit)

private lemma force_on {d : ℕ} {s : State} (h : Known d s) {m : ℕ}
    (no : contact m (complement d) = true → False) : Known d (s.1 ||| m,s.2) := by
  intro i hi
  refine ⟨fun e => ?_,(h i hi).2⟩
  rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans e) with e | e
  · exact (h i hi).1 e
  · cases bit : d.testBit i
    · exact False.elim (no (contact_of_bit e (by rw [flip_bit _ hi,bit]; rfl)))
    · rfl

theorem extend_known {d : ℕ} {s : State} {t : Cells}
    (sm : Limited t) (no : Ban t d) (h : Known d s) : Known d (extend t s) := by
  obtain ⟨sa,sb,su,sv,sw⟩ := sm
  have a := transfer h sa
  have b := transfer h sb
  have u := transfer (swap_known h) su
  have v := transfer (swap_known h) sv
  have w := transfer (swap_known h) sw
  simp only [extend]
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    exact force_off h fun f => no f (b z.1.1.1) (u z.1.1.2) (v z.1.2) (w z.2)
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    exact force_off h fun f => no (a z.1.1.1) f (u z.1.1.2) (v z.1.2) (w z.2)
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    exact force_on h fun f => no (a z.1.1.1) (b z.1.1.2) f (v z.1.2) (w z.2)
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    exact force_on h fun f => no (a z.1.1.1) (b z.1.1.2) (u z.1.2) f (w z.2)
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    exact force_on h fun f => no (a z.1.1.1) (b z.1.1.2) (u z.1.2) (v z.2) f
  exact h

theorem known_disjoint {d : ℕ} {s : State} (h : Known d s) :
    s.1 &&& s.2 &&& (2^171 - 1) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro z
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
  obtain ⟨⟨ha,hb⟩,hi⟩ := z
  exact Bool.false_ne_true (((h i hi).2 hb).symm.trans ((h i hi).1 ha))

theorem branch {d i : ℕ} {s : State} (h : Known d s) :
    Known d (s.1 ||| 2^i,s.2) ∨ Known d (s.1,s.2 ||| 2^i) := by
  cases hd : d.testBit i
  · right
    intro j hj
    refine ⟨(h j hj).1,fun e => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow, Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with e|e
    · exact (h j hj).2 e
    · subst j; exact hd
  · left
    intro j hj
    refine ⟨fun e => ?_,(h j hj).2⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow, Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with e|e
    · exact (h j hj).1 e
    · subst j; exact hd

end OR01.Sweep
