import Conjectures.TriangleLogSaving.Of04.Masks

namespace ON05

open OF04 OF05 OA07Frame

abbrev Slot := ℕ × ℕ × ℕ

/- A slot names a pattern, a common endpoint, and one exceptional edge
through that endpoint. Flat edges occupy the slot unconditionally. -/
def hit (q : Slot) (e : Edge) (f m r : ℕ) : Bool :=
  f.testBit q.1 ||
    ((e.1 == q.2.1 || e.2 == q.2.1) &&
      (r.testBit q.1 || (m.testBit q.1 &&
        e == (min q.2.1 q.2.2, max q.2.1 q.2.2))))

def takes (t : Bool) (q : Slot) (e : Edge) : Bool :=
  hit q e (profile t true e).1 (profile t true e).2 (profile t false e).1

private lemma read_slot {t : Bool} {q : Slot} {e : Edge} (h : takes t q e = true) :
    ∃ p, patterns[q.1]? = some p ∧ miss t p e = true ∧
      (flat p e = true ∨ ((e.1 = q.2.1 ∨ e.2 = q.2.1) ∧
        (risk t false p e = true ∨ e = (min q.2.1 q.2.2, max q.2.1 q.2.2)))) := by
  simp only [takes, hit, profile, bits_at] at h
  cases hp : patterns[q.1]? with
  | none => simp [hp] at h
  | some p =>
    simp only [hp,Option.map_some,Option.getD_some,Bool.or_eq_true,
      Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨p,rfl,?_⟩
    rcases h with fl | ⟨through,hr | ⟨hm,eq⟩⟩
    · exact ⟨flat_miss t fl, Or.inl fl⟩
    · have hm : miss t p e = true := (Bool.and_eq_true_iff.mp hr).1
      exact ⟨hm, Or.inr ⟨through,Or.inl hr⟩⟩
    · exact ⟨hm, Or.inr ⟨through,Or.inr eq⟩⟩

theorem conflict (t : Bool) (q : Slot) {x y : Edge} (ne : x ≠ y)
    (hx : takes t q x = true) (hy : takes t q y = true) :
    test t (apart x y) x y = false := by
  obtain ⟨p,hp,mx,fx⟩ := read_slot hx
  obtain ⟨p',hp',my,fy⟩ := read_slot hy
  have ep := Option.some.inj (hp'.symm.trans hp)
  subst p'
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨xy,yx⟩ := test_iff.mp ok
  have mem := List.mem_of_getElem? hp
  rcases fx with fx | ⟨hx',rx⟩
  · exact xy p mem (flat_risk t _ fx) my
  rcases fy with fy | ⟨hy',ry⟩
  · exact yx p mem (flat_risk t _ fy) mx
  have touching : apart x y = false := by
    rcases hx' with h | h <;> rcases hy' with k | k <;> simp [apart,h,k]
  rw [touching] at xy yx
  rcases rx with rx | ex
  · exact xy p mem rx my
  rcases ry with ry | ey
  · exact yx p mem ry mx
  exact ne (ex.trans ey.symm)

end ON05
